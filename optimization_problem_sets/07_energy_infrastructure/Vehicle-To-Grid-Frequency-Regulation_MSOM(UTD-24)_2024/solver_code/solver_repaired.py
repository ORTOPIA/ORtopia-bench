import json
import math
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)


def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)


def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list):
        raise ValueError(f"{field_name} must be a list.")
    return value_obj


def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj


def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))


def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


def _validate_numeric_vector(values, field_name):
    if not isinstance(values, list):
        raise ValueError(f"{field_name} must be a list.")
    return [float(value) for value in values]


def _validate_numeric_matrix(values, field_name):
    if not isinstance(values, list):
        raise ValueError(f"{field_name} must be a list of rows.")
    matrix = []
    row_length = None
    for row_index, row in enumerate(values):
        if not isinstance(row, list):
            raise ValueError(f"{field_name}[{row_index}] must be a list.")
        numeric_row = [float(value) for value in row]
        if row_length is None:
            row_length = len(numeric_row)
        elif len(numeric_row) != row_length:
            raise ValueError(f"All rows in {field_name} must share the same length.")
        matrix.append(numeric_row)
    return matrix


def _parse_x_domain(data, field_name, horizon_length):
    domain = _require_dict(data, field_name)
    lower_bounds = _validate_numeric_vector(domain.get("lb"), f"{field_name}.lb")
    upper_bounds = _validate_numeric_vector(domain.get("ub"), f"{field_name}.ub")
    if len(lower_bounds) != len(upper_bounds):
        raise ValueError(f"{field_name}.lb and {field_name}.ub must have the same length.")
    if len(lower_bounds) != 2 * horizon_length:
        raise ValueError(f"{field_name} bounds must have length 2|K| for [x^b, x^r].")

    linear_matrix = domain.get("A", [])
    senses = domain.get("sense", [])
    rhs = domain.get("b", [])
    if linear_matrix or senses or rhs:
        matrix = _validate_numeric_matrix(linear_matrix, f"{field_name}.A")
        rhs_vector = _validate_numeric_vector(rhs, f"{field_name}.b")
        if len(matrix) != len(senses) or len(matrix) != len(rhs_vector):
            raise ValueError(f"{field_name}.A, {field_name}.sense, and {field_name}.b must align.")
        for row in matrix:
            if len(row) != len(lower_bounds):
                raise ValueError(f"Each row of {field_name}.A must have length 2|K|.")
    else:
        matrix = []
        rhs_vector = []

    return {
        "lb": lower_bounds,
        "ub": upper_bounds,
        "A": matrix,
        "sense": list(senses),
        "b": rhs_vector,
    }


def _build_cost_expression(cost_data, K, x_b, x_r):
    coefficients_b = _validate_numeric_vector(cost_data.get("x_b"), "c_K.x_b")
    coefficients_r = _validate_numeric_vector(cost_data.get("x_r"), "c_K.x_r")
    if len(coefficients_b) != len(K) or len(coefficients_r) != len(K):
        raise ValueError("c_K.x_b and c_K.x_r must each have length |K|.")
    constant = float(cost_data.get("constant", 0.0))
    return (
        gp.quicksum(coefficients_b[index] * x_b[K[index]] for index in range(len(K)))
        + gp.quicksum(coefficients_r[index] * x_r[K[index]] for index in range(len(K)))
        + constant
    )


def solve(data):
    if data.get("regulation_windows"):
        from v2g_windows import solve_v2g_native
        return solve_v2g_native(data)
    start_time = time_module.time()

    K = _require_list(data, "K")
    if not K:
        raise ValueError("K must be a non-empty list.")

    N_plus = _require_list(data, "N_plus")
    N_minus = _require_list(data, "N_minus")
    N_zero = _require_list(data, "N_zero")
    X_K = _parse_x_domain(data, "X_K", len(K))
    c_K = _require_dict(data, "c_K")
    I_map = _require_dict(data, "I_k_l")
    hat_I_map = _require_dict(data, "hat_I_K_k")
    bar_y_k_plus = _require_dict(data, "bar_y_k_plus")
    bar_y_k_minus = _require_dict(data, "bar_y_k_minus")
    d_k = _require_dict(data, "d_k")
    r_n = _require_dict(data, "r_n")
    q_n = _require_dict(data, "q_n")

    eta_plus = float(data["eta_plus"])
    eta_minus = float(data["eta_minus"])
    supplied_delta_eta = float(data["delta_eta"])
    bar_y = float(data["bar_y"])
    underline_y = float(data["underline_y"])
    bar_y_0 = float(data["bar_y_0"])
    underline_y_0 = float(data["underline_y_0"])
    hat_bar_y_0 = float(data["hat_bar_y_0"])
    hat_underline_y_0 = float(data["hat_underline_y_0"])
    delta_t = float(data["delta_t"])
    gamma = float(data["gamma"])
    hat_gamma = float(data["hat_gamma"])

    if eta_minus == 0.0:
        raise ValueError("eta_minus must be non-zero.")
    delta_eta = 1.0 / eta_minus - eta_plus
    if delta_eta <= 0.0 or not math.isclose(supplied_delta_eta, delta_eta, rel_tol=1e-9, abs_tol=1e-10):
        raise ValueError("02 line 37 requires delta_eta = 1/eta_minus - eta_plus > 0; supplied delta_eta=%r, derived=%r." % (supplied_delta_eta, delta_eta))
    if delta_t <= 0 or len(set(K)) != len(K):
        raise ValueError("Positive delta_t and unique ordered period labels are required.")
    # Given endpoint maps are an alternative encoding of the finite windows.
    # Certify they obey a common window length in the source definition.
    valid_windows = [length for length in range(1, len(K)+1)
        if all(_dig(I_map, [k,l], "I_k_l") == K[min(ki,li+length-1)]
               for ki,k in enumerate(K) for li,l in enumerate(K[:ki+1]))]
    valid_terminal_windows = [length for length in range(1, len(K)+1)
        if all(_lookup(hat_I_map,k,"hat_I_K_k") == K[min(len(K)-1,ki+length-1)]
               for ki,k in enumerate(K))]
    if not valid_windows or not valid_terminal_windows:
        raise ValueError("Provided I/hat_I endpoints cannot represent the fixed model min-window definitions.")

    model = _new_model("Single_Vehicle_V2G_LP")
    model.ModelSense = GRB.MINIMIZE

    x_b = {}
    x_r = {}
    m = {}
    lambda_plus = {}
    lambda_minus = {}
    theta_plus = {}
    theta_minus = {}
    Lambda_plus = {}
    Lambda_minus = {}
    Theta_plus = {}
    Theta_minus = {}

    z = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="z")

    for index, k in enumerate(K):
        x_b[k] = model.addVar(
            lb=X_K["lb"][index],
            ub=X_K["ub"][index],
            vtype=GRB.CONTINUOUS,
            name=f"x_b_{k}",
        )
        x_r[k] = model.addVar(
            lb=X_K["lb"][len(K) + index],
            ub=X_K["ub"][len(K) + index],
            vtype=GRB.CONTINUOUS,
            name=f"x_r_{k}",
        )
        m[k] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"m_{k}")
        lambda_plus[k] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"lambda_plus_{k}")
        lambda_minus[k] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"lambda_minus_{k}")
        theta_plus[k] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"theta_plus_{k}")
        theta_minus[k] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"theta_minus_{k}")

    k_position = {label: index for index, label in enumerate(K)}
    for k in K:
        for l in K:
            if k_position[l] <= k_position[k]:
                Lambda_plus[(k, l)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"Lambda_plus_{k}_{l}")
                Lambda_minus[(k, l)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"Lambda_minus_{k}_{l}")
                Theta_plus[(k, l)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"Theta_plus_{k}_{l}")
                Theta_minus[(k, l)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"Theta_minus_{k}_{l}")

    model.setObjective(_build_cost_expression(c_K, K, x_b, x_r) + z)

    flat_x = [x_b[k] for k in K] + [x_r[k] for k in K]
    for row_index, row in enumerate(X_K["A"]):
        expression = gp.quicksum(row[column_index] * flat_x[column_index] for column_index in range(len(flat_x)))
        relation = X_K["sense"][row_index]
        rhs = X_K["b"][row_index]
        if relation == "<=":
            model.addConstr(expression <= rhs, name=f"X_K_{row_index}_le")
        elif relation == ">=":
            model.addConstr(expression >= rhs, name=f"X_K_{row_index}_ge")
        elif relation == "==":
            model.addConstr(expression == rhs, name=f"X_K_{row_index}_eq")
        else:
            raise ValueError(f"Unsupported relation {relation!r} in X_K.")

    for k in K:
        model.addConstr(
            x_r[k] + x_b[k] <= float(_lookup(bar_y_k_plus, k, "bar_y_k_plus")),
            name=f"power_upper_{k}",
        )
        model.addConstr(
            x_r[k] - x_b[k] <= float(_lookup(bar_y_k_minus, k, "bar_y_k_minus")),
            name=f"power_lower_{k}",
        )
        model.addConstr(m[k] >= eta_plus * x_r[k], name=f"m_eta_plus_{k}")
        model.addConstr(
            m[k] >= (1.0 / eta_minus) * x_r[k] - delta_eta * x_b[k],
            name=f"m_eta_minus_{k}",
        )

    for prefix_length in range(len(K) + 1):
        prefix = K[:prefix_length]
        if prefix:
            current_k = prefix[-1]
            upper_expr = gp.quicksum(
                delta_t * (eta_plus * x_b[l] + Lambda_plus[(current_k, l)] - float(_lookup(d_k, l, "d_k")))
                for l in prefix
            ) + gamma * gp.quicksum(Theta_plus[(current_k, l)] for l in prefix)
            lower_expr = gp.quicksum(
                delta_t * (eta_plus * x_b[l] - Lambda_minus[(current_k, l)] - float(_lookup(d_k, l, "d_k")))
                for l in prefix
            ) - gamma * gp.quicksum(Theta_minus[(current_k, l)] for l in prefix)
        else:
            upper_expr = gp.LinExpr(0.0)
            lower_expr = gp.LinExpr(0.0)

        model.addConstr(upper_expr <= bar_y - bar_y_0, name=f"state_upper_{prefix_length}")
        model.addConstr(lower_expr >= underline_y - underline_y_0, name=f"state_lower_{prefix_length}")

    total_upper = gp.quicksum(
        delta_t * (eta_plus * x_b[k] + lambda_plus[k] - float(_lookup(d_k, k, "d_k")))
        for k in K
    ) + hat_gamma * gp.quicksum(theta_plus[k] for k in K)
    total_lower = gp.quicksum(
        delta_t * (eta_plus * x_b[k] - lambda_minus[k] - float(_lookup(d_k, k, "d_k")))
        for k in K
    ) - hat_gamma * gp.quicksum(theta_minus[k] for k in K)

    for n in N_plus:
        q_value = float(_lookup(q_n, n, "q_n"))
        if q_value == 0.0:
            raise ValueError(f"q_n[{n!r}] must be non-zero.")
        model.addConstr(
            total_upper <= (z - float(_lookup(r_n, n, "r_n"))) / q_value - hat_bar_y_0,
            name=f"terminal_upper_{n}",
        )

    for n in N_minus:
        q_value = float(_lookup(q_n, n, "q_n"))
        if q_value == 0.0:
            raise ValueError(f"q_n[{n!r}] must be non-zero.")
        model.addConstr(
            total_lower >= (z - float(_lookup(r_n, n, "r_n"))) / q_value - hat_underline_y_0,
            name=f"terminal_lower_{n}",
        )

    for n in N_zero:
        model.addConstr(z >= float(_lookup(r_n, n, "r_n")), name=f"terminal_flat_{n}")

    for k in K:
        for l in K:
            if k_position[l] > k_position[k]:
                continue
            i_value = _dig(I_map, [k, l], "I_k_l")
            if i_value not in k_position:
                raise ValueError(f"I_k_l[{k!r}][{l!r}] must be an element of K.")
            upper_slice = [candidate for candidate in K if k_position[l] <= k_position[candidate] <= k_position[i_value]]
            model.addConstr(
                Lambda_plus[(k, l)] + gp.quicksum(Theta_plus[(k, candidate)] for candidate in upper_slice)
                >= eta_plus * x_r[l],
                name=f"robust_plus_{k}_{l}",
            )
            model.addConstr(
                Lambda_minus[(k, l)] + gp.quicksum(Theta_minus[(k, candidate)] for candidate in upper_slice)
                >= m[l],
                name=f"robust_minus_{k}_{l}",
            )

    for k in K:
        hat_i_value = _lookup(hat_I_map, k, "hat_I_K_k")
        if hat_i_value not in k_position:
            raise ValueError(f"hat_I_K_k[{k!r}] must be an element of K.")
        upper_slice = [candidate for candidate in K if k_position[k] <= k_position[candidate] <= k_position[hat_i_value]]
        model.addConstr(
            lambda_plus[k] + gp.quicksum(theta_plus[candidate] for candidate in upper_slice) >= eta_plus * x_r[k],
            name=f"terminal_robust_plus_{k}",
        )
        model.addConstr(
            lambda_minus[k] + gp.quicksum(theta_minus[candidate] for candidate in upper_slice) >= m[k],
            name=f"terminal_robust_minus_{k}",
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "z": z.X if has_solution else None,
        "x_b": {str(k): (x_b[k].X if has_solution else None) for k in K},
        "x_r": {str(k): (x_r[k].X if has_solution else None) for k in K},
        "m": {str(k): (m[k].X if has_solution else None) for k in K},
        "lambda_plus": {str(k): (lambda_plus[k].X if has_solution else None) for k in K},
        "lambda_minus": {str(k): (lambda_minus[k].X if has_solution else None) for k in K},
        "theta_plus": {str(k): (theta_plus[k].X if has_solution else None) for k in K},
        "theta_minus": {str(k): (theta_minus[k].X if has_solution else None) for k in K},
        "Lambda_plus": {
            f"{k},{l}": (Lambda_plus[(k, l)].X if has_solution else None)
            for (k, l) in Lambda_plus
        },
        "Lambda_minus": {
            f"{k},{l}": (Lambda_minus[(k, l)].X if has_solution else None)
            for (k, l) in Lambda_minus
        },
        "Theta_plus": {
            f"{k},{l}": (Theta_plus[(k, l)].X if has_solution else None)
            for (k, l) in Theta_plus
        },
        "Theta_minus": {
            f"{k},{l}": (Theta_minus[(k, l)].X if has_solution else None)
            for (k, l) in Theta_minus
        },
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
