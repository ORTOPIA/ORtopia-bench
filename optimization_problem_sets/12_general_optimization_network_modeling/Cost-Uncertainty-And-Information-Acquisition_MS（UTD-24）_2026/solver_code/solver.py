import json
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
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    return model


def _variable_type(name):
    normalized = str(name).strip().lower()
    if normalized == "binary":
        return GRB.BINARY
    if normalized == "integer":
        return GRB.INTEGER
    if normalized == "continuous":
        return GRB.CONTINUOUS
    raise ValueError(f"Unsupported variable type {name!r}.")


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


def _parse_vector_domain(data, field_name):
    domain = _require_dict(data, field_name)
    lower_bounds = _validate_numeric_vector(domain.get("lb"), f"{field_name}.lb")
    upper_bounds = _validate_numeric_vector(domain.get("ub"), f"{field_name}.ub")
    if len(lower_bounds) != len(upper_bounds):
        raise ValueError(f"{field_name}.lb and {field_name}.ub must have the same length.")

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
                raise ValueError(f"Each row of {field_name}.A must have length {len(lower_bounds)}.")
    else:
        matrix = []
        rhs_vector = []

    return {
        "dimension": len(lower_bounds),
        "lb": [max(0.0, value) for value in lower_bounds],
        "ub": [min(1.0, value) for value in upper_bounds],
        "vtype": GRB.BINARY,  # fixed 02 line 16: first/second-stage binary decisions
        "A": matrix,
        "sense": list(senses),
        "b": rhs_vector,
    }


def _add_vector(model, name, domain):
    return [
        model.addVar(
            lb=domain["lb"][index],
            ub=domain["ub"][index],
            vtype=domain["vtype"],
            name=f"{name}_{index}",
        )
        for index in range(domain["dimension"])
    ]


def _add_linear_membership_constraints(model, vector, domain, label):
    for row_index, row in enumerate(domain["A"]):
        expression = gp.quicksum(row[column_index] * vector[column_index] for column_index in range(len(vector)))
        relation = domain["sense"][row_index]
        rhs = domain["b"][row_index]
        if relation == "<=":
            model.addConstr(expression <= rhs, name=f"{label}_{row_index}_le")
        elif relation == ">=":
            model.addConstr(expression >= rhs, name=f"{label}_{row_index}_ge")
        elif relation == "==":
            model.addConstr(expression == rhs, name=f"{label}_{row_index}_eq")
        else:
            raise ValueError(f"Unsupported relation {relation!r} in {label}.")


def solve(data):
    if "diagonal_uncertainty" in data:
        from diagonal_uncertainty import solve_diagonal_uncertainty
        return solve_diagonal_uncertainty(data)
    start_time = time_module.time()

    K = _require_list(data, "K")
    if not K:
        raise ValueError("K must be a non-empty list.")

    X_domain = _parse_vector_domain(data, "X")
    W_domain = _parse_vector_domain(data, "W_set")
    Y_domain = _parse_vector_domain(data, "Y")

    matrix_A = _validate_numeric_matrix(data.get("A"), "A")
    vector_b = _validate_numeric_vector(data.get("b"), "b")
    matrix_C = _validate_numeric_matrix(data.get("C"), "C")
    matrix_D = _validate_numeric_matrix(data.get("D"), "D")
    matrix_Q = _validate_numeric_matrix(data.get("Q"), "Q")
    matrix_T = _validate_numeric_matrix(data.get("T"), "T")
    matrix_V = _validate_numeric_matrix(data.get("V"), "V")
    matrix_W = _validate_numeric_matrix(data.get("W"), "W")
    vector_h = _validate_numeric_vector(data.get("h"), "h")
    big_m = float(data["M"])

    if len(matrix_A) != len(vector_b):
        raise ValueError("A and b must share the same row dimension.")
    if not matrix_A:
        raise ValueError("A must contain at least one row.")

    r_dimension = len(vector_b)
    n_xi = len(matrix_A[0])
    n_x = X_domain["dimension"]
    n_w = W_domain["dimension"]
    n_y = Y_domain["dimension"]
    resource_rows = len(vector_h)

    if n_w != n_xi:
        raise ValueError("W_set dimension must equal the number of columns in A.")
    if len(matrix_C) != n_xi or any(len(row) != n_x for row in matrix_C):
        raise ValueError("C must be an N_xi by N_x matrix.")
    if len(matrix_D) != n_xi or any(len(row) != n_w for row in matrix_D):
        raise ValueError("D must be an N_xi by N_xi matrix.")
    if len(matrix_Q) != n_xi or any(len(row) != n_y for row in matrix_Q):
        raise ValueError("Q must be an N_xi by N_y matrix.")
    if len(matrix_T) != resource_rows or any(len(row) != n_x for row in matrix_T):
        raise ValueError("T must be a dim(h) by N_x matrix.")
    if len(matrix_V) != resource_rows or any(len(row) != n_w for row in matrix_V):
        raise ValueError("V must be a dim(h) by N_xi matrix.")
    if len(matrix_W) != resource_rows or any(len(row) != n_y for row in matrix_W):
        raise ValueError("W must be a dim(h) by N_y matrix.")

    model = _new_model("Objective_Uncertainty_MBLP")
    model.ModelSense = GRB.MINIMIZE

    x = _add_vector(model, "x", X_domain)
    w = _add_vector(model, "w", W_domain)
    _add_linear_membership_constraints(model, x, X_domain, "X")
    _add_linear_membership_constraints(model, w, W_domain, "W_set")

    y = {}
    alpha = {}
    beta_k = {}
    gamma = {}
    bar_gamma = {}
    bar_x = {}
    bar_w = {}
    bar_y = {}

    beta = [model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"beta_{row_index}") for row_index in range(r_dimension)]

    for k in K:
        alpha[k] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"alpha_{k}")
        y[k] = _add_vector(model, f"y_{k}", Y_domain)
        _add_linear_membership_constraints(model, y[k], Y_domain, f"Y_{k}")

        beta_k[k] = [
            model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"beta_{k}_{row_index}")
            for row_index in range(r_dimension)
        ]
        gamma[k] = [
            model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"gamma_{k}_{index}")
            for index in range(n_xi)
        ]
        bar_gamma[k] = [
            model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"bar_gamma_{k}_{index}")
            for index in range(n_xi)
        ]
        bar_x[k] = [
            model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"bar_x_{k}_{index}")
            for index in range(n_x)
        ]
        bar_w[k] = [
            model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"bar_w_{k}_{index}")
            for index in range(n_w)
        ]
        bar_y[k] = [
            model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"bar_y_{k}_{index}")
            for index in range(n_y)
        ]

    model.setObjective(
        gp.quicksum(vector_b[row_index] * beta[row_index] for row_index in range(r_dimension))
        + gp.quicksum(
            vector_b[row_index] * beta_k[k][row_index]
            for k in K
            for row_index in range(r_dimension)
        )
    )

    model.addConstr(gp.quicksum(alpha[k] for k in K) == 1.0, name="alpha_sum")

    for xi_index in range(n_xi):
        model.addConstr(
            gp.quicksum(matrix_A[row_index][xi_index] * beta[row_index] for row_index in range(r_dimension))
            == gp.quicksum(bar_gamma[k][xi_index] for k in K),
            name=f"dual_link_{xi_index}",
        )

    for k in K:
        for xi_index in range(n_xi):
            model.addConstr(
                gp.quicksum(
                    matrix_A[row_index][xi_index] * beta_k[k][row_index]
                    for row_index in range(r_dimension)
                )
                + bar_gamma[k][xi_index]
                == gp.quicksum(matrix_C[xi_index][x_index] * bar_x[k][x_index] for x_index in range(n_x))
                + gp.quicksum(matrix_D[xi_index][w_index] * bar_w[k][w_index] for w_index in range(n_w))
                + gp.quicksum(matrix_Q[xi_index][y_index] * bar_y[k][y_index] for y_index in range(n_y)),
                name=f"scenario_balance_{k}_{xi_index}",
            )

        for row_index in range(resource_rows):
            model.addConstr(
                gp.quicksum(matrix_T[row_index][x_index] * x[x_index] for x_index in range(n_x))
                + gp.quicksum(matrix_V[row_index][w_index] * w[w_index] for w_index in range(n_w))
                + gp.quicksum(matrix_W[row_index][y_index] * y[k][y_index] for y_index in range(n_y))
                <= vector_h[row_index],
                name=f"recourse_{k}_{row_index}",
            )

        for x_index in range(n_x):
            model.addConstr(bar_x[k][x_index] <= x[x_index], name=f"bar_x_le_x_{k}_{x_index}")
            model.addConstr(bar_x[k][x_index] <= alpha[k], name=f"bar_x_le_alpha_{k}_{x_index}")
            model.addConstr(
                bar_x[k][x_index] >= alpha[k] - 1.0 + x[x_index],
                name=f"bar_x_ge_prod_{k}_{x_index}",
            )

        for w_index in range(n_w):
            model.addConstr(bar_w[k][w_index] <= w[w_index], name=f"bar_w_le_w_{k}_{w_index}")
            model.addConstr(bar_w[k][w_index] <= alpha[k], name=f"bar_w_le_alpha_{k}_{w_index}")
            model.addConstr(
                bar_w[k][w_index] >= alpha[k] - 1.0 + w[w_index],
                name=f"bar_w_ge_prod_{k}_{w_index}",
            )

        for y_index in range(n_y):
            model.addConstr(bar_y[k][y_index] <= y[k][y_index], name=f"bar_y_le_y_{k}_{y_index}")
            model.addConstr(bar_y[k][y_index] <= alpha[k], name=f"bar_y_le_alpha_{k}_{y_index}")
            model.addConstr(
                bar_y[k][y_index] >= alpha[k] - 1.0 + y[k][y_index],
                name=f"bar_y_ge_prod_{k}_{y_index}",
            )

        for xi_index in range(n_xi):
            model.addConstr(
                bar_gamma[k][xi_index] <= gamma[k][xi_index] + big_m * (1.0 - w[xi_index]),
                name=f"bar_gamma_upper_1_{k}_{xi_index}",
            )
            model.addConstr(
                bar_gamma[k][xi_index] <= big_m * w[xi_index],
                name=f"bar_gamma_upper_2_{k}_{xi_index}",
            )
            model.addConstr(
                bar_gamma[k][xi_index] >= -big_m * w[xi_index],
                name=f"bar_gamma_lower_1_{k}_{xi_index}",
            )
            model.addConstr(
                bar_gamma[k][xi_index] >= gamma[k][xi_index] - big_m * (1.0 - w[xi_index]),
                name=f"bar_gamma_lower_2_{k}_{xi_index}",
            )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "domain_policy": "x,w,y are binary per fixed model; input vtype cannot relax this domain; numerical bounds are intersected with [0,1].",
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x": [variable.X if has_solution else None for variable in x],
        "w": [variable.X if has_solution else None for variable in w],
        "alpha": {str(k): (alpha[k].X if has_solution else None) for k in K},
        "beta": [variable.X if has_solution else None for variable in beta],
        "beta_k": {
            str(k): [variable.X if has_solution else None for variable in beta_k[k]]
            for k in K
        },
        "gamma_k": {
            str(k): [variable.X if has_solution else None for variable in gamma[k]]
            for k in K
        },
        "bar_gamma_k": {
            str(k): [variable.X if has_solution else None for variable in bar_gamma[k]]
            for k in K
        },
        "y_k": {
            str(k): [variable.X if has_solution else None for variable in y[k]]
            for k in K
        },
        "bar_x_k": {
            str(k): [variable.X if has_solution else None for variable in bar_x[k]]
            for k in K
        },
        "bar_w_k": {
            str(k): [variable.X if has_solution else None for variable in bar_w[k]]
            for k in K
        },
        "bar_y_k": {
            str(k): [variable.X if has_solution else None for variable in bar_y[k]]
            for k in K
        },
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
