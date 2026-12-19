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


def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current


def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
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
    return model


def _normalize_pairs(values, field_name):
    if not isinstance(values, list):
        raise ValueError(f"{field_name} must be a list.")
    pairs = []
    seen = set()
    for item in values:
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise ValueError(f"Each element of {field_name} must be a pair.")
        pair = (item[0], item[1])
        if pair not in seen:
            seen.add(pair)
            pairs.append(pair)
    return pairs


def solve(data):
    start_time = time_module.time()

    I = _require_list(data, "I")
    J = _require_list(data, "J")
    J_i = _require_dict(data, "J_i")
    I_j = _require_dict(data, "I_j")
    D_j = _require_dict(data, "D_j")
    lambda_i = _require_dict(data, "lambda_i")
    E_S_ij = _require_dict(data, "E_S_ij")
    d_ij = _require_dict(data, "d_ij")
    S_tilde = _require_dict(data, "S_tilde_lj")
    bar_U = _require_dict(data, "bar_U_jm")
    bar_mu_1 = _require_dict(data, "bar_mu_ij_1")

    v = float(data["v"])
    epsilon = float(data["epsilon"])
    p_total = float(data["p"])
    q_total = float(data["q"])

    total_lambda = sum(float(_lookup(lambda_i, i, "lambda_i")) for i in I)
    if total_lambda == 0.0:
        raise ValueError("sum_i lambda_i must be non-zero.")

    model = _new_model("Drone_Base_Design_M2")
    model.ModelSense = GRB.MINIMIZE

    x = {j: model.addVar(vtype=GRB.BINARY, name=f"x_{j}") for j in J}
    y = {}
    gamma_1 = {}
    gamma_2 = {}
    U_1 = {}
    U_2 = {}
    z = {}
    mu_1 = {}
    mu_2 = {}
    tau = {}
    omega_1 = {}
    omega_2 = {}

    for j in J:
        gamma_1[j] = model.addVar(vtype=GRB.BINARY, name=f"gamma_{j}_1")
        gamma_2[j] = model.addVar(vtype=GRB.BINARY, name=f"gamma_{j}_2")
        U_1[j] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"U_{j}_1")
        U_2[j] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"U_{j}_2")

    for i in I:
        assigned_bases = _lookup(J_i, i, "J_i")
        if not isinstance(assigned_bases, list) or not assigned_bases:
            raise ValueError(f"J_i[{i!r}] must be a non-empty list.")
        for j in assigned_bases:
            y[(i, j)] = model.addVar(vtype=GRB.BINARY, name=f"y_{i}_{j}")
            mu_1[(i, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"mu_{i}_{j}_1")
            mu_2[(i, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"mu_{i}_{j}_2")
            omega_1[(i, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"omega_{i}_{j}_1")
            omega_2[(i, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"omega_{i}_{j}_2")

    for j in J:
        pair_list = _normalize_pairs(_lookup(D_j, j, "D_j"), f"D_j[{j!r}]")
        for l, t in pair_list:
            z[(j, l, t)] = model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"z_{j}_{l}_{t}")
            tau[(j, l, t)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"tau_{j}_{l}_{t}")

    model.setObjective(
        gp.quicksum(
            y[(i, j)] * float(_dig(d_ij, [i, j], "d_ij")) * float(_lookup(lambda_i, i, "lambda_i")) / (v * total_lambda)
            for (i, j) in y
        )
        + gp.quicksum(
            0.5 * (omega_1[(i, j)] + omega_2[(i, j)]) * float(_lookup(lambda_i, i, "lambda_i")) / total_lambda
            for (i, j) in y
        )
    )

    for j in J:
        covered_customers = _lookup(I_j, j, "I_j")
        if not isinstance(covered_customers, list):
            raise ValueError(f"I_j[{j!r}] must be a list.")

        model.addConstr(
            gp.quicksum(
                float(_lookup(lambda_i, i, "lambda_i")) * y[(i, j)] * float(_dig(E_S_ij, [i, j], "E_S_ij"))
                for i in covered_customers
            )
            <= gamma_1[j] + 2.0 * gamma_2[j] - epsilon,
            name=f"base_feasible_9b_{j}",
        )
        model.addConstr(x[j] <= gamma_1[j] + 2.0 * gamma_2[j], name=f"base_feasible_9c_lb_{j}")
        model.addConstr(gamma_1[j] + 2.0 * gamma_2[j] <= 2.0 * x[j], name=f"base_feasible_9c_ub_{j}")
        model.addConstr(gamma_1[j] + gamma_2[j] <= 1.0, name=f"base_feasible_9e_{j}")

        model.addConstr(
            U_1[j]
            == gp.quicksum(
                float(_lookup(lambda_i, l, "lambda_i")) * mu_1[(l, j)] * float(_dig(S_tilde, [l, j], "S_tilde_lj"))
                + float(_lookup(lambda_i, l, "lambda_i")) * y[(l, j)] * float(_dig(S_tilde, [l, j], "S_tilde_lj")) ** 2
                for l in covered_customers
            ),
            name=f"U1_def_{j}",
        )

        pair_list = _normalize_pairs(_lookup(D_j, j, "D_j"), f"D_j[{j!r}]")
        model.addConstr(
            4.0 * U_2[j]
            == gp.quicksum(
                float(_lookup(lambda_i, l, "lambda_i")) ** 2
                * float(_dig(S_tilde, [l, j], "S_tilde_lj"))
                * (
                    mu_2[(l, j)] * float(_dig(S_tilde, [l, j], "S_tilde_lj"))
                    + y[(l, j)] * float(_dig(S_tilde, [l, j], "S_tilde_lj")) ** 2
                )
                for l in covered_customers
            )
            + 2.0
            * gp.quicksum(
                float(_lookup(lambda_i, l, "lambda_i"))
                * float(_lookup(lambda_i, t, "lambda_i"))
                * float(_dig(S_tilde, [t, j], "S_tilde_lj"))
                * (
                    z[(j, l, t)] * float(_dig(S_tilde, [l, j], "S_tilde_lj")) ** 2
                    + tau[(j, l, t)] * float(_dig(S_tilde, [l, j], "S_tilde_lj"))
                )
                for (l, t) in pair_list
            ),
            name=f"U2_def_{j}",
        )

        for l in covered_customers:
            ub_u1 = float(_dig(bar_U, [j, 1], "bar_U_jm"))
            ub_u2 = float(_dig(bar_U, [j, 2], "bar_U_jm"))

            model.addConstr(mu_1[(l, j)] >= 0.0, name=f"mu1_lb0_{l}_{j}")
            model.addConstr(mu_1[(l, j)] >= ub_u1 * (y[(l, j)] - 1.0) + U_1[j], name=f"mu1_lb1_{l}_{j}")
            model.addConstr(mu_1[(l, j)] <= ub_u1 * y[(l, j)], name=f"mu1_ub1_{l}_{j}")
            model.addConstr(mu_1[(l, j)] <= U_1[j], name=f"mu1_ub2_{l}_{j}")

            model.addConstr(mu_2[(l, j)] >= 0.0, name=f"mu2_lb0_{l}_{j}")
            model.addConstr(mu_2[(l, j)] >= ub_u2 * (y[(l, j)] - 1.0) + U_2[j], name=f"mu2_lb1_{l}_{j}")
            model.addConstr(mu_2[(l, j)] <= ub_u2 * y[(l, j)], name=f"mu2_ub1_{l}_{j}")
            model.addConstr(mu_2[(l, j)] <= U_2[j], name=f"mu2_ub2_{l}_{j}")

            omega_ub = float(_dig(bar_mu_1, [l, j], "bar_mu_ij_1"))
            model.addConstr(omega_1[(l, j)] >= 0.0, name=f"omega1_lb0_{l}_{j}")
            model.addConstr(
                omega_1[(l, j)] >= omega_ub * (gamma_1[j] - 1.0) + mu_1[(l, j)],
                name=f"omega1_lb1_{l}_{j}",
            )
            model.addConstr(omega_1[(l, j)] <= omega_ub * gamma_1[j], name=f"omega1_ub1_{l}_{j}")
            model.addConstr(omega_1[(l, j)] <= mu_1[(l, j)], name=f"omega1_ub2_{l}_{j}")

            model.addConstr(omega_2[(l, j)] == mu_2[(l, j)], name=f"omega2_eq_mu2_{l}_{j}")

        for l, t in pair_list:
            ub_u2 = float(_dig(bar_U, [j, 2], "bar_U_jm"))
            model.addConstr(z[(j, l, t)] >= 0.0, name=f"z_lb0_{j}_{l}_{t}")
            model.addConstr(z[(j, l, t)] >= y[(l, j)] + y[(t, j)] - 1.0, name=f"z_lb1_{j}_{l}_{t}")
            model.addConstr(z[(j, l, t)] <= y[(l, j)], name=f"z_ub1_{j}_{l}_{t}")
            model.addConstr(z[(j, l, t)] <= y[(t, j)], name=f"z_ub2_{j}_{l}_{t}")

            model.addConstr(tau[(j, l, t)] >= 0.0, name=f"tau_lb0_{j}_{l}_{t}")
            model.addConstr(
                tau[(j, l, t)] >= ub_u2 * (z[(j, l, t)] - 1.0) + U_2[j],
                name=f"tau_lb1_{j}_{l}_{t}",
            )
            model.addConstr(tau[(j, l, t)] <= ub_u2 * z[(j, l, t)], name=f"tau_ub1_{j}_{l}_{t}")
            model.addConstr(tau[(j, l, t)] <= U_2[j], name=f"tau_ub2_{j}_{l}_{t}")

        model.addConstr(
            gamma_1[j] + gamma_2[j] >= U_1[j] / float(_dig(bar_U, [j, 1], "bar_U_jm")),
            name=f"strength_20_m1_{j}",
        )
        model.addConstr(
            gamma_1[j] + gamma_2[j] >= U_2[j] / float(_dig(bar_U, [j, 2], "bar_U_jm")),
            name=f"strength_20_m2_{j}",
        )
        model.addConstr(U_1[j] >= U_2[j], name=f"strength_21_{j}")
        model.addConstr(gamma_1[j] + gamma_2[j] == x[j], name=f"strength_22_{j}")

    for i in I:
        model.addConstr(
            gp.quicksum(y[(i, j)] for j in _lookup(J_i, i, "J_i")) == 1.0,
            name=f"assign_8c_{i}",
        )
        for j in _lookup(J_i, i, "J_i"):
            model.addConstr(y[(i, j)] <= x[j], name=f"assign_8d_{i}_{j}")

    model.addConstr(gp.quicksum(x[j] for j in J) <= q_total, name="base_limit_8e")
    model.addConstr(gp.quicksum(gamma_1[j] + 2.0 * gamma_2[j] for j in J) == p_total, name="drone_total_9d")

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName: v.X for v in model.getVars()} if has_solution else {},
        "solve_time_seconds": time_module.time() - start_time,
        "x_j": {str(j): (x[j].X if has_solution else None) for j in J},
        "y_ij": {f"{i},{j}": (y[(i, j)].X if has_solution else None) for (i, j) in y},
        "gamma_j_1": {str(j): (gamma_1[j].X if has_solution else None) for j in J},
        "gamma_j_2": {str(j): (gamma_2[j].X if has_solution else None) for j in J},
        "U_j_1": {str(j): (U_1[j].X if has_solution else None) for j in J},
        "U_j_2": {str(j): (U_2[j].X if has_solution else None) for j in J},
        "z_jlt": {f"{j},{l},{t}": (z[(j, l, t)].X if has_solution else None) for (j, l, t) in z},
        "mu_ij_1": {f"{i},{j}": (mu_1[(i, j)].X if has_solution else None) for (i, j) in mu_1},
        "mu_ij_2": {f"{i},{j}": (mu_2[(i, j)].X if has_solution else None) for (i, j) in mu_2},
        "tau_jlt": {f"{j},{l},{t}": (tau[(j, l, t)].X if has_solution else None) for (j, l, t) in tau},
        "omega_ij_1": {f"{i},{j}": (omega_1[(i, j)].X if has_solution else None) for (i, j) in omega_1},
        "omega_ij_2": {f"{i},{j}": (omega_2[(i, j)].X if has_solution else None) for (i, j) in omega_2},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
