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
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    return model


def solve(data):
    if data.get("facility_count_expansion"):
        from treatment_funding import solve_treatment_funding
        return solve_treatment_funding(data)
    start_time = time_module.time()

    counties = _require_list(data, "𝒞")
    periods = _require_list(data, "𝒦")
    N = int(data["N"])
    if N < 1 or N != data['N']: raise ValueError('N must be a positive integer')
    if len(set(counties))!=len(counties) or len(set(periods))!=len(periods):
        raise ValueError('County and period labels must be unique')
    # The supplied period order is the bijection to mathematical k=0,...,K.
    n_i = _require_dict(data, "n_i")
    d_k = _require_dict(data, "d_k")
    lb_ik = _require_dict(data, "lb_ik")
    ub_ik = _require_dict(data, "ub_ik")
    c_pr = _require_dict(data, "c_pr")
    c_SVI = _require_dict(data, "c_SVI")
    c_Pop = _require_dict(data, "c_Pop")

    lambda_D = float(data["λ_D"])
    lambda_A = float(data["λ_A"])
    lambda_pr = float(data["λ_pr"])
    lambda_SVI = float(data["λ_SVI"])
    lambda_Pop = float(data["λ_Pop"])
    lambda_inf = float(data["λ_inf"])

    d_min = float(data["d_min"])
    theta = float(data["θ"])
    epsilon = float(data["ε"])
    delta = float(data["δ"])
    alpha = float(data["α"])
    gamma = float(data["γ"])
    beta = float(data["β"])
    phi = float(data["φ"])
    sigma = float(data["σ"])
    zeta = float(data["ζ"])
    mu = float(data["μ"])
    Delta = float(data["Δ"])
    mat_cost = float(data["d"])

    if mat_cost == 0.0:
        raise ValueError("d must be non-zero.")

    model = _new_model("Dynamic_Facility_Location_McCormick")
    model.ModelSense = GRB.MINIMIZE

    x = {i: model.addVar(lb=1.0, ub=float(N), vtype=GRB.INTEGER, name=f"x_{i}") for i in counties}
    z = {i: model.addVar(lb=1.0 / N, ub=1.0, vtype=GRB.CONTINUOUS, name=f"z_{i}") for i in counties}
    h = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name="h")
    bar_d = {(i, k): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"bar_d_{i}_{k}") for i in counties for k in periods}
    r = {(i, k): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"r_{i}_{k}") for i in counties for k in periods}
    p = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"p_{i}_{j}") for i in counties for j in range(1, N + 1)}
    o = {(i, j): model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"o_{i}_{j}") for i in counties for j in range(1, N + 1)}

    S = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"S_{k}") for k in periods}
    P = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"P_{k}") for k in periods}
    I_var = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"I_{k}") for k in periods}
    A = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"A_{k}") for k in periods}
    R = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"R_{k}") for k in periods}
    D = {k: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"D_{k}") for k in periods}

    model.setObjective(
        lambda_D * D[periods[-1]]
        + lambda_A * gp.quicksum(A[k] for k in periods)
        + lambda_pr * gp.quicksum(float(_lookup(c_pr, i, "c_pr")) * x[i] for i in counties)
        + lambda_SVI * gp.quicksum(float(_lookup(c_SVI, i, "c_SVI")) * x[i] for i in counties)
        + lambda_Pop * gp.quicksum(float(_lookup(c_Pop, i, "c_Pop")) * bar_d[(i, k)] for i in counties for k in periods)
        + lambda_inf * h
    )

    model.addConstr(gp.quicksum(x[i] for i in counties) - N <= h, name="budget_epigraph")

    for i in counties:
        model.addConstr(x[i] >= float(_lookup(n_i, i, "n_i")), name=f"min_facility_{i}")
        model.addConstr(x[i] == gp.quicksum(j * p[(i, j)] for j in range(1, N + 1)), name=f"unary_x_{i}")
        model.addConstr(gp.quicksum(p[(i, j)] for j in range(1, N + 1)) <= 1.0, name=f"unary_select_{i}")
        model.addConstr(gp.quicksum(j * o[(i, j)] for j in range(1, N + 1)) == 1.0, name=f"unary_inverse_{i}")

        for j in range(1, N + 1):
            model.addConstr(o[(i, j)] >= (1.0 / N) * p[(i, j)], name=f"mccormick_o_lb1_{i}_{j}")
            model.addConstr(o[(i, j)] >= p[(i, j)] + z[i] - 1.0, name=f"mccormick_o_lb2_{i}_{j}")
            model.addConstr(o[(i, j)] <= p[(i, j)], name=f"mccormick_o_ub1_{i}_{j}")
            model.addConstr(
                o[(i, j)] <= z[i] + (1.0 / N) * p[(i, j)] - (1.0 / N),
                name=f"mccormick_o_ub2_{i}_{j}",
            )

    for k_index, k in enumerate(periods):
        model.addConstr(gp.quicksum(bar_d[(i, k)] for i in counties) <= float(_lookup(d_k, k, "d_k")), name=f"state_budget_{k}")
        for i in counties:
            lb_value = float(_dig(lb_ik, [i, k], "lb_ik"))
            ub_value = float(_dig(ub_ik, [i, k], "ub_ik"))
            model.addConstr(r[(i, k)] >= d_min, name=f"r_min_{i}_{k}")
            model.addConstr(bar_d[(i, k)] >= lb_value, name=f"bar_d_lb_{i}_{k}")
            model.addConstr(bar_d[(i, k)] <= ub_value, name=f"bar_d_ub_{i}_{k}")

            model.addConstr(
                r[(i, k)] >= lb_value * z[i] + (1.0 / N) * bar_d[(i, k)] - (1.0 / N) * lb_value,
                name=f"mccormick_r_lb1_{i}_{k}",
            )
            model.addConstr(
                r[(i, k)] >= ub_value * z[i] + bar_d[(i, k)] - ub_value,
                name=f"mccormick_r_lb2_{i}_{k}",
            )
            model.addConstr(
                r[(i, k)] <= ub_value * z[i] + (1.0 / N) * bar_d[(i, k)] - (1.0 / N) * ub_value,
                name=f"mccormick_r_ub1_{i}_{k}",
            )
            model.addConstr(
                r[(i, k)] <= bar_d[(i, k)] + lb_value * z[i] - lb_value,
                name=f"mccormick_r_ub2_{i}_{k}",
            )

        if k_index > 0:
            previous_k = periods[k_index - 1]
            for i in counties:
                model.addConstr(
                    bar_d[(i, previous_k)] - bar_d[(i, k)] <= theta,
                    name=f"budget_smooth_{i}_{previous_k}_{k}",
                )

    # Known epidemic initial conditions, restored from the application definition.
    for name, family in [("S", S), ("P", P), ("I", I_var), ("A", A), ("R", R), ("D", D)]:
        value = float(data[name + "_0"])
        if value < 0 or not __import__("math").isfinite(value):
            raise ValueError("Initial states must be finite and nonnegative")
        model.addConstr(family[periods[0]] == value, name="initial_" + name)
    for k_index in range(len(periods) - 1):
        current_k = periods[k_index]
        next_k = periods[k_index + 1]
        treatment_term = (1.0 / mat_cost) * gp.quicksum(
            bar_d[(i, current_k)] - float(_lookup(n_i, i, "n_i")) * r[(i, current_k)]
            for i in counties
        )

        model.addConstr(
            S[next_k] == S[current_k] + (epsilon * P[current_k] + delta * R[current_k] - alpha * S[current_k]) * Delta,
            name=f"dyn_S_{current_k}",
        )
        model.addConstr(
            P[next_k] == P[current_k] + (alpha * S[current_k] - (epsilon + gamma + beta) * P[current_k]) * Delta,
            name=f"dyn_P_{current_k}",
        )
        model.addConstr(
            I_var[next_k] == I_var[current_k] + (beta * P[current_k] - phi * I_var[current_k]) * Delta,
            name=f"dyn_I_{current_k}",
        )
        model.addConstr(
            A[next_k]
            == A[current_k]
            + (gamma * P[current_k] + sigma * R[current_k] + phi * I_var[current_k] - zeta * A[current_k] - treatment_term - mu * A[current_k]) * Delta,
            name=f"dyn_A_{current_k}",
        )
        model.addConstr(
            R[next_k] == R[current_k] + (zeta * A[current_k] + treatment_term - (delta + sigma) * R[current_k]) * Delta,
            name=f"dyn_R_{current_k}",
        )
        model.addConstr(
            D[next_k] == D[current_k] + (mu * A[current_k]) * Delta,
            name=f"dyn_D_{current_k}",
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "h": h.X if has_solution else None,
        "x_i": {str(i): (x[i].X if has_solution else None) for i in counties},
        "z_i": {str(i): (z[i].X if has_solution else None) for i in counties},
        "p_ij": {f"{i},{j}": (p[(i, j)].X if has_solution else None) for i in counties for j in range(1, N + 1)},
        "o_ij": {f"{i},{j}": (o[(i, j)].X if has_solution else None) for i in counties for j in range(1, N + 1)},
        "bar_d_ik": {f"{i},{k}": (bar_d[(i, k)].X if has_solution else None) for i in counties for k in periods},
        "r_ik": {f"{i},{k}": (r[(i, k)].X if has_solution else None) for i in counties for k in periods},
        "S_k": {str(k): (S[k].X if has_solution else None) for k in periods},
        "P_k": {str(k): (P[k].X if has_solution else None) for k in periods},
        "I_k": {str(k): (I_var[k].X if has_solution else None) for k in periods},
        "A_k": {str(k): (A[k].X if has_solution else None) for k in periods},
        "R_k": {str(k): (R[k].X if has_solution else None) for k in periods},
        "D_k": {str(k): (D[k].X if has_solution else None) for k in periods},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
