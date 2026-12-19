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
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    model.Params.OutputFlag = 0
    return model


def solve(data):
    start_time = time_module.time()
    if 'population' in data:
        import runpy
        from pathlib import Path
        return runpy.run_path(str(Path(__file__).with_name('marketing_model.py')))['solve_marketing'](data)

    individuals = _require_list(data, "I")
    actions = _require_list(data, "J")
    groups = _require_list(data, "K")
    S_k = _require_dict(data, "S_k")
    n_k = _require_dict(data, "n_k")
    p_i_j = _require_dict(data, "p_i^j")
    a_k_j = _require_dict(data, "a_k^j")
    b_k_j = _require_dict(data, "b_k^j")
    c_i_j = _require_dict(data, "c_i^j")
    L_k = _require_dict(data, "L_k")
    U_k = _require_dict(data, "U_k")
    lambda_j_k1k2 = _require_dict(data, "λ_j^{k_1k_2}")
    g_j_k1k2 = _require_dict(data, "g_j^{k_1k_2}")
    d_i_j = _require_dict(data, "d_i^j")
    gamma_k1k2 = _require_dict(data, "γ^{k_1k_2}")
    h_k1k2 = _require_dict(data, "h^{k_1k_2}")
    M_i = _require_dict(data, "M_i")

    model = _new_model("Individual_Personalization_With_Constraints")
    model.ModelSense = GRB.MAXIMIZE

    x = {
        (i, j): model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"x_{i}_{j}")
        for i in individuals
        for j in actions
    }

    model.setObjective(
        gp.quicksum(float(_dig(p_i_j, [i, j], "p_i^j")) * x[(i, j)] for i in individuals for j in actions)
    )

    for k in groups:
        members = _lookup(S_k, k, "S_k")
        if not isinstance(members, list) or not members:
            raise ValueError(f"S_k[{k!r}] must be a non-empty list.")

        for j in actions:
            model.addConstr(
                gp.quicksum(x[(i, j)] for i in members) >= float(_dig(a_k_j, [k, j], "a_k^j")),
                name=f"group_lower_{k}_{j}",
            )
            model.addConstr(
                gp.quicksum(x[(i, j)] for i in members) <= float(_dig(b_k_j, [k, j], "b_k^j")),
                name=f"group_upper_{k}_{j}",
            )

        weighted_sum = gp.quicksum(
            float(_dig(c_i_j, [i, j], "c_i^j")) * x[(i, j)]
            for i in members
            for j in actions
        )
        model.addConstr(weighted_sum >= float(_lookup(L_k, k, "L_k")), name=f"budget_lower_{k}")
        model.addConstr(weighted_sum <= float(_lookup(U_k, k, "U_k")), name=f"budget_upper_{k}")

    for k1 in groups:
        members_1 = _lookup(S_k, k1, "S_k")
        n_k1 = float(_lookup(n_k, k1, "n_k"))
        if n_k1 == 0.0:
            raise ValueError(f"n_k[{k1!r}] must be non-zero.")
        for k2 in groups:
            if k1 == k2:
                continue
            members_2 = _lookup(S_k, k2, "S_k")
            n_k2 = float(_lookup(n_k, k2, "n_k"))
            if n_k2 == 0.0:
                raise ValueError(f"n_k[{k2!r}] must be non-zero.")

            for j in actions:
                model.addConstr(
                    (1.0 / n_k1) * gp.quicksum(x[(i, j)] for i in members_1)
                    <= float(_dig(lambda_j_k1k2, [j, k1, k2], "λ_j^{k_1k_2}"))
                    * (1.0 / n_k2)
                    * gp.quicksum(x[(i, j)] for i in members_2)
                    + float(_dig(g_j_k1k2, [j, k1, k2], "g_j^{k_1k_2}")),
                    name=f"fairness_action_{j}_{k1}_{k2}",
                )

            model.addConstr(
                (1.0 / n_k1)
                * gp.quicksum(float(_dig(d_i_j, [i, j], "d_i^j")) * x[(i, j)] for i in members_1 for j in actions)
                <= float(_dig(gamma_k1k2, [k1, k2], "γ^{k_1k_2}"))
                * (1.0 / n_k2)
                * gp.quicksum(float(_dig(d_i_j, [i, j], "d_i^j")) * x[(i, j)] for i in members_2 for j in actions)
                + float(_dig(h_k1k2, [k1, k2], "h^{k_1k_2}")),
                name=f"fairness_cost_{k1}_{k2}",
            )

    for i in individuals:
        model.addConstr(
            gp.quicksum(x[(i, j)] for j in actions) <= float(_lookup(M_i, i, "M_i")),
            name=f"individual_cap_{i}",
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_i^j": {f"{i},{j}": (x[(i, j)].X if has_solution else None) for i in individuals for j in actions},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
