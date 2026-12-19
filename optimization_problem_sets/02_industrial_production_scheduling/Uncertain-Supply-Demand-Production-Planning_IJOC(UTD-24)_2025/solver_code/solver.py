from constraint_validation import checked_optimize
import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB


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
    path = []
    for key in keys:
        path.append(key)
        if not isinstance(current, dict):
            raise KeyError(f"{field_name} is missing nested path {path!r}.")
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
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


def solve(data):
    if 'production_population' in data:
        from product_plan import solve_products
        return solve_products(data)
    start_time = time_module.time()

    P = _require_list(data, "P")
    F = _require_list(data, "F")
    D_p = _require_dict(data, "D_p")
    S_pd = _require_dict(data, "S_pd")
    L_pf = _require_dict(data, "L_pf")
    B_f = _require_dict(data, "B_f")
    b_f = _require_dict(data, "b_f")
    C_pf = _require_dict(data, "C_pf")
    P_p = _require_dict(data, "P_p")
    O_p = _require_dict(data, "O_p")
    L_pfl = _require_dict(data, "L_pfl")
    U_pfl = _require_dict(data, "U_pfl")
    l_pfd = _require_dict(data, "l_pfd")
    pi_sd = _require_dict(data, "π_sd")
    Y_pfds = _require_dict(data, "Y_pfds")
    D_pds = _require_dict(data, "D_pds")
    N_pds = _require_dict(data, "N_pds")

    model = _new_model("PP_DESUP")
    model.ModelSense = GRB.MAXIMIZE

    x = {(p, f): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_{p}_{f}") for p in P for f in F}

    y = {}
    for p in P:
        for f in F:
            levels = _dig(L_pf, [p, f], "L_pf")
            if not isinstance(levels, list) or not levels:
                raise ValueError(f"L_pf[{p!r}][{f!r}] must be a non-empty list.")
            for l in levels:
                y[(p, f, l)] = model.addVar(vtype=GRB.BINARY, name=f"y_{p}_{f}_{l}")

    delta = {}
    z = {}
    w = {}
    o = {}
    mu = {}
    rho = {}
    for p in P:
        distributions = _lookup(D_p, p, "D_p")
        if not isinstance(distributions, list) or not distributions:
            raise ValueError(f"D_p[{p!r}] must be a non-empty list.")
        for d in distributions:
            delta[(p, d)] = model.addVar(vtype=GRB.BINARY, name=f"delta_{p}_{d}")
            scenarios = _dig(S_pd, [p, d], "S_pd")
            if not isinstance(scenarios, list) or not scenarios:
                raise ValueError(f"S_pd[{p!r}][{d!r}] must be a non-empty list.")
            for s in scenarios:
                z[(p, d, s)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"z_{p}_{d}_{s}")
                w[(p, d, s)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"w_{p}_{d}_{s}")
                o[(p, d, s)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"o_{p}_{d}_{s}")
                mu[(p, d, s)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"mu_{p}_{d}_{s}")
                rho[(p, d, s)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"rho_{p}_{d}_{s}")

    model.setObjective(
        -gp.quicksum(float(_dig(C_pf, [p, f], "C_pf")) * x[(p, f)] for p in P for f in F)
        + gp.quicksum(
            float(_dig(pi_sd, [d, s], "π_sd"))
            * (
                float(_lookup(P_p, p, "P_p")) * mu[(p, d, s)]
                + float(_lookup(O_p, p, "O_p")) * rho[(p, d, s)]
            )
            for p in P
            for d in _lookup(D_p, p, "D_p")
            for s in _dig(S_pd, [p, d], "S_pd")
        )
    )

    for f in F:
        model.addConstr(gp.quicksum(x[(p, f)] for p in P) <= float(_lookup(B_f, f, "B_f")))

    for p in P:
        for f in F:
            levels = _dig(L_pf, [p, f], "L_pf")
            model.addConstr(gp.quicksum(y[(p, f, l)] for l in levels) == 1.0)
            model.addConstr(
                gp.quicksum(float(_dig(L_pfl, [p, f, l], "L_pfl")) * y[(p, f, l)] for l in levels) <= x[(p, f)]
            )
            model.addConstr(
                x[(p, f)]
                <= gp.quicksum(
                    min(float(_lookup(b_f, f, "b_f")), float(_dig(U_pfl, [p, f, l], "U_pfl"))) * y[(p, f, l)]
                    for l in levels
                )
            )

    for p in P:
        distributions = _lookup(D_p, p, "D_p")
        model.addConstr(gp.quicksum(delta[(p, d)] for d in distributions) == 1.0)
        for d in distributions:
            model.addConstr(
                gp.quicksum(y[(p, f, _dig(l_pfd, [p, f, d], "l_pfd"))] for f in F) >= len(F) * delta[(p, d)]
            )

    for p in P:
        for d in _lookup(D_p, p, "D_p"):
            for s in _dig(S_pd, [p, d], "S_pd"):
                demand_bound = float(_dig(D_pds, [p, d, s], "D_pds"))
                overflow_bound = float(_dig(N_pds, [p, d, s], "N_pds"))
                model.addConstr(
                    z[(p, d, s)]
                    == gp.quicksum(float(_dig(Y_pfds, [p, f, d, s], "Y_pfds")) * x[(p, f)] for f in F)
                )
                model.addConstr(w[(p, d, s)] <= demand_bound)
                model.addConstr(w[(p, d, s)] + o[(p, d, s)] == z[(p, d, s)])
                model.addConstr(mu[(p, d, s)] <= w[(p, d, s)])
                model.addConstr(mu[(p, d, s)] <= demand_bound * delta[(p, d)])
                model.addConstr(mu[(p, d, s)] >= w[(p, d, s)] - demand_bound * (1.0 - delta[(p, d)]))
                model.addConstr(rho[(p, d, s)] <= o[(p, d, s)])
                model.addConstr(rho[(p, d, s)] <= overflow_bound * delta[(p, d)])
                model.addConstr(rho[(p, d, s)] >= o[(p, d, s)] - overflow_bound * (1.0 - delta[(p, d)]))

    checked_optimize(model)

    has_solution = model.SolCount > 0
    validation = None
    if has_solution:
        # Substitute returned decisions into all fixed (22b)-(22u) rows and domains.
        violations = []
        for c in model.getConstrs():
            lhs = model.getRow(c).getValue()
            violations.append(abs(lhs-c.RHS) if c.Sense == '=' else
                              max(0.0, lhs-c.RHS) if c.Sense == '<' else max(0.0, c.RHS-lhs))
        for v in model.getVars():
            violations.extend([max(0.0, v.LB-v.X), max(0.0, v.X-v.UB)])
            if v.VType in (GRB.BINARY, GRB.INTEGER): violations.append(abs(v.X-round(v.X)))
        recomputed = -sum(float(_dig(C_pf,[p,f],"C_pf"))*x[p,f].X for p in P for f in F)
        recomputed += sum(float(_dig(pi_sd,[d,s],"π_sd"))*(float(_lookup(P_p,p,"P_p"))*mu[p,d,s].X+float(_lookup(O_p,p,"O_p"))*rho[p,d,s].X) for p,d,s in mu)
        error = abs(recomputed-model.ObjVal)
        maximum = max(violations, default=0.0)
        validation = {"passed": maximum <= 1e-5 and error <= 1e-5,
                      "max_constraint_domain_violation": maximum,
                      "recomputed_objective": recomputed, "objective_error": error,
                      "checked_rows": model.NumConstrs, "checked_variables": model.NumVars}
    if has_solution:
        validation['full_constraint_validation']=model._full_constraint_validation
        validation['passed']=validation['passed'] and model._full_constraint_validation['passed']
        if not validation['passed']:raise ValueError('Full model feasibility check failed')
    return {
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else None,
        "validation": validation,
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE, GRB.UNBOUNDED, GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_pf": {f"{p},{f}": (x[(p, f)].X if has_solution else None) for p in P for f in F},
        "y_pfl": {f"{p},{f},{l}": (y[(p, f, l)].X if has_solution else None) for (p, f, l) in y},
        "δ_pd": {f"{p},{d}": (delta[(p, d)].X if has_solution else None) for (p, d) in delta},
        "z_pds": {f"{p},{d},{s}": (z[(p, d, s)].X if has_solution else None) for (p, d, s) in z},
        "w_pds": {f"{p},{d},{s}": (w[(p, d, s)].X if has_solution else None) for (p, d, s) in w},
        "o_pds": {f"{p},{d},{s}": (o[(p, d, s)].X if has_solution else None) for (p, d, s) in o},
        "μ_pds": {f"{p},{d},{s}": (mu[(p, d, s)].X if has_solution else None) for (p, d, s) in mu},
        "ρ_pds": {f"{p},{d},{s}": (rho[(p, d, s)].X if has_solution else None) for (p, d, s) in rho},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
