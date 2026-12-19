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
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model


def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}

def solve(data):
    if data.get('freight_region_layout')=='two-candidate-positive-od-v1':
        from regional_hubs import solve_region
        return solve_region(data)
    start_time = time_module.time()

    I = _require_list(data, "I")
    K = _require_list(data, "K")
    S_set = _require_list(data, "S")
    f_k = _require_dict(data, "f_k")
    c_ik = _require_dict(data, "c_ik")
    d_kell = _require_dict(data, "d_kell")
    alpha_s_kell = _require_dict(data, "alpha^s_kell")
    beta_s_kell = _require_dict(data, "beta^s_kell")
    O_i = _require_dict(data, "O_i")
    Gamma_k = _require_dict(data, "Gamma_k")
    w_ij = _require_dict(data, "w_ij")
    U_s_kell = _require_dict(data, "U^s_kell")

    if not set(K).issubset(set(I)):raise ValueError('Candidate hubs K must be included in I for x[k,k]')
    # M1, M6, M7 and variable domains include diagonal pairs. Only M5/M8 exclude them.
    missing=[]
    for k in K:
        for field,table,keys in [('d_kell',d_kell,[k,k])]+[(name,table,[ss,k,k]) for ss in S_set for name,table in [('alpha^s_kell',alpha_s_kell),('beta^s_kell',beta_s_kell)]]:
            try:_dig(table,keys,field)
            except KeyError:missing.append(field+'['+','.join(map(str,keys))+']')
    if missing:raise ValueError('Missing diagonal coefficients required by fixed M1: '+', '.join(missing))
    model = _new_model("SAHLP_h_MILP_Flow")
    model.ModelSense = GRB.MINIMIZE

    x = {(i, k): model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{k}") for i in I for k in K}
    z = {
        (s, k, ell): model.addVar(vtype=GRB.BINARY, name=f"z_{s}_{k}_{ell}")
        for s in S_set
        for k in K
        for ell in K
    }
    y = {
        (s, i, k, ell): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{s}_{i}_{k}_{ell}")
        for s in S_set
        for i in I
        for k in K
        for ell in K
    }

    model.setObjective(
        gp.quicksum(float(_lookup(f_k, k, "f_k")) * x[(k, k)] for k in K)
        + gp.quicksum(float(_dig(c_ik, [i, k], "c_ik")) * x[(i, k)] for i in I for k in K)
        + gp.quicksum(
            float(_dig(d_kell, [k, ell], "d_kell")) * float(_dig(beta_s_kell, [s, k, ell], "beta^s_kell")) * z[(s, k, ell)]
            for s in S_set
            for k in K
            for ell in K
            )
        + gp.quicksum(
            float(_dig(d_kell, [k, ell], "d_kell")) * float(_dig(alpha_s_kell, [s, k, ell], "alpha^s_kell")) * y[(s, i, k, ell)]
            for s in S_set
            for i in I
            for k in K
            for ell in K
            )
    )

    for i in I:
        model.addConstr(gp.quicksum(x[(i, k)] for k in K) == 1.0)

    for i in I:
        for k in K:
            model.addConstr(x[(i, k)] <= x[(k, k)])

    for k in K:
        model.addConstr(
            gp.quicksum(float(_lookup(O_i, i, "O_i")) * x[(i, k)] for i in I)
            <= float(_lookup(Gamma_k, k, "Gamma_k")) * x[(k, k)]
        )

    for k in K:
        for ell in K:
            if k == ell:
                continue
            model.addConstr(gp.quicksum(z[(s, k, ell)] for s in S_set) >= x[(k, k)] + x[(ell, ell)] - 1.0)

    for i in I:
        for k in K:
            model.addConstr(
                gp.quicksum(y[(s, i, k, ell)] for s in S_set for ell in K)
                == float(_lookup(O_i, i, "O_i")) * x[(i, k)]
            )
            model.addConstr(
                gp.quicksum(y[(s, i, ell, k)] for s in S_set for ell in K)
                == gp.quicksum(float(_dig(w_ij, [i, j], "w_ij")) * x[(j, k)] for j in I)
            )

    for s in S_set:
        for k in K:
            for ell in K:
                if k == ell:
                    continue
                model.addConstr(
                    gp.quicksum(y[(s, i, k, ell)] for i in I)
                    <= float(_dig(U_s_kell, [s, k, ell], "U^s_kell")) * z[(s, k, ell)]
                )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_ik": {f"{i},{k}": (x[(i, k)].X if has_solution else None) for i in I for k in K},
        "z_kell_s": {
            f"{s},{k},{ell}": (z[(s, k, ell)].X if has_solution else None)
            for s in S_set
            for k in K
            for ell in K
            },
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
