import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)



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
    if data.get("shared_generating_units"):
        from shared_units import unit_solve
        return unit_solve(data)[1]
    start_time = time_module.time()

    N = _require_list(data, "N")
    T = _require_list(data, "T")
    c_f_i = _require_dict(data, "c_f^i")
    c_g_i = _require_dict(data, "c_g^i")
    K_k_i = _require_dict(data, "K_k^i")
    L_i = _require_dict(data, "L^i")
    ell_i = _require_dict(data, "ell^i")
    RU_i = _require_dict(data, "RU^i")
    SU_i = _require_dict(data, "SU^i")
    RD_i = _require_dict(data, "RD^i")
    SD_i = _require_dict(data, "SD^i")
    m_i = _require_dict(data, "m^i")
    M_i = _require_dict(data, "M^i")
    D_j = _require_dict(data, "D_j")
    R_j = _require_dict(data, "R_j")

    x_0_i = data["x_0^i"]
    p_0_i = data["p_0^i"]
    t_pos = {t: idx for idx, t in enumerate(T)}

    model = _new_model("UCP")
    model.ModelSense = GRB.MINIMIZE

    x = {(i, t): model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{t}") for i in N for t in T}
    y = {(i, t): model.addVar(vtype=GRB.BINARY, name=f"y_{i}_{t}") for i in N for t in T}
    y_bar = {(i, t): model.addVar(vtype=GRB.BINARY, name=f"ybar_{i}_{t}") for i in N for t in T}
    q = {(i, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"q_{i}_{t}") for i in N for t in T}
    p = {(i, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_{i}_{t}") for i in N for t in T}
    p_bar = {(i, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"pbar_{i}_{t}") for i in N for t in T}

    model.setObjective(
        gp.quicksum(
            float(_lookup(c_f_i, i, "c_f^i")) * x[(i, t)]
            + float(_lookup(c_g_i, i, "c_g^i")) * p[(i, t)]
            + q[(i, t)]
            for i in N
            for t in T
        )
    )

    for i in N:
        for t in T:
            idx = t_pos[t]
            for k in range(1, idx + 1):
                model.addConstr(
                    q[(i, t)] >= float(_dig(K_k_i, [i, k], "K_k^i")) * (x[(i, t)] - gp.quicksum(x[(i, T[idx - h])] for h in range(1, k + 1)))
                )

            if idx == 0:
                x_prev = float(_lookup(x_0_i, i, "x_0^i")) if isinstance(x_0_i, dict) else float(x_0_i)
                model.addConstr(y[(i, t)] - y_bar[(i, t)] == x[(i, t)] - x_prev)
            else:
                model.addConstr(y[(i, t)] - y_bar[(i, t)] == x[(i, t)] - x[(i, T[idx - 1])])

        up_value=float(_lookup(L_i,i,"L^i"));down_value=float(_lookup(ell_i,i,"ell^i"))
        if up_value<1 or down_value<1 or not up_value.is_integer() or not down_value.is_integer():raise ValueError('Minimum up/down durations must be positive integer numbers of periods')
        min_up=int(up_value);min_down=int(down_value)
        if min_up > 0:
            for idx in range(min_up - 1, len(T)):
                t = T[idx]
                model.addConstr(gp.quicksum(y[(i, T[j])] for j in range(idx - min_up + 1, idx + 1)) <= x[(i, t)])
        if min_down > 0:
            for idx in range(min_down - 1, len(T)):
                t = T[idx]
                model.addConstr(gp.quicksum(y_bar[(i, T[j])] for j in range(idx - min_down + 1, idx + 1)) <= 1.0 - x[(i, t)])

        for t in T:
            idx = t_pos[t]
            p_prev = float(_lookup(p_0_i, i, "p_0^i")) if isinstance(p_0_i, dict) else float(p_0_i)
            x_prev = float(_lookup(x_0_i, i, "x_0^i")) if isinstance(x_0_i, dict) else float(x_0_i)
            if idx == 0:
                model.addConstr(p[(i, t)] - p_prev <= float(_lookup(RU_i, i, "RU^i")) * x_prev + float(_lookup(SU_i, i, "SU^i")) * y[(i, t)])
                model.addConstr(p_prev - p[(i, t)] <= float(_lookup(RD_i, i, "RD^i")) * x[(i, t)] + float(_lookup(SD_i, i, "SD^i")) * y_bar[(i, t)])
            else:
                t_prev = T[idx - 1]
                model.addConstr(p[(i, t)] - p[(i, t_prev)] <= float(_lookup(RU_i, i, "RU^i")) * x[(i, t_prev)] + float(_lookup(SU_i, i, "SU^i")) * y[(i, t)])
                model.addConstr(p[(i, t_prev)] - p[(i, t)] <= float(_lookup(RD_i, i, "RD^i")) * x[(i, t)] + float(_lookup(SD_i, i, "SD^i")) * y_bar[(i, t)])

            model.addConstr(float(_lookup(m_i, i, "m^i")) * x[(i, t)] <= p[(i, t)])
            model.addConstr(p[(i, t)] <= p_bar[(i, t)])
            model.addConstr(p_bar[(i, t)] <= float(_lookup(M_i, i, "M^i")) * x[(i, t)])

    for t in T:
        model.addConstr(gp.quicksum(p[(i, t)] for i in N) >= float(_lookup(D_j, t, "D_j")))
        model.addConstr(gp.quicksum(p_bar[(i, t)] for i in N) >= float(_lookup(D_j, t, "D_j")) + float(_lookup(R_j, t, "R_j")))

    model.optimize()
    validation=_validation.audit_gurobi_model(model) if model.SolCount else None

    has_solution = model.SolCount > 0
    return {
        "validation": validation,
        "decision_values":{v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": "validation_failed" if validation is not None and not validation["passed"] else _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_j^i": {f"{i},{t}": (x[(i, t)].X if has_solution else None) for i in N for t in T},
        "y_j^i": {f"{i},{t}": (y[(i, t)].X if has_solution else None) for i in N for t in T},
        "bar_y_j^i": {f"{i},{t}": (y_bar[(i, t)].X if has_solution else None) for i in N for t in T},
        "q_j^i": {f"{i},{t}": (q[(i, t)].X if has_solution else None) for i in N for t in T},
        "p_j^i": {f"{i},{t}": (p[(i, t)].X if has_solution else None) for i in N for t in T},
        "bar_p_j^i": {f"{i},{t}": (p_bar[(i, t)].X if has_solution else None) for i in N for t in T},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
