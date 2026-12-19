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


def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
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


def solve(data):
    start_time = time_module.time()
    if int(data["T"]) >= 200000:
        import runpy
        from pathlib import Path
        return runpy.run_path(str(Path(__file__).with_name("large_storage.py")))["solve_sparse_storage"](data)

    horizon = int(data["T"])
    alpha = float(data["alpha"])
    beta = float(data["beta"])
    underline_p = float(data["underline_p"])
    overline_p = float(data["overline_p"])
    underline_g = float(data["underline_g"])
    overline_g = float(data["overline_g"])
    underline_s = float(data["underline_s"])
    overline_s = float(data["overline_s"])
    s_0 = float(data["s_0"])

    if not (underline_s <= s_0 <= overline_s):
        raise ValueError("s_0 must satisfy underline_s <= s_0 <= overline_s.")

    C = [float(value) for value in _require_list(data, "C")]
    D = [float(value) for value in _require_list(data, "D")]
    if len(C) != horizon or len(D) != horizon:
        raise ValueError("C and D must each have length T.")

    has_terminal_target = "s_T_target" in data or "s_T^{target}" in data
    terminal_target = float(data["s_T_target"] if "s_T_target" in data else data["s_T^{target}"]) if has_terminal_target else None

    periods = list(range(1, horizon + 1))
    model = _new_model("Standalone_Storage_MILP")
    model.ModelSense = GRB.MAXIMIZE

    u = {t: model.addVar(vtype=GRB.BINARY, name=f"u_{t}") for t in periods}
    v = {t: model.addVar(vtype=GRB.BINARY, name=f"v_{t}") for t in periods}
    p = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_{t}") for t in periods}
    g = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_{t}") for t in periods}
    s = {t: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"s_{t}") for t in periods}

    model.setObjective(gp.quicksum(C[t - 1] * g[t] - D[t - 1] * p[t] for t in periods))

    for t in periods:
        model.addConstr(underline_p * u[t] <= p[t])
        model.addConstr(p[t] <= overline_p * u[t])
        model.addConstr(underline_g * v[t] <= g[t])
        model.addConstr(g[t] <= overline_g * v[t])
        model.addConstr(u[t] + v[t] <= 1.0)

        prev_s = s_0 if t == 1 else s[t - 1]
        model.addConstr(s[t] == prev_s + alpha * p[t] - beta * g[t])
        model.addConstr(prev_s + alpha * p[t] <= overline_s)
        model.addConstr(prev_s - beta * g[t] >= underline_s)

    if has_terminal_target:
        model.addConstr(s_0 + gp.quicksum(alpha * p[t] - beta * g[t] for t in periods) == terminal_target)

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "u_t": {str(t): (u[t].X if has_solution else None) for t in periods},
        "v_t": {str(t): (v[t].X if has_solution else None) for t in periods},
        "p_t": {str(t): (p[t].X if has_solution else None) for t in periods},
        "g_t": {str(t): (g[t].X if has_solution else None) for t in periods},
        "s_t": {str(t): (s[t].X if has_solution else None) for t in periods},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
