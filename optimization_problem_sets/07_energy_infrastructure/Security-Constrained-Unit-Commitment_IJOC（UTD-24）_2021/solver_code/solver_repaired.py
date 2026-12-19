import json
import os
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
    model.Params.Threads = 2
    node_dir = r'D:\Users\demo\solver_scratch\bc_p78'
    os.makedirs(node_dir, exist_ok=True)
    model.Params.NodefileStart = 0.5
    model.Params.NodefileDir = node_dir
    model.Params.TimeLimit = 3600
    return model


def _solve_day(data):
    start_time = time_module.time()

    G = _require_list(data, "G")
    T = _require_list(data, "T")
    if len(T) != 24 or len(set(T)) != 24:
        raise KeyError("The fixed mathematical model requires 24 ordered periods; supplied T has %d. Missing period data must be supplied, not extrapolated." % len(T))
    K = _require_list(data, "K")
    B = _require_list(data, "B")
    L = _require_list(data, "L")
    G_b = _require_dict(data, "G_b")
    d_bt = _require_dict(data, "d_bt")
    R_t = _require_dict(data, "R_t")
    c_g_S = _require_dict(data, "c_g^S")
    c_g_0 = _require_dict(data, "c_g^0")
    c_g_k = _require_dict(data, "c_g^k")
    P_g_min = _require_dict(data, "P_g^min")
    P_g_max = _require_dict(data, "P_g^max")
    RU_g = _require_dict(data, "RU_g")
    RD_g = _require_dict(data, "RD_g")
    UT_g = _require_dict(data, "UT_g")
    DT_g = _require_dict(data, "DT_g")
    F_l_0 = _require_dict(data, "F_l^0")
    F_l_c = _require_dict(data, "F_l^c")
    delta_lb_0 = _require_dict(data, "δ_lb^0")
    delta_lb_c = _require_dict(data, "δ_lb^c")
    P_g_k = _require_dict(data, "P_g^k")

    model = _new_model("SCUC")
    model.ModelSense = GRB.MINIMIZE

    x = {(g, t): model.addVar(vtype=GRB.BINARY, name=f"x_{g}_{t}") for g in G for t in T}
    z = {(g, t): model.addVar(vtype=GRB.BINARY, name=f"z_{g}_{t}") for g in G for t in T}
    w = {(g, t): model.addVar(vtype=GRB.BINARY, name=f"w_{g}_{t}") for g in G for t in T}
    y_total = {(g, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{g}_{t}") for g in G for t in T}
    y_seg = {(g, t, k): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{g}_{t}_{k}") for g in G for t in T for k in K}
    r = {(g, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"r_{g}_{t}") for g in G for t in T}

    model.setObjective(
        gp.quicksum(
            float(_lookup(c_g_S, g, "c_g^S")) * z[(g, t)]
            + float(_lookup(c_g_0, g, "c_g^0")) * x[(g, t)]
            + gp.quicksum(float(_dig(c_g_k, [g, k], "c_g^k")) * y_seg[(g, t, k)] for k in K)
            for g in G
            for t in T
        )
    )

    for t in T:
        model.addConstr(gp.quicksum(y_total[(g, t)] for g in G) == gp.quicksum(float(_dig(d_bt, [b, t], "d_bt")) for b in B))
        model.addConstr(gp.quicksum(r[(g, t)] for g in G) >= float(_lookup(R_t, t, "R_t")))

    for g in G:
        p_max = float(_lookup(P_g_max, g, "P_g^max"))
        p_min = float(_lookup(P_g_min, g, "P_g^min"))
        ru = float(_lookup(RU_g, g, "RU_g"))
        rd = float(_lookup(RD_g, g, "RD_g"))
        ut = int(float(_lookup(UT_g, g, "UT_g")))
        dt = int(float(_lookup(DT_g, g, "DT_g")))

        model.addConstr(z[(g,T[0])]==0,name='initial_no_new_start_'+str(g))
        model.addConstr(w[(g,T[0])]==0,name='initial_no_new_stop_'+str(g))
        for t_index, t in enumerate(T):
            model.addConstr(y_total[(g, t)] == p_min * x[(g, t)] + gp.quicksum(y_seg[(g, t, k)] for k in K))
            for k in K:
                model.addConstr(y_seg[(g, t, k)] <= float(_dig(P_g_k, [g, k], "P_g^k")))

            if t_index < len(T) - 1:
                next_t = T[t_index + 1]
                if ut > 1:
                    model.addConstr(
                        gp.quicksum(y_seg[(g, t, k)] for k in K) + r[(g, t)]
                        <= (p_max - p_min) * x[(g, t)] - (p_max - ru) * z[(g, t)] - (p_max - rd) * w[(g, next_t)]
                    )
                else:
                    model.addConstr(
                        gp.quicksum(y_seg[(g, t, k)] for k in K) + r[(g, t)]
                        <= (p_max - p_min) * x[(g, t)] - (p_max - ru) * z[(g, t)] - max(ru - rd, 0.0) * w[(g, next_t)]
                    )
                    model.addConstr(
                        gp.quicksum(y_seg[(g, t, k)] for k in K) + r[(g, t)]
                        <= (p_max - p_min) * x[(g, t)] - (p_max - rd) * w[(g, next_t)] - max(rd - ru, 0.0) * z[(g, t)]
                    )
            else:
                model.addConstr(
                    gp.quicksum(y_seg[(g, t, k)] for k in K) + r[(g, t)]
                    <= (p_max - p_min) * x[(g, t)] - (p_max - ru) * z[(g, t)]
                )

            if t_index > 0:
                previous_t = T[t_index - 1]
                model.addConstr(y_total[(g, t)] <= y_total[(g, previous_t)] + ru)
                model.addConstr(y_total[(g, t)] >= y_total[(g, previous_t)] - rd)
                model.addConstr(x[(g, t)] - x[(g, previous_t)] == z[(g, t)] - w[(g, t)])

            start_up_window = T[max(0, t_index - ut + 1) : t_index + 1]
            model.addConstr(gp.quicksum(z[(g, tau)] for tau in start_up_window) <= x[(g, t)])

            down_anchor_index = max(0, t_index - dt)
            shut_window = T[max(0, t_index - dt + 1) : t_index + 1]
            model.addConstr(gp.quicksum(z[(g, tau)] for tau in shut_window) <= 1.0 - x[(g, T[down_anchor_index])])

    for l in L:
        for t in T:
            base_flow = gp.quicksum(
                float(_dig(delta_lb_0, [l, b], "δ_lb^0"))
                * (gp.quicksum(y_total[(g, t)] for g in _lookup(G_b, b, "G_b")) - float(_dig(d_bt, [b, t], "d_bt")))
                for b in B
            )
            model.addConstr(base_flow <= float(_lookup(F_l_0, l, "F_l^0")))
            model.addConstr(base_flow >= -float(_lookup(F_l_0, l, "F_l^0")))

    for c in L:
        for l in L:
            for t in T:
                contingency_flow = gp.quicksum(
                    float(_dig(delta_lb_c, [c, l, b], "δ_lb^c"))
                    * (gp.quicksum(y_total[(g, t)] for g in _lookup(G_b, b, "G_b")) - float(_dig(d_bt, [b, t], "d_bt")))
                    for b in B
                )
                model.addConstr(contingency_flow <= float(_dig(F_l_c, [l, c], "F_l^c")))
                model.addConstr(contingency_flow >= -float(_dig(F_l_c, [l, c], "F_l^c")))

    model.optimize()

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "best_bound": model.ObjBound if model.Status not in [3,4] else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "x_gt": {f"{g},{t}": (x[(g, t)].X if has_solution else None) for g in G for t in T},
        "z_gt": {f"{g},{t}": (z[(g, t)].X if has_solution else None) for g in G for t in T},
        "w_gt": {f"{g},{t}": (w[(g, t)].X if has_solution else None) for g in G for t in T},
        "y_gt": {f"{g},{t}": (y_total[(g, t)].X if has_solution else None) for g in G for t in T},
        "y_gt^k": {f"{g},{t},{k}": (y_seg[(g, t, k)].X if has_solution else None) for g in G for t in T for k in K},
        "r_gt": {f"{g},{t}": (r[(g, t)].X if has_solution else None) for g in G for t in T},
    }


def solve(data):
    if data.get("marginal_bid_resolution"):
        from grid_bids import grid_solve
        return grid_solve(data)[1]
    results=[]
    for h,block in enumerate(data['daily_blocks']):
        day=dict(data);day['T']=block
        result=_solve_day(day);result.update(day_index=h+1,periods=block)
        result['initial_commitment']={g:result['x_gt'][f'{g},{block[0]}'] for g in data['G']}
        result['terminal_commitment']={g:result['x_gt'][f'{g},{block[-1]}'] for g in data['G']}
        result['terminal_generation']={g:result['y_gt'][f'{g},{block[-1]}'] for g in data['G']}
        results.append(result)
    return {'status':'independent_day_results','objective':None,'cases':results,'interpretation':'No initial-state interface exists in selected02. These are independent 24-period batches; their costs are not a 54-period joint optimal value.'}

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
