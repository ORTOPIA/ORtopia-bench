import gurobipy as gp
from gurobipy import GRB


SCHEMA_VERSION = "benchmark.template.v1"
PROBLEM_ID = "P0436"
INSTANCE_SHA256 = "6661e042f23fe3c0f672000b083c2fab601cb6e6c195f45efa7f64891223d8df"


def _json_str(s):
    text = str(s).replace("\\", "\\\\").replace('"', '\\"')
    return '"' + text + '"'


def _edge_key(edge):
    if isinstance(edge, str):
        return edge
    return "[" + ",".join(_json_str(x) for x in edge) + "]"


def _key2(hid, entity):
    return "[" + str(int(hid)) + "," + _json_str(entity) + "]"


def _key3(hid, entity, t):
    return "[" + str(int(hid)) + "," + _json_str(entity) + "," + str(int(t)) + "]"


def _parse_instance(data):
    T = int(data["T"])
    idx_sets = data["index_sets"]
    N = [str(x) for x in idx_sets["N"]]
    E_raw = list(idx_sets["E"])
    E_keys = [_edge_key(e) for e in E_raw]
    G = [str(x) for x in idx_sets["G"]]
    B = [str(x) for x in idx_sets["B"]]
    Omega = [str(x) for x in idx_sets["Omega"]]
    G_i = {str(k): [str(x) for x in v] for k, v in idx_sets["G_i"].items()}
    B_i = {str(k): [str(x) for x in v] for k, v in idx_sets["B_i"].items()}

    out_edges = {i: [] for i in N}
    in_edges = {i: [] for i in N}
    edge_endpoints = {}
    for e, ek in zip(E_raw, E_keys):
        u_bus, v_bus = str(e[0]), str(e[1])
        out_edges[u_bus].append(ek)
        in_edges[v_bus].append(ek)
        edge_endpoints[ek] = (u_bus, v_bus)

    dp_raw = data["demand"]["dp"]
    dq_raw = data["demand"]["dq"]
    dp = {}
    dq = {}
    for idx_i, bus in enumerate(N):
        row_p = dp_raw[bus] if isinstance(dp_raw, dict) else dp_raw[idx_i]
        row_q = dq_raw[bus] if isinstance(dq_raw, dict) else dq_raw[idx_i]
        for t in range(1, T + 1):
            dp[(bus, t)] = float(row_p[str(t)] if isinstance(row_p, dict) else row_p[t - 1])
            dq[(bus, t)] = float(row_q[str(t)] if isinstance(row_q, dict) else row_q[t - 1])

    R_line = {ek: float(data["line_data"]["R"][ek]) for ek in E_keys}
    X_line = {ek: float(data["line_data"]["X"][ek]) for ek in E_keys}
    W_line = {ek: float(data["line_data"]["W"][ek]) for ek in E_keys}

    dt_raw = data["period_duration"]
    Delta = {
        t: float(dt_raw[str(t)] if isinstance(dt_raw, dict) else dt_raw[t - 1])
        for t in range(1, T + 1)
    }

    w_init = {b: float(data["battery"]["initial_inventory"][b]) for b in B}
    I_bar = {b: float(data["battery"]["energy"][b]) for b in B}
    u_bar = {b: float(data["battery"]["apparent_power"][b]) for b in B}

    eff_pieces = {}
    for b in B:
        raw_p = data["efficiency_pieces"][b]
        if isinstance(raw_p, list):
            eff_pieces[b] = [(float(item["alpha"]), float(item["beta"])) for item in raw_p]
        else:
            eff_pieces[b] = [(float(item["alpha"]), float(item["beta"])) for item in raw_p.values()]

    c_B = {b: float(data["costs"]["investment"][b]) for b in B}
    c_l = float(data["costs"]["mismatch"])
    c_g1 = {g: float(data["costs"]["linear"][g]) for g in G}
    c_g2 = {g: float(data["costs"]["quadratic"][g]) for g in G}

    V_lo = {i: float(data["voltage_bounds"]["lower"][i]) for i in N}
    V_hi = {i: float(data["voltage_bounds"]["upper"][i]) for i in N}

    sp_lo = {g: float(data["generation_bounds"]["sp_lower"][g]) for g in G}
    sp_hi = {g: float(data["generation_bounds"]["sp_upper"][g]) for g in G}
    sq_lo = {g: float(data["generation_bounds"]["sq_lower"][g]) for g in G}
    sq_hi = {g: float(data["generation_bounds"]["sq_upper"][g]) for g in G}

    R_down = {g: float(data["ramp_bounds"]["down"][g]) for g in G}
    R_up = {g: float(data["ramp_bounds"]["up"][g]) for g in G}
    M_val = float(data["M"])

    p_wait_raw = data["probabilities"]["waiting"]
    p_wait = {
        d: float(p_wait_raw[str(d)] if isinstance(p_wait_raw, dict) else p_wait_raw[d - 1])
        for d in range(1, T + 1)
    }
    p_scen = {om: float(data["probabilities"]["scenario"][om]) for om in Omega}
    p_joint_raw = data["probabilities"].get("joint")
    p_joint = {}
    for d in range(1, T + 1):
        for om in Omega:
            if p_joint_raw is not None:
                p_joint[(d, om)] = float(p_joint_raw[str(d)][om])
            else:
                p_joint[(d, om)] = p_wait[d] * p_scen[om]

    tau_rec = {om: int(data["recovery_duration"][om]) for om in Omega}

    nodes = sorted(list(data["history_tree"]), key=lambda n: int(n["id"]))
    nodes_by_id = {int(n["id"]): n for n in nodes}
    children_map = {int(n["id"]): [] for n in nodes}
    child_lookup = {}
    root_id = None
    for n in nodes:
        hid = int(n["id"])
        pid = n["parent_id"]
        if pid is None:
            root_id = hid
        else:
            pid_int = int(pid)
            children_map[pid_int].append(hid)
            child_lookup[(pid_int, int(n["waiting_offset"]), str(n["observed_scenario"]))] = hid

    path_prob = {root_id: 1.0}
    queue = [root_id]
    head = 0
    while head < len(queue):
        curr = queue[head]
        head += 1
        for ch in children_map[curr]:
            chn = nodes_by_id[ch]
            d_off = int(chn["waiting_offset"])
            om = str(chn["observed_scenario"])
            path_prob[ch] = path_prob[curr] * p_joint[(d_off, om)]
            queue.append(ch)

    p_d_sum = {d: sum(p_joint[(d, om)] for om in Omega) for d in range(1, T + 1)}
    period_weight = {}
    for n in nodes:
        hid = int(n["id"])
        t_D = int(n["start"])
        rec = 0 if n["parent_id"] is None else tau_rec[str(n["observed_scenario"])]
        for t in range(t_D, T + 1):
            rho = 0.0
            for d in range(1, T + 1):
                if t <= t_D + rec + d - 1:
                    rho += p_d_sum[d]
            period_weight[(hid, t)] = path_prob[hid] * rho

    fi_raw = data["failure_indicators"]

    return {
        "T": T,
        "N": N,
        "E_keys": E_keys,
        "G": G,
        "B": B,
        "Omega": Omega,
        "G_i": G_i,
        "B_i": B_i,
        "out_edges": out_edges,
        "in_edges": in_edges,
        "edge_endpoints": edge_endpoints,
        "dp": dp,
        "dq": dq,
        "R_line": R_line,
        "X_line": X_line,
        "W_line": W_line,
        "Delta": Delta,
        "w_init": w_init,
        "I_bar": I_bar,
        "u_bar": u_bar,
        "eff_pieces": eff_pieces,
        "c_B": c_B,
        "c_l": c_l,
        "c_g1": c_g1,
        "c_g2": c_g2,
        "V_lo": V_lo,
        "V_hi": V_hi,
        "sp_lo": sp_lo,
        "sp_hi": sp_hi,
        "sq_lo": sq_lo,
        "sq_hi": sq_hi,
        "R_down": R_down,
        "R_up": R_up,
        "M_val": M_val,
        "p_wait": p_wait,
        "p_scen": p_scen,
        "p_joint": p_joint,
        "tau_rec": tau_rec,
        "nodes": nodes,
        "nodes_by_id": nodes_by_id,
        "root_id": root_id,
        "child_lookup": child_lookup,
        "period_weight": period_weight,
        "fi_raw": fi_raw,
    }


def build_model(data):
    inst = _parse_instance(data)
    T = inst["T"]
    N = inst["N"]
    E_keys = inst["E_keys"]
    G = inst["G"]
    B = inst["B"]
    G_i = inst["G_i"]
    B_i = inst["B_i"]
    out_edges = inst["out_edges"]
    in_edges = inst["in_edges"]
    edge_endpoints = inst["edge_endpoints"]
    dp = inst["dp"]
    dq = inst["dq"]
    R_line = inst["R_line"]
    X_line = inst["X_line"]
    W_line = inst["W_line"]
    Delta = inst["Delta"]
    w_init = inst["w_init"]
    I_bar = inst["I_bar"]
    u_bar = inst["u_bar"]
    eff_pieces = inst["eff_pieces"]
    c_B = inst["c_B"]
    c_l = inst["c_l"]
    c_g1 = inst["c_g1"]
    c_g2 = inst["c_g2"]
    V_lo = inst["V_lo"]
    V_hi = inst["V_hi"]
    sp_lo = inst["sp_lo"]
    sp_hi = inst["sp_hi"]
    sq_lo = inst["sq_lo"]
    sq_hi = inst["sq_hi"]
    R_down = inst["R_down"]
    R_up = inst["R_up"]
    M_val = inst["M_val"]
    nodes = inst["nodes"]
    period_weight = inst["period_weight"]
    fi_raw = inst["fi_raw"]

    model = gp.Model("multistage_stochastic_grid_storage")
    model.Params.BarQCPConvTol = 1e-8

    u_var = {}
    for b in B:
        u_var[b] = model.addVar(lb=0.0, ub=u_bar[b], name=f"u_{b}")

    sp_var = {}
    sq_var = {}
    V_var = {}
    P_var = {}
    Q_var = {}
    w_var = {}
    y_var = {}
    zp_var = {}
    zq_var = {}
    Lp_plus_var = {}
    Lp_minus_var = {}
    Lq_plus_var = {}
    Lq_minus_var = {}

    B_line_cache = {}
    B_gen_cache = {}

    for n in nodes:
        hid = int(n["id"])
        t_D = int(n["start"])
        fi_h = fi_raw[str(hid)]
        fi_line_h = fi_h["line"]
        fi_gen_h = fi_h["generator"]

        for t in range(t_D, T + 1):
            t_str = str(t)
            fi_line_ht = fi_line_h[t_str]
            fi_gen_ht = fi_gen_h[t_str]

            for g in G:
                bg = int(fi_gen_ht[g])
                B_gen_cache[(hid, g, t)] = bg
                if bg == 1:
                    sp_var[(hid, g, t)] = model.addVar(lb=0.0, ub=0.0)
                    sq_var[(hid, g, t)] = model.addVar(lb=0.0, ub=0.0)
                else:
                    sp_var[(hid, g, t)] = model.addVar(lb=sp_lo[g], ub=sp_hi[g])
                    sq_var[(hid, g, t)] = model.addVar(lb=sq_lo[g], ub=sq_hi[g])

            for i in N:
                V_var[(hid, i, t)] = model.addVar(lb=V_lo[i], ub=V_hi[i])
                Lp_plus_var[(hid, i, t)] = model.addVar(lb=0.0)
                Lp_minus_var[(hid, i, t)] = model.addVar(lb=0.0)
                Lq_plus_var[(hid, i, t)] = model.addVar(lb=0.0)
                Lq_minus_var[(hid, i, t)] = model.addVar(lb=0.0)

            for ek in E_keys:
                bl = int(fi_line_ht[ek])
                B_line_cache[(hid, ek, t)] = bl
                W_e = W_line[ek]
                if bl == 1 or W_e == 0.0:
                    P_var[(hid, ek, t)] = model.addVar(lb=0.0, ub=0.0)
                    Q_var[(hid, ek, t)] = model.addVar(lb=0.0, ub=0.0)
                else:
                    P_var[(hid, ek, t)] = model.addVar(lb=-W_e, ub=W_e)
                    Q_var[(hid, ek, t)] = model.addVar(lb=-W_e, ub=W_e)

            for b in B:
                ub_b = u_bar[b]
                w_var[(hid, b, t)] = model.addVar(lb=0.0, ub=I_bar[b])
                y_var[(hid, b, t)] = model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY)
                if ub_b == 0.0:
                    zp_var[(hid, b, t)] = model.addVar(lb=0.0, ub=0.0)
                    zq_var[(hid, b, t)] = model.addVar(lb=0.0, ub=0.0)
                else:
                    zp_var[(hid, b, t)] = model.addVar(lb=-ub_b, ub=ub_b)
                    zq_var[(hid, b, t)] = model.addVar(lb=-ub_b, ub=ub_b)

    quad_obj = gp.QuadExpr()
    lin_coeffs = []
    lin_vars = []
    q_coeffs = []
    q_vars1 = []
    q_vars2 = []

    for b in B:
        lin_coeffs.append(c_B[b])
        lin_vars.append(u_var[b])

    for n in nodes:
        hid = int(n["id"])
        t_D = int(n["start"])
        for t in range(t_D, T + 1):
            wt = period_weight[(hid, t)]
            if wt == 0.0:
                continue
            wt_cl = wt * c_l
            for i in N:
                lin_coeffs.extend((wt_cl, wt_cl, wt_cl, wt_cl))
                lin_vars.extend((
                    Lp_plus_var[(hid, i, t)],
                    Lp_minus_var[(hid, i, t)],
                    Lq_plus_var[(hid, i, t)],
                    Lq_minus_var[(hid, i, t)],
                ))
            for g in G:
                v_sp = sp_var[(hid, g, t)]
                if c_g1[g] != 0.0:
                    lin_coeffs.append(wt * c_g1[g])
                    lin_vars.append(v_sp)
                if c_g2[g] != 0.0:
                    q_coeffs.append(wt * c_g2[g])
                    q_vars1.append(v_sp)
                    q_vars2.append(v_sp)

    if lin_vars:
        quad_obj.addTerms(lin_coeffs, lin_vars)
    if q_vars1:
        quad_obj.addTerms(q_coeffs, q_vars1, q_vars2)
    model.setObjective(quad_obj, GRB.MINIMIZE)

    for n in nodes:
        hid = int(n["id"])
        pid = n["parent_id"]
        pid_int = None if pid is None else int(pid)
        t_D = int(n["start"])

        for t in range(t_D, T + 1):
            for i in N:
                lhs_p = gp.LinExpr()
                lhs_q = gp.LinExpr()
                for b in B_i[i]:
                    lhs_p.addTerms(1.0, zp_var[(hid, b, t)])
                    lhs_q.addTerms(1.0, zq_var[(hid, b, t)])
                for g in G_i[i]:
                    lhs_p.addTerms(1.0, sp_var[(hid, g, t)])
                    lhs_q.addTerms(1.0, sq_var[(hid, g, t)])
                lhs_p.addTerms(1.0, Lp_plus_var[(hid, i, t)])
                lhs_p.addTerms(-1.0, Lp_minus_var[(hid, i, t)])
                lhs_q.addTerms(1.0, Lq_plus_var[(hid, i, t)])
                lhs_q.addTerms(-1.0, Lq_minus_var[(hid, i, t)])
                for ek in out_edges[i]:
                    lhs_p.addTerms(-1.0, P_var[(hid, ek, t)])
                    lhs_q.addTerms(-1.0, Q_var[(hid, ek, t)])
                for ek in in_edges[i]:
                    lhs_p.addTerms(1.0, P_var[(hid, ek, t)])
                    lhs_q.addTerms(1.0, Q_var[(hid, ek, t)])
                model.addLConstr(lhs_p, GRB.EQUAL, dp[(i, t)])
                model.addLConstr(lhs_q, GRB.EQUAL, dq[(i, t)])

            for ek in E_keys:
                bl = B_line_cache[(hid, ek, t)]
                u_bus, v_bus = edge_endpoints[ek]
                P_v = P_var[(hid, ek, t)]
                Q_v = Q_var[(hid, ek, t)]
                V_u = V_var[(hid, u_bus, t)]
                V_v = V_var[(hid, v_bus, t)]
                if bl == 0:
                    W_e = W_line[ek]
                    if W_e > 0.0:
                        model.addQConstr(P_v * P_v + Q_v * Q_v <= W_e * W_e)
                    expr_v = gp.LinExpr(
                        [1.0, -1.0, 2.0 * R_line[ek], 2.0 * X_line[ek]],
                        [V_v, V_u, P_v, Q_v],
                    )
                    model.addLConstr(expr_v, GRB.EQUAL, 0.0)
                else:
                    expr_v = gp.LinExpr([1.0, -1.0], [V_v, V_u])
                    model.addLConstr(expr_v, GRB.LESS_EQUAL, M_val)
                    model.addLConstr(expr_v, GRB.GREATER_EQUAL, -M_val)

            if pid_int is None:
                if t >= 2:
                    for g in G:
                        diff_s = gp.LinExpr([1.0, -1.0], [sp_var[(hid, g, t)], sp_var[(hid, g, t - 1)]])
                        model.addLConstr(diff_s, GRB.GREATER_EQUAL, R_down[g])
                        model.addLConstr(diff_s, GRB.LESS_EQUAL, R_up[g])
            else:
                for g in G:
                    bg = B_gen_cache[(hid, g, t)]
                    prev_sp = sp_var[(pid_int, g, t_D - 1)] if t == t_D else sp_var[(hid, g, t - 1)]
                    diff_s = gp.LinExpr([1.0, -1.0], [sp_var[(hid, g, t)], prev_sp])
                    model.addLConstr(diff_s, GRB.GREATER_EQUAL, R_down[g] - bg * M_val)
                    model.addLConstr(diff_s, GRB.LESS_EQUAL, R_up[g] + bg * M_val)

            dt_val = Delta[t]
            for b in B:
                w_cur = w_var[(hid, b, t)]
                y_cur = y_var[(hid, b, t)]
                zp_cur = zp_var[(hid, b, t)]
                zq_cur = zq_var[(hid, b, t)]

                if pid_int is None and t == 1:
                    expr_w = gp.LinExpr([1.0, dt_val], [w_cur, y_cur])
                    model.addLConstr(expr_w, GRB.EQUAL, w_init[b])
                else:
                    prev_w = w_var[(pid_int, b, t_D - 1)] if (pid_int is not None and t == t_D) else w_var[(hid, b, t - 1)]
                    expr_w = gp.LinExpr([1.0, -1.0, dt_val], [w_cur, prev_w, y_cur])
                    model.addLConstr(expr_w, GRB.EQUAL, 0.0)

                if u_bar[b] > 0.0:
                    model.addQConstr(zp_cur * zp_cur + zq_cur * zq_cur <= u_var[b] * u_var[b])

                for alpha_l, beta_l in eff_pieces[b]:
                    expr_eff = gp.LinExpr([1.0, -alpha_l], [zp_cur, y_cur])
                    model.addLConstr(expr_eff, GRB.LESS_EQUAL, beta_l)

    ctx = {
        "inst": inst,
        "u_var": u_var,
        "sp_var": sp_var,
        "sq_var": sq_var,
        "V_var": V_var,
        "P_var": P_var,
        "Q_var": Q_var,
        "w_var": w_var,
        "y_var": y_var,
        "zp_var": zp_var,
        "zq_var": zq_var,
        "Lp_plus_var": Lp_plus_var,
        "Lp_minus_var": Lp_minus_var,
        "Lq_plus_var": Lq_plus_var,
        "Lq_minus_var": Lq_minus_var,
        "B_line_cache": B_line_cache,
        "B_gen_cache": B_gen_cache,
    }
    return model, ctx


def solution_value(data, answer):
    inst = _parse_instance(data)
    T = inst["T"]
    N = inst["N"]
    G = inst["G"]
    B = inst["B"]
    Omega = inst["Omega"]
    c_B = inst["c_B"]
    c_l = inst["c_l"]
    c_g1 = inst["c_g1"]
    c_g2 = inst["c_g2"]
    p_wait = inst["p_wait"]
    p_scen = inst["p_scen"]
    p_joint = inst["p_joint"]
    tau_rec = inst["tau_rec"]
    nodes = inst["nodes"]
    root_id = inst["root_id"]
    child_lookup = inst["child_lookup"]

    variables = answer["decisions"]["variables"]
    sp_d = variables["sp"]
    u_d = variables["u"]
    Lp_p = variables["Lp_plus"]
    Lp_m = variables["Lp_minus"]
    Lq_p = variables["Lq_plus"]
    Lq_m = variables["Lq_minus"]

    stage_cost = {}
    for n in nodes:
        hid = int(n["id"])
        t_D = int(n["start"])
        sc = {}
        for t in range(t_D, T + 1):
            mism = 0.0
            for i in N:
                k = _key3(hid, i, t)
                mism += float(Lp_p[k]) + float(Lp_m[k]) + float(Lq_p[k]) + float(Lq_m[k])
            gen_c = 0.0
            for g in G:
                sv = float(sp_d[_key3(hid, g, t)])
                gen_c += c_g2[g] * sv * sv + c_g1[g] * sv
            sc[t] = c_l * mism + gen_c
        stage_cost[hid] = sc

    f_val = {}
    non_root_sorted = sorted(
        [n for n in nodes if n["parent_id"] is not None],
        key=lambda x: int(x["start"]),
        reverse=True,
    )
    for n in non_root_sorted:
        hid = int(n["id"])
        t_D = int(n["start"])
        rec = tau_rec[str(n["observed_scenario"])]
        sc = stage_cost[hid]
        cum = {}
        running = 0.0
        for t in range(t_D, T + 1):
            running += sc[t]
            cum[t] = running
        total = 0.0
        for d in range(1, T + 1):
            j_d = t_D + rec + d
            c_part = cum[min(j_d - 1, T)]
            for om in Omega:
                prob = p_wait[d] * p_scen[om]
                cont = f_val[child_lookup[(hid, d, om)]] if j_d <= T else 0.0
                total += prob * (c_part + cont)
        f_val[hid] = total

    inv_cost = sum(c_B[b] * float(u_d[_key2(root_id, b)]) for b in B)
    sc0 = stage_cost[root_id]
    cum0 = {}
    running = 0.0
    for t in range(1, T + 1):
        running += sc0[t]
        cum0[t] = running
    op_and_cont = 0.0
    for t in range(1, T + 1):
        c_part = cum0[t]
        for om in Omega:
            prob = p_joint[(t, om)]
            cont = f_val[child_lookup[(root_id, t, om)]] if (1 + t) <= T else 0.0
            op_and_cont += prob * (c_part + cont)
    return float(inv_cost + op_and_cont)


def extract_solution(model, ctx, data):
    if model.SolCount <= 0:
        raise RuntimeError(f"Gurobi did not produce a feasible solution (status={model.Status}).")

    inst = ctx["inst"]
    T = inst["T"]
    N = inst["N"]
    E_keys = inst["E_keys"]
    G = inst["G"]
    B = inst["B"]
    nodes = inst["nodes"]
    w_init = inst["w_init"]
    I_bar = inst["I_bar"]
    u_bar = inst["u_bar"]
    V_lo = inst["V_lo"]
    V_hi = inst["V_hi"]
    sp_lo = inst["sp_lo"]
    sp_hi = inst["sp_hi"]
    sq_lo = inst["sq_lo"]
    sq_hi = inst["sq_hi"]

    u_var = ctx["u_var"]
    sp_var = ctx["sp_var"]
    sq_var = ctx["sq_var"]
    V_var = ctx["V_var"]
    P_var = ctx["P_var"]
    Q_var = ctx["Q_var"]
    w_var = ctx["w_var"]
    y_var = ctx["y_var"]
    zp_var = ctx["zp_var"]
    zq_var = ctx["zq_var"]
    Lp_plus_var = ctx["Lp_plus_var"]
    Lp_minus_var = ctx["Lp_minus_var"]
    Lq_plus_var = ctx["Lq_plus_var"]
    Lq_minus_var = ctx["Lq_minus_var"]
    B_line_cache = ctx["B_line_cache"]
    B_gen_cache = ctx["B_gen_cache"]

    u_vals = {b: min(u_bar[b], max(0.0, float(u_var[b].X))) for b in B}

    sp_vals = {}
    sq_vals = {}
    V_vals = {}
    P_vals = {}
    Q_vals = {}
    w_vals = {}
    y_vals = {}
    zp_vals = {}
    zq_vals = {}
    Lp_plus_vals = {}
    Lp_minus_vals = {}
    Lq_plus_vals = {}
    Lq_minus_vals = {}

    for n in nodes:
        hid = int(n["id"])
        t_D = int(n["start"])
        for t in range(t_D, T + 1):
            for g in G:
                if B_gen_cache[(hid, g, t)] == 1:
                    sp_vals[(hid, g, t)] = 0.0
                    sq_vals[(hid, g, t)] = 0.0
                else:
                    sp_vals[(hid, g, t)] = min(sp_hi[g], max(sp_lo[g], float(sp_var[(hid, g, t)].X)))
                    sq_vals[(hid, g, t)] = min(sq_hi[g], max(sq_lo[g], float(sq_var[(hid, g, t)].X)))
            for i in N:
                V_vals[(hid, i, t)] = min(V_hi[i], max(V_lo[i], float(V_var[(hid, i, t)].X)))
                Lp_plus_vals[(hid, i, t)] = max(0.0, float(Lp_plus_var[(hid, i, t)].X))
                Lp_minus_vals[(hid, i, t)] = max(0.0, float(Lp_minus_var[(hid, i, t)].X))
                Lq_plus_vals[(hid, i, t)] = max(0.0, float(Lq_plus_var[(hid, i, t)].X))
                Lq_minus_vals[(hid, i, t)] = max(0.0, float(Lq_minus_var[(hid, i, t)].X))
            for ek in E_keys:
                if B_line_cache[(hid, ek, t)] == 1:
                    P_vals[(hid, ek, t)] = 0.0
                    Q_vals[(hid, ek, t)] = 0.0
                else:
                    P_vals[(hid, ek, t)] = float(P_var[(hid, ek, t)].X)
                    Q_vals[(hid, ek, t)] = float(Q_var[(hid, ek, t)].X)
            for b in B:
                w_vals[(hid, b, t)] = min(I_bar[b], max(0.0, float(w_var[(hid, b, t)].X)))
                y_vals[(hid, b, t)] = float(y_var[(hid, b, t)].X)
                zp_vals[(hid, b, t)] = float(zp_var[(hid, b, t)].X)
                zq_vals[(hid, b, t)] = float(zq_var[(hid, b, t)].X)

    sp_out = {}
    sq_out = {}
    V_out = {}
    P_out = {}
    Q_out = {}
    w_out = {}
    y_out = {}
    zp_out = {}
    zq_out = {}
    u_out = {}
    Lp_plus_out = {}
    Lp_minus_out = {}
    Lq_plus_out = {}
    Lq_minus_out = {}

    for n in nodes:
        hid = int(n["id"])
        pid = n["parent_id"]
        t_D = int(n["start"])

        for t in range(t_D, T + 1):
            for g in G:
                sp_out[_key3(hid, g, t)] = sp_vals[(hid, g, t)]
                sq_out[_key3(hid, g, t)] = sq_vals[(hid, g, t)]
            for i in N:
                k = _key3(hid, i, t)
                V_out[k] = V_vals[(hid, i, t)]
                Lp_plus_out[k] = Lp_plus_vals[(hid, i, t)]
                Lp_minus_out[k] = Lp_minus_vals[(hid, i, t)]
                Lq_plus_out[k] = Lq_plus_vals[(hid, i, t)]
                Lq_minus_out[k] = Lq_minus_vals[(hid, i, t)]
            for ek in E_keys:
                k = _key3(hid, ek, t)
                P_out[k] = P_vals[(hid, ek, t)]
                Q_out[k] = Q_vals[(hid, ek, t)]
            for b in B:
                k = _key3(hid, b, t)
                y_out[k] = y_vals[(hid, b, t)]
                zp_out[k] = zp_vals[(hid, b, t)]
                zq_out[k] = zq_vals[(hid, b, t)]

        if pid is not None:
            pid_int = int(pid)
            for g in G:
                sp_out[_key3(hid, g, t_D - 1)] = sp_vals[(pid_int, g, t_D - 1)]

        for b in B:
            u_out[_key2(hid, b)] = u_vals[b]
            if pid is None:
                w_out[_key3(hid, b, 0)] = w_init[b]
            else:
                w_out[_key3(hid, b, t_D - 1)] = w_vals[(int(pid), b, t_D - 1)]
            for t in range(t_D, T + 1):
                w_out[_key3(hid, b, t)] = w_vals[(hid, b, t)]

    answer = {
        "schema_version": SCHEMA_VERSION,
        "problem_id": PROBLEM_ID,
        "instance_sha256": INSTANCE_SHA256,
        "decisions": {
            "variables": {
                "sp": sp_out,
                "sq": sq_out,
                "V": V_out,
                "P": P_out,
                "Q": Q_out,
                "w": w_out,
                "y": y_out,
                "zp": zp_out,
                "zq": zq_out,
                "u": u_out,
                "Lp_plus": Lp_plus_out,
                "Lp_minus": Lp_minus_out,
                "Lq_plus": Lq_plus_out,
                "Lq_minus": Lq_minus_out,
            },
            "objective_value": 0.0,
            "instance_id": str(data["metadata"]["instance_id"]),
        },
    }
    answer["decisions"]["objective_value"] = solution_value(data, answer)
    return answer
