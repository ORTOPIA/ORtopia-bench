import gurobipy as gp
from gurobipy import GRB


SCHEMA_VERSION = "benchmark.template.v1"
PROBLEM_ID = "P0436"
INSTANCE_SHA256 = "6533f05d5edb7798cf81d16c27154d376b88979309748f346f99971b9ceab557"


def _json_str(value):
    escaped = str(value).replace("\\", "\\\\").replace('"', '\\"')
    return '"' + escaped + '"'


def _key2(hid, entity):
    return f"[{hid},{_json_str(entity)}]"


def _key3(hid, entity, t):
    return f"[{hid},{_json_str(entity)},{t}]"


def _edge_str(edge):
    return f"[{_json_str(edge[0])},{_json_str(edge[1])}]"


def _get_demand(data, buses, T):
    raw_dp = data["demand"]["dp"]
    raw_dq = data["demand"]["dq"]
    dp = {}
    dq = {}
    if isinstance(raw_dp, dict):
        for i in buses:
            row_p = raw_dp[i]
            row_q = raw_dq[i]
            if isinstance(row_p, dict):
                dp[i] = [float(row_p[str(t)]) for t in range(1, T + 1)]
                dq[i] = [float(row_q[str(t)]) for t in range(1, T + 1)]
            else:
                dp[i] = [float(row_p[t - 1]) for t in range(1, T + 1)]
                dq[i] = [float(row_q[t - 1]) for t in range(1, T + 1)]
    else:
        for idx, i in enumerate(buses):
            dp[i] = [float(raw_dp[idx][t - 1]) for t in range(1, T + 1)]
            dq[i] = [float(raw_dq[idx][t - 1]) for t in range(1, T + 1)]
    return dp, dq


def _compute_weights(data):
    T = int(data["T"])
    omega_list = list(data["index_sets"]["Omega"])
    probs = data["probabilities"]
    p_wait = [float(x) for x in probs["waiting"]]
    p_scen = {om: float(probs["scenario"][om]) for om in omega_list}
    joint = probs.get("joint")
    recovery = {om: int(data["recovery_duration"][om]) for om in omega_list}

    def p_joint(d, om):
        if joint is not None and str(d) in joint and om in joint[str(d)]:
            return float(joint[str(d)][om])
        return p_wait[d - 1] * p_scen[om]

    p_d_total = {
        d: sum(p_joint(d, om) for om in omega_list)
        for d in range(1, T + 1)
    }

    tree = data["history_tree"]
    nodes_by_id = {int(node["id"]): node for node in tree}
    pi = {}

    def get_pi(hid):
        if hid in pi:
            return pi[hid]
        node = nodes_by_id[hid]
        pid = node["parent_id"]
        if pid is None:
            pi[hid] = 1.0
        else:
            d_wait = int(node["waiting_offset"])
            om = node["observed_scenario"]
            pi[hid] = get_pi(int(pid)) * p_joint(d_wait, om)
        return pi[hid]

    for node in tree:
        get_pi(int(node["id"]))

    mu = {}
    root_id = None
    for node in tree:
        hid = int(node["id"])
        t_start = int(node["start"])
        pid = node["parent_id"]
        if pid is None:
            root_id = hid
            tau = 0
        else:
            tau = recovery[node["observed_scenario"]]
        for t in range(t_start, T + 1):
            d_min = max(1, t - t_start - tau + 1)
            cond_prob = sum(p_d_total[d] for d in range(d_min, T + 1))
            mu[(hid, t)] = pi[hid] * cond_prob

    return root_id, pi, mu


def _get_failure_indicators(data, nodes, edge_strs, gens, T):
    raw_fi = data.get("failure_indicators", {})
    scen_comps = data["index_sets"]["scenario_components"]
    recovery = data["recovery_duration"]
    b_line = {}
    b_gen = {}

    for node in nodes:
        hid = int(node["id"])
        t_start = int(node["start"])
        h_key = str(hid)
        node_fi = raw_fi.get(h_key)
        if node_fi is not None:
            line_fi = node_fi["line"]
            gen_fi = node_fi["generator"]
            for t in range(t_start, T + 1):
                t_key = str(t)
                lt = line_fi[t_key]
                gt = gen_fi[t_key]
                for e_str in edge_strs:
                    b_line[(hid, e_str, t)] = int(lt[e_str])
                for g in gens:
                    b_gen[(hid, g, t)] = int(gt[g])
        else:
            om = node["observed_scenario"]
            comp = scen_comps[om] if om is not None else None
            end_outage = (t_start + int(recovery[om])) if om is not None else -1
            for t in range(t_start, T + 1):
                active_outage = (comp is not None) and (t_start <= t <= end_outage)
                for e_str in edge_strs:
                    val = 1 if (active_outage and comp["type"] == "line" and comp["id"] == e_str) else 0
                    b_line[(hid, e_str, t)] = val
                for g in gens:
                    val = 1 if (active_outage and comp["type"] == "generator" and comp["id"] == g) else 0
                    b_gen[(hid, g, t)] = val

    return b_line, b_gen


def build_model(data):
    T = int(data["T"])
    idx = data["index_sets"]
    buses = list(idx["N"])
    edges = [list(e) for e in idx["E"]]
    edge_strs = [_edge_str(e) for e in edges]
    gens = list(idx["G"])
    bats = list(idx["B"])
    G_i = {i: list(idx["G_i"][i]) for i in buses}
    B_i = {i: list(idx["B_i"][i]) for i in buses}

    out_edges = {i: [] for i in buses}
    in_edges = {i: [] for i in buses}
    edge_endpoints = {}
    for e, e_str in zip(edges, edge_strs):
        u_bus, v_bus = e[0], e[1]
        out_edges[u_bus].append(e_str)
        in_edges[v_bus].append(e_str)
        edge_endpoints[e_str] = (u_bus, v_bus)

    dp, dq = _get_demand(data, buses, T)

    R_line = {e_str: float(data["line_data"]["R"][e_str]) for e_str in edge_strs}
    X_line = {e_str: float(data["line_data"]["X"][e_str]) for e_str in edge_strs}
    W_line = {e_str: float(data["line_data"]["W"][e_str]) for e_str in edge_strs}

    V_lb = {i: float(data["voltage_bounds"]["lower"][i]) for i in buses}
    V_ub = {i: float(data["voltage_bounds"]["upper"][i]) for i in buses}

    gb = data["generation_bounds"]
    sp_lb = {g: float(gb["sp_lower"][g]) for g in gens}
    sp_ub = {g: float(gb["sp_upper"][g]) for g in gens}
    sq_lb = {g: float(gb["sq_lower"][g]) for g in gens}
    sq_ub = {g: float(gb["sq_upper"][g]) for g in gens}

    R_D = {g: float(data["ramp_bounds"]["down"][g]) for g in gens}
    R_U = {g: float(data["ramp_bounds"]["up"][g]) for g in gens}

    bat_data = data["battery"]
    w_init = {b: float(bat_data["initial_inventory"][b]) for b in bats}
    I_bar = {b: float(bat_data["energy"][b]) for b in bats}
    u_bar = {b: float(bat_data["apparent_power"][b]) for b in bats}
    delta_t = [float(x) for x in data["period_duration"]]
    eff_pieces = {
        b: [(float(p["alpha"]), float(p["beta"])) for p in data["efficiency_pieces"][b]]
        for b in bats
    }

    costs = data["costs"]
    c_B = {b: float(costs["investment"][b]) for b in bats}
    c_l = float(costs["mismatch"])
    c_g1 = {g: float(costs["linear"][g]) for g in gens}
    c_g2 = {g: float(costs["quadratic"][g]) for g in gens}
    M_val = float(data["M"])

    nodes = list(data["history_tree"])
    root_id, _pi, mu = _compute_weights(data)
    b_line, b_gen = _get_failure_indicators(data, nodes, edge_strs, gens, T)

    model = gp.Model("multistage_grid_storage_socp")
    model.Params.BarQCPConvTol = 1e-8

    # Investment capacity variables (shared across all history nodes via (2t))
    u_var = {
        b: model.addVar(lb=0.0, ub=u_bar[b], name=f"u_{b}")
        for b in bats
    }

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

    # Pass 1: Create all operating variables for every node and period t in start..T
    for node in nodes:
        hid = int(node["id"])
        t_start = int(node["start"])
        for t in range(t_start, T + 1):
            for g in gens:
                avail = 1 - b_gen[(hid, g, t)]
                sp_var[(hid, g, t)] = model.addVar(
                    lb=sp_lb[g] * avail, ub=sp_ub[g] * avail
                )
                sq_var[(hid, g, t)] = model.addVar(
                    lb=sq_lb[g] * avail, ub=sq_ub[g] * avail
                )
            for i in buses:
                V_var[(hid, i, t)] = model.addVar(lb=V_lb[i], ub=V_ub[i])
                Lp_plus_var[(hid, i, t)] = model.addVar(lb=0.0, ub=GRB.INFINITY)
                Lp_minus_var[(hid, i, t)] = model.addVar(lb=0.0, ub=GRB.INFINITY)
                Lq_plus_var[(hid, i, t)] = model.addVar(lb=0.0, ub=GRB.INFINITY)
                Lq_minus_var[(hid, i, t)] = model.addVar(lb=0.0, ub=GRB.INFINITY)
            for e_str in edge_strs:
                if b_line[(hid, e_str, t)] == 1 or W_line[e_str] <= 0.0:
                    P_var[(hid, e_str, t)] = model.addVar(lb=0.0, ub=0.0)
                    Q_var[(hid, e_str, t)] = model.addVar(lb=0.0, ub=0.0)
                else:
                    w_lim = W_line[e_str]
                    P_var[(hid, e_str, t)] = model.addVar(lb=-w_lim, ub=w_lim)
                    Q_var[(hid, e_str, t)] = model.addVar(lb=-w_lim, ub=w_lim)
            for b in bats:
                w_var[(hid, b, t)] = model.addVar(lb=0.0, ub=I_bar[b])
                y_var[(hid, b, t)] = model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY)
                ub_b = u_bar[b]
                zp_var[(hid, b, t)] = model.addVar(lb=-ub_b, ub=ub_b)
                zq_var[(hid, b, t)] = model.addVar(lb=-ub_b, ub=ub_b)

    # Pass 2: Add all constraints
    for node in nodes:
        hid = int(node["id"])
        pid = node["parent_id"]
        pid_int = int(pid) if pid is not None else None
        t_start = int(node["start"])

        for t in range(t_start, T + 1):
            dt = delta_t[t - 1]

            # Power balance (1b, 1c, 2b, 2c)
            for i in buses:
                lhs_p = (
                    gp.quicksum(zp_var[(hid, b, t)] for b in B_i[i])
                    + gp.quicksum(sp_var[(hid, g, t)] for g in G_i[i])
                    - dp[i][t - 1]
                    + Lp_plus_var[(hid, i, t)]
                    - Lp_minus_var[(hid, i, t)]
                )
                rhs_p = (
                    gp.quicksum(P_var[(hid, e_str, t)] for e_str in out_edges[i])
                    - gp.quicksum(P_var[(hid, e_str, t)] for e_str in in_edges[i])
                )
                model.addConstr(lhs_p == rhs_p)

                lhs_q = (
                    gp.quicksum(zq_var[(hid, b, t)] for b in B_i[i])
                    + gp.quicksum(sq_var[(hid, g, t)] for g in G_i[i])
                    - dq[i][t - 1]
                    + Lq_plus_var[(hid, i, t)]
                    - Lq_minus_var[(hid, i, t)]
                )
                rhs_q = (
                    gp.quicksum(Q_var[(hid, e_str, t)] for e_str in out_edges[i])
                    - gp.quicksum(Q_var[(hid, e_str, t)] for e_str in in_edges[i])
                )
                model.addConstr(lhs_q == rhs_q)

            # Line apparent power limit (1d, 2d) and LinDistFlow voltage drop (1e, 2e, 2f)
            for e_str in edge_strs:
                u_bus, v_bus = edge_endpoints[e_str]
                pv = P_var[(hid, e_str, t)]
                qv = Q_var[(hid, e_str, t)]
                v_diff = V_var[(hid, v_bus, t)] - V_var[(hid, u_bus, t)]
                drop_rhs = -2.0 * (R_line[e_str] * pv + X_line[e_str] * qv)

                if b_line[(hid, e_str, t)] == 0:
                    w_lim = W_line[e_str]
                    if w_lim > 0.0:
                        model.addQConstr(pv * pv + qv * qv <= w_lim * w_lim)
                    model.addConstr(v_diff == drop_rhs)
                else:
                    # P and Q are fixed to 0; explicitly enforce finite-M voltage relaxation
                    model.addConstr(v_diff <= drop_rhs + M_val)
                    model.addConstr(v_diff >= drop_rhs - M_val)

            # Generator ramping (1f, 2g, 2h)
            if pid_int is None:
                if t >= 2:
                    for g in gens:
                        diff = sp_var[(hid, g, t)] - sp_var[(hid, g, t - 1)]
                        model.addConstr(diff >= R_D[g])
                        model.addConstr(diff <= R_U[g])
            else:
                for g in gens:
                    prev_sp = sp_var[(pid_int, g, t - 1)] if t == t_start else sp_var[(hid, g, t - 1)]
                    diff = sp_var[(hid, g, t)] - prev_sp
                    bm = b_gen[(hid, g, t)] * M_val
                    model.addConstr(diff >= R_D[g] - bm)
                    model.addConstr(diff <= R_U[g] + bm)

            # Battery SOC dynamics (1j, 2l), apparent power SOC (1k, 2m), efficiency (1l, 2n)
            for b in bats:
                if pid_int is None and t == 1:
                    prev_w = w_init[b]
                elif t == t_start:
                    prev_w = w_var[(pid_int, b, t - 1)]
                else:
                    prev_w = w_var[(hid, b, t - 1)]

                model.addConstr(w_var[(hid, b, t)] == prev_w - y_var[(hid, b, t)] * dt)

                zpv = zp_var[(hid, b, t)]
                zqv = zq_var[(hid, b, t)]
                uv = u_var[b]
                model.addQConstr(zpv * zpv + zqv * zqv <= uv * uv)

                yv = y_var[(hid, b, t)]
                for alpha, beta in eff_pieces[b]:
                    model.addConstr(zpv <= alpha * yv + beta)

    # Objective function (1a, 2a, C)
    lin_coeffs = []
    lin_vars = []
    quad_coeffs = []
    quad_vars = []

    for b in bats:
        if c_B[b] != 0.0:
            lin_coeffs.append(c_B[b])
            lin_vars.append(u_var[b])

    for (hid, t), weight in mu.items():
        if weight == 0.0:
            continue
        wc_l = weight * c_l
        if wc_l != 0.0:
            for i in buses:
                lin_coeffs.extend((wc_l, wc_l, wc_l, wc_l))
                lin_vars.extend((
                    Lp_plus_var[(hid, i, t)],
                    Lp_minus_var[(hid, i, t)],
                    Lq_plus_var[(hid, i, t)],
                    Lq_minus_var[(hid, i, t)],
                ))
        for g in gens:
            sv = sp_var[(hid, g, t)]
            wc1 = weight * c_g1[g]
            if wc1 != 0.0:
                lin_coeffs.append(wc1)
                lin_vars.append(sv)
            wc2 = weight * c_g2[g]
            if wc2 != 0.0:
                quad_coeffs.append(wc2)
                quad_vars.append(sv)

    obj_expr = gp.QuadExpr()
    if lin_vars:
        obj_expr.addTerms(lin_coeffs, lin_vars)
    if quad_vars:
        obj_expr.addTerms(quad_coeffs, quad_vars, quad_vars)
    model.setObjective(obj_expr, GRB.MINIMIZE)

    ctx = {
        "T": T,
        "buses": buses,
        "edge_strs": edge_strs,
        "gens": gens,
        "bats": bats,
        "nodes": nodes,
        "root_id": root_id,
        "w_init": w_init,
        "I_bar": I_bar,
        "u_bar": u_bar,
        "V_lb": V_lb,
        "V_ub": V_ub,
        "sp_lb": sp_lb,
        "sp_ub": sp_ub,
        "sq_lb": sq_lb,
        "sq_ub": sq_ub,
        "b_line": b_line,
        "b_gen": b_gen,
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
    }
    return model, ctx


def solution_value(data, answer):
    idx = data["index_sets"]
    buses = list(idx["N"])
    gens = list(idx["G"])
    bats = list(idx["B"])

    costs = data["costs"]
    c_B = {b: float(costs["investment"][b]) for b in bats}
    c_l = float(costs["mismatch"])
    c_g1 = {g: float(costs["linear"][g]) for g in gens}
    c_g2 = {g: float(costs["quadratic"][g]) for g in gens}

    root_id, _pi, mu = _compute_weights(data)

    variables = answer["decisions"]["variables"]
    u_vars = variables["u"]
    sp_vars = variables["sp"]
    Lp_plus = variables["Lp_plus"]
    Lp_minus = variables["Lp_minus"]
    Lq_plus = variables["Lq_plus"]
    Lq_minus = variables["Lq_minus"]

    total = 0.0
    for b in bats:
        total += c_B[b] * float(u_vars[_key2(root_id, b)])

    for (hid, t), weight in mu.items():
        if weight == 0.0:
            continue
        period_cost = 0.0
        for i in buses:
            k = _key3(hid, i, t)
            period_cost += c_l * (
                float(Lp_plus[k])
                + float(Lp_minus[k])
                + float(Lq_plus[k])
                + float(Lq_minus[k])
            )
        for g in gens:
            k = _key3(hid, g, t)
            s_val = float(sp_vars[k])
            period_cost += c_g2[g] * (s_val * s_val) + c_g1[g] * s_val
        total += weight * period_cost

    return float(total)


def extract_solution(model, ctx, data):
    if model.SolCount == 0:
        raise RuntimeError(f"Gurobi returned no feasible solution (status={model.Status}).")

    T = ctx["T"]
    buses = ctx["buses"]
    edge_strs = ctx["edge_strs"]
    gens = ctx["gens"]
    bats = ctx["bats"]
    nodes = ctx["nodes"]
    w_init = ctx["w_init"]
    I_bar = ctx["I_bar"]
    u_bar = ctx["u_bar"]
    V_lb = ctx["V_lb"]
    V_ub = ctx["V_ub"]
    sp_lb = ctx["sp_lb"]
    sp_ub = ctx["sp_ub"]
    sq_lb = ctx["sq_lb"]
    sq_ub = ctx["sq_ub"]
    b_line = ctx["b_line"]
    b_gen = ctx["b_gen"]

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

    u_val = {
        b: min(u_bar[b], max(0.0, float(u_var[b].X)))
        for b in bats
    }

    sp_val = {}
    w_val = {}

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

    # Pass 1: Extract operating variables for all nodes and t in start..T
    for node in nodes:
        hid = int(node["id"])
        t_start = int(node["start"])

        for b in bats:
            u_out[_key2(hid, b)] = u_val[b]

        for t in range(t_start, T + 1):
            for g in gens:
                avail = 1 - b_gen[(hid, g, t)]
                s_p = min(sp_ub[g] * avail, max(sp_lb[g] * avail, float(sp_var[(hid, g, t)].X)))
                s_q = min(sq_ub[g] * avail, max(sq_lb[g] * avail, float(sq_var[(hid, g, t)].X)))
                sp_val[(hid, g, t)] = s_p
                sp_out[_key3(hid, g, t)] = s_p
                sq_out[_key3(hid, g, t)] = s_q

            for i in buses:
                k = _key3(hid, i, t)
                V_out[k] = min(V_ub[i], max(V_lb[i], float(V_var[(hid, i, t)].X)))
                Lp_plus_out[k] = max(0.0, float(Lp_plus_var[(hid, i, t)].X))
                Lp_minus_out[k] = max(0.0, float(Lp_minus_var[(hid, i, t)].X))
                Lq_plus_out[k] = max(0.0, float(Lq_plus_var[(hid, i, t)].X))
                Lq_minus_out[k] = max(0.0, float(Lq_minus_var[(hid, i, t)].X))

            for e_str in edge_strs:
                k = _key3(hid, e_str, t)
                if b_line[(hid, e_str, t)] == 1:
                    P_out[k] = 0.0
                    Q_out[k] = 0.0
                else:
                    P_out[k] = float(P_var[(hid, e_str, t)].X)
                    Q_out[k] = float(Q_var[(hid, e_str, t)].X)

            for b in bats:
                k = _key3(hid, b, t)
                wv = min(I_bar[b], max(0.0, float(w_var[(hid, b, t)].X)))
                w_val[(hid, b, t)] = wv
                w_out[k] = wv
                y_out[k] = float(y_var[(hid, b, t)].X)
                zp_out[k] = float(zp_var[(hid, b, t)].X)
                zq_out[k] = float(zq_var[(hid, b, t)].X)

    # Pass 2: Populate initial / inherited state variables at t_start - 1
    for node in nodes:
        hid = int(node["id"])
        pid = node["parent_id"]
        t_start = int(node["start"])
        t_prev = t_start - 1
        if pid is None:
            for b in bats:
                w_out[_key3(hid, b, t_prev)] = w_init[b]
        else:
            pid_int = int(pid)
            for g in gens:
                sp_out[_key3(hid, g, t_prev)] = sp_val[(pid_int, g, t_prev)]
            for b in bats:
                w_out[_key3(hid, b, t_prev)] = w_val[(pid_int, b, t_prev)]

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
            "objective_value": None,
            "instance_id": data["metadata"]["instance_id"],
        },
    }
    answer["decisions"]["objective_value"] = solution_value(data, answer)
    return answer
