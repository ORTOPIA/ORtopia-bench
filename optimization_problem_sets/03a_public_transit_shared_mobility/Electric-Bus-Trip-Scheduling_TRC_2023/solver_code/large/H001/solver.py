import base64
import io
import json
import os
import random
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import Bounds, LinearConstraint, linear_sum_assignment, milp

try:
    import gurobipy as gp
    HAS_GUROBI = True
except Exception:
    HAS_GUROBI = False


def build_arc_tables(S, H, D, L, origin, dest, trip, empty, dwell):
    """Build exact arc list and lookup maps matching the decision contract."""
    arcs = []
    arcs.append(("idle",))
    start_arc = np.zeros((D, S), dtype=np.int64)
    end_arc = np.zeros((D, S), dtype=np.int64)
    for d in range(D):
        for s in range(S):
            start_arc[d, s] = len(arcs)
            arcs.append(("start", d, s))
            end_arc[d, s] = len(arcs)
            arcs.append(("end", d, s))
    wait_arc = np.full((S, H), -1, dtype=np.int64)
    service_arc = {}
    empty_arc = {}
    for t in range(H):
        for s in range(S):
            wait_arc[s, t] = len(arcs)
            arcs.append(("wait", s, t))
        for l in range(L):
            if t + int(trip[l]) + dwell <= H:
                service_arc[(l, t)] = len(arcs)
                arcs.append(("service", l, t))
            if t + int(empty[l]) <= H:
                empty_arc[(l, t)] = len(arcs)
                arcs.append(("empty", l, t))
    return arcs, start_arc, end_arc, wait_arc, service_arc, empty_arc


def verify_solution(
    bus_arr,
    arc_arr,
    arcs,
    S,
    H,
    K,
    D,
    L,
    dwell,
    dh_cost,
    origin,
    dest,
    trip,
    empty,
    min_gap,
    max_gap,
    revenue,
    approach,
    service_rate,
    empty_rate,
    battery,
    activation,
):
    """Independent full verifier of all constraints and exact objective."""
    assert bus_arr.ndim == 1 and arc_arr.ndim == 1 and len(bus_arr) == len(arc_arr)
    assert bus_arr.dtype == np.int64 and arc_arr.dtype == np.int64
    num_arcs = len(arcs)
    assert np.all((bus_arr >= 0) & (bus_arr < K)), "Bus ID out of range"
    assert np.all((arc_arr >= 0) & (arc_arr < num_arcs)), "Arc ID out of range"

    pairs = set(zip(bus_arr.tolist(), arc_arr.tolist()))
    assert len(pairs) == len(bus_arr), "Duplicate (bus, arc) pairs"

    bus_arcs = [[] for _ in range(K)]
    for k, a in zip(bus_arr.tolist(), arc_arr.tolist()):
        bus_arcs[k].append(a)

    service_counts = np.zeros((L, H), dtype=np.int64)
    total_rev = 0
    total_dh = 0
    total_act = 0

    for k in range(K):
        out_O = 0
        in_D = 0
        start_d = np.zeros(D, dtype=np.int64)
        end_d = np.zeros(D, dtype=np.int64)
        node_bal = {}
        s_ticks_dwell = 0
        e_ticks = 0
        is_active = False

        for a in bus_arcs[k]:
            info = arcs[a]
            kind = info[0]
            if kind == "idle":
                out_O += 1
                in_D += 1
            elif kind == "start":
                _, dd, s = info
                out_O += 1
                start_d[dd] += 1
                node_bal[(s, 0)] = node_bal.get((s, 0), 0) + 1
                e_ticks += int(approach[dd, s])
                total_dh += dh_cost * int(approach[dd, s])
                is_active = True
            elif kind == "end":
                _, dd, s = info
                in_D += 1
                end_d[dd] += 1
                node_bal[(s, H)] = node_bal.get((s, H), 0) - 1
                e_ticks += int(approach[dd, s])
                total_dh += dh_cost * int(approach[dd, s])
            elif kind == "wait":
                _, s, t = info
                node_bal[(s, t)] = node_bal.get((s, t), 0) - 1
                node_bal[(s, t + 1)] = node_bal.get((s, t + 1), 0) + 1
            elif kind == "service":
                _, l, t = info
                u, v = int(origin[l]), int(dest[l])
                dur = int(trip[l]) + dwell
                node_bal[(u, t)] = node_bal.get((u, t), 0) - 1
                node_bal[(v, t + dur)] = node_bal.get((v, t + dur), 0) + 1
                s_ticks_dwell += dur
                service_counts[l, t] += 1
                total_rev += int(revenue[l])
            elif kind == "empty":
                _, l, t = info
                u, v = int(origin[l]), int(dest[l])
                dur = int(empty[l])
                node_bal[(u, t)] = node_bal.get((u, t), 0) - 1
                node_bal[(v, t + dur)] = node_bal.get((v, t + dur), 0) + 1
                e_ticks += dur
                total_dh += dh_cost * dur

        assert out_O == 1, f"Bus {k} out_O={out_O}"
        assert in_D == 1, f"Bus {k} in_D={in_D}"
        assert np.array_equal(start_d, end_d), f"Bus {k} depot mismatch {start_d} vs {end_d}"
        for nd, bal in node_bal.items():
            assert bal == 0, f"Bus {k} flow imbalance at {nd}: {bal}"
        e_used = int(service_rate[k]) * s_ticks_dwell + int(empty_rate[k]) * e_ticks
        assert e_used <= int(battery[k]), f"Bus {k} battery exceeded: {e_used} > {battery[k]}"
        if is_active:
            total_act += int(activation[k])

    for l in range(L):
        tmax = H - int(trip[l]) - dwell
        mg = int(min_gap[l])
        Mg = int(max_gap[l])
        for t in range(tmax - mg + 2):
            cnt = int(service_counts[l, t : t + mg].sum())
            assert cnt <= 1, f"Line {l} min_gap violated at t={t}: cnt={cnt}"
        for t in range(tmax - Mg + 2):
            cnt = int(service_counts[l, t : t + Mg].sum())
            assert cnt >= 1, f"Line {l} max_gap violated at t={t}: cnt={cnt}"

    profit = total_rev - total_dh - total_act
    return profit, total_rev, total_dh, total_act


def solve_stage1_timetable(
    S,
    H,
    K,
    D,
    L,
    dwell,
    dh_cost,
    origin,
    dest,
    trip,
    empty,
    min_gap,
    max_gap,
    revenue,
    approach,
    service_rate,
    empty_rate,
    battery,
    activation,
    ratio_eff=None,
    time_limit=35.0,
    mip_rel_gap=0.0003,
):
    """Solve energy-bounded 1-commodity aggregated flow MIP to get a near-optimal timetable Y."""
    cap_s = battery / service_rate
    if ratio_eff is None:
        ratio_eff = float(np.median(empty_rate / service_rate))

    idx = 0
    p_idx = np.arange(idx, idx + D * S).reshape(D, S)
    idx += D * S
    q_idx = np.arange(idx, idx + D * S).reshape(D, S)
    idx += D * S
    w_idx = np.arange(idx, idx + S * H).reshape(S, H)
    idx += S * H

    y_list, y_map = [], {}
    z_list = []
    for t in range(H):
        for l in range(L):
            if t + int(trip[l]) + dwell <= H:
                y_map[(l, t)] = idx
                y_list.append((l, t, idx))
                idx += 1
            if t + int(empty[l]) <= H:
                z_list.append((l, t, idx))
                idx += 1
    b_idx = np.arange(idx, idx + K)
    idx += K
    n_vars = idx

    c = np.zeros(n_vars, dtype=np.float64)
    for dd in range(D):
        for s in range(S):
            c[p_idx[dd, s]] = dh_cost * approach[dd, s]
            c[q_idx[dd, s]] = dh_cost * approach[dd, s]
    for l, t, vid in y_list:
        c[vid] = -revenue[l]
    for l, t, vid in z_list:
        c[vid] = dh_cost * empty[l]
    for k in range(K):
        c[b_idx[k]] = activation[k]

    rows, cols, vals, lb, ub = [], [], [], [], []
    r = 0
    node_out = [[[] for _ in range(H + 1)] for _ in range(S)]
    node_in = [[[] for _ in range(H + 1)] for _ in range(S)]
    for dd in range(D):
        for s in range(S):
            node_in[s][0].append(int(p_idx[dd, s]))
            node_out[s][H].append(int(q_idx[dd, s]))
    for s in range(S):
        for t in range(H):
            vid = int(w_idx[s, t])
            node_out[s][t].append(vid)
            node_in[s][t + 1].append(vid)
    for l, t, vid in y_list:
        node_out[int(origin[l])][t].append(vid)
        node_in[int(dest[l])][t + int(trip[l]) + dwell].append(vid)
    for l, t, vid in z_list:
        node_out[int(origin[l])][t].append(vid)
        node_in[int(dest[l])][t + int(empty[l])].append(vid)

    for s in range(S):
        for t in range(H + 1):
            for vid in node_out[s][t]:
                rows.append(r)
                cols.append(vid)
                vals.append(1.0)
            for vid in node_in[s][t]:
                rows.append(r)
                cols.append(vid)
                vals.append(-1.0)
            lb.append(0.0)
            ub.append(0.0)
            r += 1

    for dd in range(D):
        for s in range(S):
            rows.append(r)
            cols.append(int(p_idx[dd, s]))
            vals.append(1.0)
            rows.append(r)
            cols.append(int(q_idx[dd, s]))
            vals.append(-1.0)
        lb.append(0.0)
        ub.append(0.0)
        r += 1

    for dd in range(D):
        for s in range(S):
            rows.append(r)
            cols.append(int(p_idx[dd, s]))
            vals.append(1.0)
    for k in range(K):
        rows.append(r)
        cols.append(int(b_idx[k]))
        vals.append(-1.0)
    lb.append(0.0)
    ub.append(0.0)
    r += 1

    for l, t, vid in y_list:
        rows.append(r)
        cols.append(vid)
        vals.append(float(trip[l] + dwell))
    for l, t, vid in z_list:
        rows.append(r)
        cols.append(vid)
        vals.append(float(ratio_eff * empty[l]))
    for dd in range(D):
        for s in range(S):
            rows.append(r)
            cols.append(int(p_idx[dd, s]))
            vals.append(float(ratio_eff * approach[dd, s]))
            rows.append(r)
            cols.append(int(q_idx[dd, s]))
            vals.append(float(ratio_eff * approach[dd, s]))
    for k in range(K):
        rows.append(r)
        cols.append(int(b_idx[k]))
        vals.append(-float(cap_s[k]))
    lb.append(-np.inf)
    ub.append(0.0)
    r += 1

    for l in range(L):
        tmax = H - int(trip[l]) - dwell
        mg, Mg = int(min_gap[l]), int(max_gap[l])
        for t in range(tmax - mg + 2):
            for tau in range(t, t + mg):
                rows.append(r)
                cols.append(y_map[(l, tau)])
                vals.append(1.0)
            lb.append(-np.inf)
            ub.append(1.0)
            r += 1
        for t in range(tmax - Mg + 2):
            for tau in range(t, t + Mg):
                rows.append(r)
                cols.append(y_map[(l, tau)])
                vals.append(1.0)
            lb.append(1.0)
            ub.append(np.inf)
            r += 1

    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, n_vars))
    v_lb = np.zeros(n_vars)
    v_ub = np.full(n_vars, np.inf)
    for _, _, vid in y_list:
        v_ub[vid] = 1.0
    for k in range(K):
        v_ub[b_idx[k]] = 1.0
    integ = np.zeros(n_vars, dtype=int)
    for _, _, vid in y_list:
        integ[vid] = 1

    res = milp(
        c=c,
        constraints=LinearConstraint(A, lb, ub),
        bounds=Bounds(v_lb, v_ub),
        integrality=integ,
        options={"time_limit": float(time_limit), "mip_rel_gap": float(mip_rel_gap)},
    )
    trips = []
    if res.x is not None:
        for l, t, vid in y_list:
            if res.x[vid] > 0.5:
                trips.append(
                    (
                        t,
                        t + int(trip[l]) + dwell,
                        int(origin[l]),
                        int(dest[l]),
                        int(l),
                        int(trip[l]) + dwell,
                        int(revenue[l]),
                    )
                )
    else:
        for l in range(L):
            tmax = H - int(trip[l]) - dwell
            t = 0
            while t <= tmax:
                trips.append(
                    (
                        t,
                        t + int(trip[l]) + dwell,
                        int(origin[l]),
                        int(dest[l]),
                        int(l),
                        int(trip[l]) + dwell,
                        int(revenue[l]),
                    )
                )
                t += int(min_gap[l])
    trips.sort()
    return trips, (-res.fun if res.x is not None else 0.0)


def solve_mcf_chains(
    trips,
    S,
    H,
    D,
    L,
    dh_cost,
    origin,
    dest,
    empty,
    approach,
    target_N=None,
    jitter=0.0,
):
    """Exact integer Min-Cost Flow on fixed trips Y to produce low-deadhead chains."""
    z_list = []
    for t in range(H):
        for l in range(L):
            if t + int(empty[l]) <= H:
                z_list.append((l, t))

    fp_idx = np.arange(0, D * S).reshape(D, S)
    fq_idx = np.arange(D * S, 2 * D * S).reshape(D, S)
    fw_idx = np.arange(2 * D * S, 2 * D * S + S * H).reshape(S, H)
    fz_off = 2 * D * S + S * H
    n_vars = fz_off + len(z_list)

    fc = np.zeros(n_vars, dtype=np.float64)
    for dd in range(D):
        for s in range(S):
            fc[fp_idx[dd, s]] = dh_cost * approach[dd, s]
            fc[fq_idx[dd, s]] = dh_cost * approach[dd, s]
    for zi, (l, t) in enumerate(z_list):
        fc[fz_off + zi] = dh_cost * empty[l]
    if jitter > 0.0:
        fc += np.random.uniform(0.0, jitter, size=n_vars)

    net_y = np.zeros((S, H + 1), dtype=np.int64)
    for t_st, t_en, u, v, l, st, rev in trips:
        net_y[u, t_st] -= 1
        net_y[v, t_en] += 1

    frows, fcols, fvals, flb, fub = [], [], [], [], []
    fr = 0
    f_out = [[[] for _ in range(H + 1)] for _ in range(S)]
    f_in = [[[] for _ in range(H + 1)] for _ in range(S)]
    for dd in range(D):
        for s in range(S):
            f_in[s][0].append(int(fp_idx[dd, s]))
            f_out[s][H].append(int(fq_idx[dd, s]))
    for s in range(S):
        for t in range(H):
            vid = int(fw_idx[s, t])
            f_out[s][t].append(vid)
            f_in[s][t + 1].append(vid)
    for zi, (l, t) in enumerate(z_list):
        f_out[int(origin[l])][t].append(fz_off + zi)
        f_in[int(dest[l])][t + int(empty[l])].append(fz_off + zi)

    for s in range(S):
        for t in range(H + 1):
            for vid in f_out[s][t]:
                frows.append(fr)
                fcols.append(vid)
                fvals.append(1.0)
            for vid in f_in[s][t]:
                frows.append(fr)
                cols_v = vid
                fcols.append(cols_v)
                fvals.append(-1.0)
            flb.append(float(net_y[s, t]))
            fub.append(float(net_y[s, t]))
            fr += 1

    if target_N is not None:
        for dd in range(D):
            for s in range(S):
                frows.append(fr)
                fcols.append(int(fp_idx[dd, s]))
                fvals.append(1.0)
        flb.append(float(target_N))
        fub.append(float(target_N))
        fr += 1

    fA = sp.csc_matrix((fvals, (frows, fcols)), shape=(fr, n_vars))
    fres = milp(
        c=fc,
        constraints=LinearConstraint(fA, flb, fub),
        bounds=Bounds(np.zeros(n_vars), np.full(n_vars, np.inf)),
        integrality=np.zeros(n_vars, dtype=int),
    )
    if fres.x is None:
        return None
    fx = np.round(fres.x).astype(int)

    # Energy-balanced + depot-aware chronological decomposition
    active = [[[] for _ in range(H + 1)] for _ in range(S)]
    for dd in range(D):
        for s in range(S):
            cnt = int(fx[fp_idx[dd, s]])
            for _ in range(cnt):
                active[s][0].append((0.0, dd, []))

    out_srv = [[[] for _ in range(H + 1)] for _ in range(S)]
    for tr in trips:
        out_srv[tr[2]][tr[0]].append(tr)

    out_emp = [[[] for _ in range(H + 1)] for _ in range(S)]
    for zi, (l, t) in enumerate(z_list):
        cnt = int(fx[fz_off + zi])
        if cnt > 0:
            out_emp[int(origin[l])][t].extend([(int(dest[l]), t + int(empty[l]), int(empty[l]))] * cnt)

    for t in range(H):
        late_weight = 0.0 if t < H * 0.65 else 2.5 * (t - H * 0.65) / (H * 0.35)
        for s in range(S):
            chains_here = active[s][t]
            if not chains_here:
                continue
            # Sort by accumulated energy ascending (and late in horizon prefer chains far from their depot to move)
            chains_here.sort(key=lambda x: x[0] - late_weight * float(approach[x[1], s]))
            idx_c = 0
            for tr in out_srv[s][t]:
                acc_E, dd, ch = chains_here[idx_c]
                idx_c += 1
                ch.append(tr)
                active[tr[3]][tr[1]].append((acc_E + tr[5], dd, ch))
            for nxt_s, nxt_t, dur_e in out_emp[s][t]:
                acc_E, dd, ch = chains_here[idx_c]
                idx_c += 1
                active[nxt_s][nxt_t].append((acc_E + 0.8 * dur_e, dd, ch))
            while idx_c < len(chains_here):
                acc_E, dd, ch = chains_here[idx_c]
                idx_c += 1
                active[s][t + 1].append((acc_E, dd, ch))

    raw_chains = []
    for s in range(S):
        for acc_E, dd, ch in active[s][H]:
            if ch:
                raw_chains.append(ch)
    return raw_chains


def main():
    t_global = time.time()
    instance_path = sys.argv[1]
    output_path = sys.argv[2]

    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "300"))
    # Reserve ample time for export & verification; cap around 240s to preserve shared clock
    budget = max(45.0, min(float(seconds_left) - 40.0, 240.0))

    random.seed(42)
    np.random.seed(42)

    with open(instance_path, "r") as f:
        inst = json.load(f)
    data_path = inst["data_file"]
    if not os.path.isabs(data_path):
        data_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)), data_path)
    d = np.load(data_path, allow_pickle=False)

    S = int(inst["stops"])
    H = int(inst["horizon"])
    K = int(inst["buses"])
    dwell = int(inst["dwell_ticks"])
    dh_cost = int(inst["deadhead_cost"])

    origin = d["origin"].astype(np.int64)
    dest = d["destination"].astype(np.int64)
    trip = d["trip"].astype(np.int64)
    empty = d["empty"].astype(np.int64)
    min_gap = d["min_gap"].astype(np.int64)
    max_gap = d["max_gap"].astype(np.int64)
    revenue = d["revenue"].astype(np.int64)
    approach = d["approach"].astype(np.int64)
    service_rate = d["service_rate"].astype(np.int64)
    empty_rate = d["empty_rate"].astype(np.int64)
    battery = d["battery"].astype(np.int64)
    activation = d["activation"].astype(np.int64)
    D = int(approach.shape[0])
    L = int(len(origin))

    # Precompute shortest empty paths on stop graph
    dist_empty = np.full((S, S), 10**9, dtype=np.int64)
    next_line_empty = np.full((S, S), -1, dtype=np.int64)
    for s in range(S):
        dist_empty[s, s] = 0
    for l in range(L):
        u, v = int(origin[l]), int(dest[l])
        if int(empty[l]) < dist_empty[u, v]:
            dist_empty[u, v] = int(empty[l])
            next_line_empty[u, v] = l
    for m in range(S):
        for i in range(S):
            for j in range(S):
                if dist_empty[i, m] + dist_empty[m, j] < dist_empty[i, j]:
                    dist_empty[i, j] = dist_empty[i, m] + dist_empty[m, j]
                    next_line_empty[i, j] = next_line_empty[i, m]

    best_depot_mat = np.zeros((S, S), dtype=np.int64)
    best_app_mat = np.zeros((S, S), dtype=np.int64)
    for s1 in range(S):
        for s2 in range(S):
            apps = [int(approach[dd, s1] + approach[dd, s2]) for dd in range(D)]
            bd = int(np.argmin(apps))
            best_depot_mat[s1, s2] = bd
            best_app_mat[s1, s2] = apps[bd]

    cap_s_arr = battery / service_rate
    max_cap_s = int((battery // service_rate).max())

    def calc_route(rt):
        st = 0
        dh_int = 0
        rev = 0
        for i, tr in enumerate(rt):
            st += tr[5]
            rev += tr[6]
            if i > 0:
                dh_int += int(dist_empty[rt[i - 1][3], tr[2]])
        s1, s2 = rt[0][2], rt[-1][3]
        bd = int(best_depot_mat[s1, s2])
        app = int(best_app_mat[s1, s2])
        return st, dh_int + app, dh_int, app, bd, rev

    def bus_feas(k, st, et):
        return int(service_rate[k]) * st + int(empty_rate[k]) * et <= int(battery[k])

    def bus_excess(k, st, et):
        e = int(service_rate[k]) * st + int(empty_rate[k]) * et - int(battery[k])
        return 0.0 if e <= 0 else e / float(service_rate[k])

    def assign_buses(routes):
        N = len(routes)
        if N > K:
            return None, -1e18, N - K
        stats = [calc_route(rt) for rt in routes]
        BIG = 10**9
        cost_mat = np.full((N, K), BIG, dtype=np.float64)
        for i, (st, et, _, _, _, _) in enumerate(stats):
            e_used = service_rate * st + empty_rate * et
            feas = e_used <= battery
            cost_mat[i, feas] = activation[feas]
        row_ind, col_ind = linear_sum_assignment(cost_mat)
        total_act = 0.0
        infeas = 0
        for r_i, c_i in zip(row_ind, col_ind):
            if cost_mat[r_i, c_i] >= BIG:
                infeas += 1
            else:
                total_act += cost_mat[r_i, c_i]
        total_rev = sum(x[5] for x in stats)
        total_dh = sum(dh_cost * x[1] for x in stats)
        profit = total_rev - total_dh - total_act
        return (list(col_ind), stats), (profit if infeas == 0 else -1e18), infeas

    def soft_assign_buses(routes, pen=60.0):
        N = len(routes)
        stats = [calc_route(rt) for rt in routes]
        cost_mat = np.empty((N, K), dtype=np.float64)
        for i, (st, et, _, _, _, _) in enumerate(stats):
            exc = np.maximum(0.0, (service_rate * st + empty_rate * et - battery) / service_rate)
            cost_mat[i, :] = activation + pen * exc
        row_ind, col_ind = linear_sum_assignment(cost_mat)
        tot_exc = 0.0
        infeas = 0
        total_act = 0.0
        for r_i, c_i in zip(row_ind, col_ind):
            st, et = stats[r_i][0], stats[r_i][1]
            e = int(service_rate[c_i]) * st + int(empty_rate[c_i]) * et - int(battery[c_i])
            if e > 0:
                infeas += 1
                tot_exc += e / float(service_rate[c_i])
            total_act += float(activation[c_i])
        total_rev = sum(x[5] for x in stats)
        total_dh = sum(dh_cost * x[1] for x in stats)
        profit = total_rev - total_dh - total_act
        return list(col_ind), stats, profit, infeas, tot_exc

    def split_chain_dp(chain, max_S=80):
        m = len(chain)
        pref_S = [0] * (m + 1)
        for i in range(m):
            pref_S[i + 1] = pref_S[i] + chain[i][5]
        INF = 10**9
        dp = [INF] * (m + 1)
        prev = [-1] * (m + 1)
        dp[0] = 0
        for i in range(1, m + 1):
            for j in range(i - 1, -1, -1):
                st = pref_S[i] - pref_S[j]
                if st > max_S:
                    break
                s1, s2 = chain[j][2], chain[i - 1][3]
                piece_cost = 22 + dh_cost * int(best_app_mat[s1, s2])
                if j > 0:
                    piece_cost -= dh_cost * int(dist_empty[chain[j - 1][3], chain[j][2]])
                if dp[j] + piece_cost < dp[i]:
                    dp[i] = dp[j] + piece_cost
                    prev[i] = j
        pieces = []
        cur = m
        while cur > 0:
            j = prev[cur]
            pieces.append(chain[j:cur])
            cur = j
        pieces.reverse()
        return pieces

    def can_insert_trip(rb, tr):
        pos = 0
        n = len(rb)
        while pos < n and rb[pos][0] < tr[0]:
            pos += 1
        if pos > 0 and rb[pos - 1][1] + int(dist_empty[rb[pos - 1][3], tr[2]]) > tr[0]:
            return -1
        if pos < n and tr[1] + int(dist_empty[tr[3], rb[pos][2]]) > rb[pos][0]:
            return -1
        return pos

    def can_insert_chain(rb, sub):
        t0_s, t1_s = sub[0][0], sub[-1][1]
        u_s, v_s = sub[0][2], sub[-1][3]
        pos = 0
        n = len(rb)
        while pos < n and rb[pos][0] < t0_s:
            pos += 1
        if pos > 0 and rb[pos - 1][1] + int(dist_empty[rb[pos - 1][3], u_s]) > t0_s:
            return -1
        if pos < n and t1_s + int(dist_empty[v_s, rb[pos][2]]) > rb[pos][0]:
            return -1
        return pos

    def penalty_repair_routes(raw_routes, max_iters=20, repair_deadline=None):
        """Penalty-guided 2-opt + 1-trip relocate to drive excess battery to 0 without splitting!"""
        routes = [list(rt) for rt in raw_routes]
        pen = 45.0
        bus_of, stats, prof, infeas, tot_exc = soft_assign_buses(routes, pen=pen)
        for it in range(max_iters):
            if infeas == 0:
                break
            if repair_deadline is not None and time.time() >= repair_deadline:
                break
            if it == 8:
                pen = 120.0
            elif it == 14:
                pen = 300.0
            changed = False
            N = len(routes)
            excs = [bus_excess(bus_of[i], stats[i][0], stats[i][1]) for i in range(N)]
            order = sorted(range(N), key=lambda i: -excs[i])

            # Pass 1: 2-opt tail swaps involving infeasible routes
            for a in order:
                if excs[a] <= 1e-9:
                    continue
                ra, sta, ba = routes[a], stats[a], bus_of[a]
                la = len(ra)
                ea = excs[a]
                best_gain = 0.0
                best_mv = None
                for b in range(N):
                    if b == a:
                        continue
                    rb, stb, bb = routes[b], stats[b], bus_of[b]
                    eb = excs[b]
                    old_sc = dh_cost * (sta[1] + stb[1]) + pen * (ea + eb)
                    lb = len(rb)
                    for i in range(la - 1):
                        t_ae, u_a, t_an, v_an = ra[i][1], ra[i][3], ra[i + 1][0], ra[i + 1][2]
                        for j in range(lb - 1):
                            if t_ae + int(dist_empty[u_a, rb[j + 1][2]]) > rb[j + 1][0]:
                                continue
                            if rb[j][1] + int(dist_empty[rb[j][3], v_an]) > t_an:
                                continue
                            na = ra[: i + 1] + rb[j + 1 :]
                            nb = rb[: j + 1] + ra[i + 1 :]
                            sna, snb = calc_route(na), calc_route(nb)
                            e1 = bus_excess(ba, sna[0], sna[1]) + bus_excess(bb, snb[0], snb[1])
                            e2 = bus_excess(bb, sna[0], sna[1]) + bus_excess(ba, snb[0], snb[1])
                            if e1 <= e2:
                                sc = dh_cost * (sna[1] + snb[1]) + pen * e1
                                nba, nbb = ba, bb
                            else:
                                sc = dh_cost * (sna[1] + snb[1]) + pen * e2
                                nba, nbb = bb, ba
                            if old_sc - sc > best_gain + 1e-6:
                                best_gain = old_sc - sc
                                best_mv = (b, na, nb, sna, snb, nba, nbb)
                if best_mv is not None:
                    b, na, nb, sna, snb, nba, nbb = best_mv
                    routes[a], routes[b] = na, nb
                    stats[a], stats[b] = sna, snb
                    bus_of[a], bus_of[b] = nba, nbb
                    excs[a] = bus_excess(nba, sna[0], sna[1])
                    excs[b] = bus_excess(nbb, snb[0], snb[1])
                    changed = True

            # Pass 2: single-trip relocate out of infeasible routes
            for a in order:
                if excs[a] <= 1e-9 or len(routes[a]) <= 1:
                    continue
                ra, sta, ba = routes[a], stats[a], bus_of[a]
                ea = excs[a]
                moved_a = False
                for i in range(len(ra)):
                    tr = ra[i]
                    na = ra[:i] + ra[i + 1 :]
                    sna = calc_route(na)
                    ena = bus_excess(ba, sna[0], sna[1])
                    gain_a = (dh_cost * sta[1] + pen * ea) - (dh_cost * sna[1] + pen * ena)
                    best_gain = 0.0
                    best_mv = None
                    for b in range(N):
                        if b == a:
                            continue
                        rb, stb, bb = routes[b], stats[b], bus_of[b]
                        pos = can_insert_trip(rb, tr)
                        if pos == -1:
                            continue
                        nb = rb[:pos] + [tr] + rb[pos:]
                        snb = calc_route(nb)
                        enb = bus_excess(bb, snb[0], snb[1])
                        gain = gain_a + (dh_cost * stb[1] + pen * excs[b]) - (dh_cost * snb[1] + pen * enb)
                        if gain > best_gain + 1e-6:
                            best_gain = gain
                            best_mv = (b, nb, snb, enb)
                    if best_mv is not None:
                        b, nb, snb, enb = best_mv
                        routes[a], stats[a], excs[a] = na, sna, ena
                        routes[b], stats[b], excs[b] = nb, snb, enb
                        changed = True
                        moved_a = True
                        break
                if moved_a:
                    continue

            bus_of, stats, prof, infeas, tot_exc = soft_assign_buses(routes, pen=pen)
            if not changed and it >= 14:
                break

        # If any routes still exceed their assigned bus, split ONLY ONE worst route at a time and re-repair!
        split_rounds = 0
        while infeas > 0 and len(routes) < K and split_rounds < 15:
            split_rounds += 1
            worst_i = max(
                range(len(routes)),
                key=lambda i: (bus_excess(bus_of[i], stats[i][0], stats[i][1]), stats[i][0]),
            )
            rt_w = routes[worst_i]
            if len(rt_w) <= 1:
                break
            mid_cap = max(35, int(stats[worst_i][0] * 0.58))
            pieces = split_chain_dp(rt_w, max_S=mid_cap)
            if len(pieces) <= 1:
                mid = len(rt_w) // 2
                pieces = [rt_w[:mid], rt_w[mid:]]
            routes.pop(worst_i)
            routes.extend(pieces)
            bus_of, stats, prof, infeas, tot_exc = soft_assign_buses(routes, pen=250.0)
            if infeas == 0:
                break
            # Quick 2-pass 2-opt repair on remaining infeasible routes
            for _ in range(2):
                N_r = len(routes)
                excs_r = [bus_excess(bus_of[i], stats[i][0], stats[i][1]) for i in range(N_r)]
                any_c = False
                for a in sorted(range(N_r), key=lambda i: -excs_r[i]):
                    if excs_r[a] <= 1e-9:
                        continue
                    ra, sta, ba = routes[a], stats[a], bus_of[a]
                    la = len(ra)
                    best_g, best_mv = 0.0, None
                    for b in range(N_r):
                        if b == a:
                            continue
                        rb, stb, bb = routes[b], stats[b], bus_of[b]
                        old_sc = dh_cost * (sta[1] + stb[1]) + 250.0 * (excs_r[a] + excs_r[b])
                        for i in range(la - 1):
                            t_ae, u_a, t_an, v_an = ra[i][1], ra[i][3], ra[i + 1][0], ra[i + 1][2]
                            for j in range(len(rb) - 1):
                                if t_ae + int(dist_empty[u_a, rb[j + 1][2]]) > rb[j + 1][0]:
                                    continue
                                if rb[j][1] + int(dist_empty[rb[j][3], v_an]) > t_an:
                                    continue
                                na = ra[: i + 1] + rb[j + 1 :]
                                nb = rb[: j + 1] + ra[i + 1 :]
                                sna, snb = calc_route(na), calc_route(nb)
                                e1 = bus_excess(ba, sna[0], sna[1]) + bus_excess(bb, snb[0], snb[1])
                                e2 = bus_excess(bb, sna[0], sna[1]) + bus_excess(ba, snb[0], snb[1])
                                if e1 <= e2:
                                    sc, nba, nbb = dh_cost * (sna[1] + snb[1]) + 250.0 * e1, ba, bb
                                else:
                                    sc, nba, nbb = dh_cost * (sna[1] + snb[1]) + 250.0 * e2, bb, ba
                                if old_sc - sc > best_g + 1e-6:
                                    best_g = old_sc - sc
                                    best_mv = (b, na, nb, sna, snb, nba, nbb)
                    if best_mv is not None:
                        b, na, nb, sna, snb, nba, nbb = best_mv
                        routes[a], routes[b] = na, nb
                        stats[a], stats[b] = sna, snb
                        bus_of[a], bus_of[b] = nba, nbb
                        excs_r[a] = bus_excess(nba, sna[0], sna[1])
                        excs_r[b] = bus_excess(nbb, snb[0], snb[1])
                        any_c = True
                bus_of, stats, prof, infeas, tot_exc = soft_assign_buses(routes, pen=250.0)
                if infeas == 0 or not any_c:
                    break

        info, prof_f, infeas_f = assign_buses(routes)
        if infeas_f == 0:
            return routes, info, prof_f
        return None, None, -1e18

    # =========================================================================
    # STAGE 1: Aggregated Flow MIP for Timetable Y
    # =========================================================================
    stage1_limit = min(45.0, budget * 0.25)
    ratio_min = float((empty_rate / service_rate).min())
    trips, ub_est = solve_stage1_timetable(
        S,
        H,
        K,
        D,
        L,
        dwell,
        dh_cost,
        origin,
        dest,
        trip,
        empty,
        min_gap,
        max_gap,
        revenue,
        approach,
        service_rate,
        empty_rate,
        battery,
        activation,
        ratio_eff=ratio_min,
        time_limit=stage1_limit,
        mip_rel_gap=0.001,
    )
    print(f"[Stage 1] {time.time()-t_global:.1f}s: {len(trips)} trips, UB_est={ub_est:.1f}", flush=True)

    # =========================================================================
    # STAGE 2: Multi-target Exact MCF + Penalty-Guided Feasibility Repair
    # =========================================================================
    total_st = sum(tr[5] for tr in trips)
    base_N = int(np.ceil(total_st / 73.5))
    cand_Ns = sorted(set([max(1, min(K, base_N + delta)) for delta in [-2, 0, 2, 4, 6]]))
    best_routes = None
    best_prof = -1e18
    stage2_deadline = t_global + min(budget * 0.35, 70.0)

    for target_N in cand_Ns:
        if time.time() >= stage2_deadline and best_routes is not None:
            break
        raw_chains = solve_mcf_chains(
            trips, S, H, D, L, dh_cost, origin, dest, empty, approach, target_N=target_N
        )
        if not raw_chains:
            continue
        cand_routes, info_c, prof_c = penalty_repair_routes(
            raw_chains, max_iters=22, repair_deadline=stage2_deadline
        )
        if cand_routes is not None and prof_c > best_prof:
            best_prof = prof_c
            best_routes = cand_routes
            print(
                f"[Stage 2] {time.time()-t_global:.1f}s: target_N={target_N} -> N={len(cand_routes)}, "
                f"profit={prof_c:.1f}, dh_int={sum(x[2] for x in info_c[1])}, app={sum(x[3] for x in info_c[1])}",
                flush=True,
            )

    # Fallback if Stage 2 didn't produce a feasible solution
    if best_routes is None:
        raw_chains = solve_mcf_chains(trips, S, H, D, L, dh_cost, origin, dest, empty, approach, target_N=None)
        if raw_chains:
            for max_S in [76, 80, 84]:
                cand_routes = []
                for ch in raw_chains:
                    cand_routes.extend(split_chain_dp(ch, max_S=max_S))
                info_c, prof_c, infeas_c = assign_buses(cand_routes)
                if infeas_c == 0 and prof_c > best_prof:
                    best_prof = prof_c
                    best_routes = cand_routes
    if best_routes is None:
        routes_g, r_S = [], []
        for tr in trips:
            best_r, best_sc = -1, 10**9
            for ri, rt in enumerate(routes_g):
                last = rt[-1]
                de = int(dist_empty[last[3], tr[2]])
                if last[1] + de <= tr[0] and r_S[ri] + tr[5] <= 70:
                    sc = dh_cost * de + 0.05 * (tr[0] - last[1] - de)
                    if sc < best_sc:
                        best_sc = sc
                        best_r = ri
            if best_r != -1:
                routes_g[best_r].append(tr)
                r_S[best_r] += tr[5]
            else:
                routes_g.append([tr])
                r_S.append(tr[5])
        best_routes = routes_g

    # =========================================================================
    # STAGE 3: High-Powered Local Search + Timetable Shift/Add/Drop + Gurobi MIP LNS
    # =========================================================================
    routes = [list(rt) for rt in best_routes]
    (bus_of, stats), cur_prof, infeas = assign_buses(routes)
    assert infeas == 0

    def r_cost(st_t):
        return dh_cost * st_t[1]

    def get_free_buses(b_list):
        used = set(b_list)
        return [k for k in range(K) if k not in used]

    def best_bus_for(st, et, candidates):
        best_k = -1
        best_act = 10**9
        for k in candidates:
            if bus_feas(k, st, et) and int(activation[k]) < best_act:
                best_act = int(activation[k])
                best_k = k
        return best_k, best_act

    def run_merge(routes, bus_of, stats):
        changed = False
        while True:
            order = sorted(range(len(routes)), key=lambda i: stats[i][0])
            free_b = get_free_buses(bus_of)
            merged = False
            for a in order:
                ra, sta, ba = routes[a], stats[a], bus_of[a]
                best_gain = 0.0
                best_move = None
                for b in range(len(routes)):
                    if b == a:
                        continue
                    stb = stats[b]
                    if sta[0] + stb[0] > max_cap_s:
                        continue
                    rb, bb = routes[b], bus_of[b]
                    cands = []
                    if ra[-1][1] + int(dist_empty[ra[-1][3], rb[0][2]]) <= rb[0][0]:
                        cands.append(ra + rb)
                    if rb[-1][1] + int(dist_empty[rb[-1][3], ra[0][2]]) <= ra[0][0]:
                        cands.append(rb + ra)
                    if not cands:
                        comb = sorted(ra + rb, key=lambda x: x[0])
                        ok = True
                        for m in range(len(comb) - 1):
                            if comb[m][1] + int(dist_empty[comb[m][3], comb[m + 1][2]]) > comb[m + 1][0]:
                                ok = False
                                break
                        if ok:
                            cands.append(comb)
                    for cand in cands:
                        cst = calc_route(cand)
                        cand_bus, best_act = best_bus_for(cst[0], cst[1], [ba, bb] + free_b)
                        if cand_bus != -1:
                            old_c = r_cost(sta) + r_cost(stb) + int(activation[ba]) + int(activation[bb])
                            new_c = r_cost(cst) + best_act
                            gain = old_c - new_c
                            if gain > best_gain + 1e-6:
                                best_gain = gain
                                best_move = (b, cand, cst, cand_bus)
                if best_move is not None:
                    b, cand, cst, cand_bus = best_move
                    routes[a], stats[a], bus_of[a] = cand, cst, cand_bus
                    routes.pop(b)
                    stats.pop(b)
                    bus_of.pop(b)
                    merged = True
                    changed = True
                    break
            if not merged:
                break
        return changed

    def run_dissolve(routes, bus_of, stats, deadline):
        changed = False
        order = sorted(
            range(len(routes)),
            key=lambda i: (stats[i][0] - 2 * stats[i][2] - stats[i][3] - int(activation[bus_of[i]]) * 0.5),
        )
        for a in order:
            if time.time() >= deadline:
                break
            if a >= len(routes):
                continue
            ra, sta, ba = routes[a], stats[a], bus_of[a]
            temp_routes = [list(rt) for rt in routes]
            temp_stats = list(stats)
            temp_bus = list(bus_of)
            temp_routes.pop(a)
            temp_stats.pop(a)
            temp_bus.pop(a)

            all_ok = True
            delta_cost = -(r_cost(sta) + int(activation[ba]))
            for tr in ra:
                best_b, best_dc, best_nb, best_snb = -1, 10**9, None, None
                for b in range(len(temp_routes)):
                    stb = temp_stats[b]
                    if stb[0] + tr[5] > max_cap_s:
                        continue
                    pos = can_insert_trip(temp_routes[b], tr)
                    if pos == -1:
                        continue
                    nb = temp_routes[b][:pos] + [tr] + temp_routes[b][pos:]
                    snb = calc_route(nb)
                    if not bus_feas(temp_bus[b], snb[0], snb[1]):
                        continue
                    dc = r_cost(snb) - r_cost(stb)
                    if dc < best_dc:
                        best_dc, best_b, best_nb, best_snb = dc, b, nb, snb
                if best_b == -1:
                    for b in range(len(temp_routes)):
                        stb = temp_stats[b]
                        if stb[0] + tr[5] > max_cap_s - 1:
                            continue
                        pos = can_insert_trip(temp_routes[b], tr)
                        if pos == -1:
                            continue
                        nb = temp_routes[b][:pos] + [tr] + temp_routes[b][pos:]
                        snb = calc_route(nb)
                        dc = r_cost(snb) - r_cost(stb)
                        if dc < best_dc:
                            best_dc, best_b, best_nb, best_snb = dc, b, nb, snb
                if best_b == -1:
                    all_ok = False
                    break
                temp_routes[best_b] = best_nb
                temp_stats[best_b] = best_snb
                delta_cost += best_dc

            if all_ok and delta_cost < 18:
                info_new, prof_new, infeas_new = assign_buses(temp_routes)
                if infeas_new == 0:
                    _, old_prof, _ = assign_buses(routes)
                    if prof_new > old_prof + 1e-6:
                        routes[:] = temp_routes
                        bus_of[:] = info_new[0]
                        stats[:] = info_new[1]
                        changed = True
                        break
        return changed

    def run_2opt(routes, bus_of, stats, deadline, cur_prof_ref):
        changed = False
        N = len(routes)
        global_checks = [0]
        free_b = get_free_buses(bus_of)
        # Keep top 12 free buses (best activation & highest capacity) for fast checks
        top_free = sorted(free_b, key=lambda k: activation[k])[:6] + sorted(free_b, key=lambda k: -cap_s_arr[k])[:6]
        top_free = list(dict.fromkeys(top_free))

        for a in range(N):
            if time.time() >= deadline:
                break
            ra, la, ba, sta = routes[a], len(routes[a]), bus_of[a], stats[a]
            for b in range(a + 1, N):
                rb, lb, bb, stb = routes[b], len(routes[b]), bus_of[b], stats[b]
                if sta[2] == 0 and stb[2] == 0 and sta[3] <= 2 and stb[3] <= 2:
                    continue
                old_c = r_cost(sta) + r_cost(stb) + int(activation[ba]) + int(activation[bb])
                best_gain = 0.0
                best_move = None
                did_global = False
                for i in range(la - 1):
                    if did_global:
                        break
                    t_ae, u_a, t_an, v_an = ra[i][1], ra[i][3], ra[i + 1][0], ra[i + 1][2]
                    for j in range(lb - 1):
                        if t_ae + int(dist_empty[u_a, rb[j + 1][2]]) > rb[j + 1][0]:
                            continue
                        if rb[j][1] + int(dist_empty[rb[j][3], v_an]) > t_an:
                            continue
                        na = ra[: i + 1] + rb[j + 1 :]
                        nb = rb[: j + 1] + ra[i + 1 :]
                        sna, snb = calc_route(na), calc_route(nb)
                        dh_new = r_cost(sna) + r_cost(snb)
                        # Fast check on (ba, bb) or (bb, ba)
                        if bus_feas(ba, sna[0], sna[1]) and bus_feas(bb, snb[0], snb[1]):
                            gain = old_c - (dh_new + int(activation[ba]) + int(activation[bb]))
                            if gain > best_gain + 1e-6:
                                best_gain = gain
                                best_move = (na, nb, sna, snb, ba, bb)
                        elif bus_feas(bb, sna[0], sna[1]) and bus_feas(ba, snb[0], snb[1]):
                            gain = old_c - (dh_new + int(activation[ba]) + int(activation[bb]))
                            if gain > best_gain + 1e-6:
                                best_gain = gain
                                best_move = (na, nb, sna, snb, bb, ba)
                        elif dh_new < r_cost(sta) + r_cost(stb) - 1e-6:
                            # Try replacing one/both with free buses first
                            found_free = False
                            if top_free:
                                pool = [ba, bb] + top_free
                                for k1 in pool:
                                    if not bus_feas(k1, sna[0], sna[1]):
                                        continue
                                    for k2 in pool:
                                        if k2 == k1 or not bus_feas(k2, snb[0], snb[1]):
                                            continue
                                        gain = old_c - (dh_new + int(activation[k1]) + int(activation[k2]))
                                        if gain > best_gain + 1e-6:
                                            best_gain = gain
                                            best_move = (na, nb, sna, snb, k1, k2)
                                            found_free = True
                            # If no free bus fit, record as global-reassign candidate if big dh saving
                            if (
                                not found_free
                                and best_move is None
                                and (r_cost(sta) + r_cost(stb) - dh_new) >= 3
                                and sna[0] <= max_cap_s - 2
                                and snb[0] <= max_cap_s - 2
                                and global_checks[0] < 60
                            ):
                                global_checks[0] += 1
                                old_ra, old_rb = routes[a], routes[b]
                                routes[a], routes[b] = na, nb
                                info_g, prof_g, inf_g = assign_buses(routes)
                                routes[a], routes[b] = old_ra, old_rb
                                if inf_g == 0 and prof_g > cur_prof_ref[0] + 1e-6:
                                    routes[a], routes[b] = na, nb
                                    bus_of[:] = info_g[0]
                                    stats[:] = info_g[1]
                                    cur_prof_ref[0] = prof_g
                                    ra, la, ba, sta = routes[a], len(routes[a]), bus_of[a], stats[a]
                                    changed = True
                                    best_move = None
                                    did_global = True
                                    break
                if best_move is not None:
                    na, nb, sna, snb, nba, nbb = best_move
                    routes[a], routes[b] = na, nb
                    stats[a], stats[b] = sna, snb
                    bus_of[a], bus_of[b] = nba, nbb
                    ra, la, ba, sta = na, len(na), nba, sna
                    changed = True
                    # Refresh top_free if a free bus was used
                    if nba in top_free or nbb in top_free:
                        free_b = get_free_buses(bus_of)
                        top_free = list(dict.fromkeys(
                            sorted(free_b, key=lambda k: activation[k])[:6]
                            + sorted(free_b, key=lambda k: -cap_s_arr[k])[:4]
                        ))
        return changed

    def run_subchain_relocate(routes, bus_of, stats, deadline, max_k=3):
        changed = False
        N = len(routes)
        free_b = get_free_buses(bus_of)
        top_free = list(dict.fromkeys(
            sorted(free_b, key=lambda k: activation[k])[:4] + sorted(free_b, key=lambda k: -cap_s_arr[k])[:4]
        ))
        for a in range(N):
            if time.time() >= deadline:
                break
            ra, la, ba, sta = routes[a], len(routes[a]), bus_of[a], stats[a]
            if la <= 1:
                continue
            moved = False
            for seg_len in range(1, min(max_k, la - 1) + 1):
                if moved:
                    break
                for i in range(la - seg_len + 1):
                    sub = ra[i : i + seg_len]
                    sub_S = sum(tr[5] for tr in sub)
                    na = ra[:i] + ra[i + seg_len :]
                    sna = calc_route(na)
                    if not bus_feas(ba, sna[0], sna[1]):
                        continue
                    gain_a = r_cost(sta) - r_cost(sna)
                    best_gain = 0.0
                    best_move = None
                    for b in range(N):
                        if b == a:
                            continue
                        stb = stats[b]
                        if stb[0] + sub_S > max_cap_s:
                            continue
                        rb, bb = routes[b], bus_of[b]
                        pos = can_insert_chain(rb, sub)
                        if pos == -1:
                            continue
                        nb = rb[:pos] + sub + rb[pos:]
                        snb = calc_route(nb)
                        if bus_feas(bb, snb[0], snb[1]):
                            gain = gain_a + (r_cost(stb) - r_cost(snb))
                            if gain > best_gain + 1e-6:
                                best_gain = gain
                                best_move = (b, nb, snb, bb)
                        elif gain_a + (r_cost(stb) - r_cost(snb)) > best_gain + 1e-6 and top_free:
                            kb, act_kb = best_bus_for(snb[0], snb[1], top_free)
                            if kb != -1:
                                gain = gain_a + (r_cost(stb) - r_cost(snb)) + int(activation[bb]) - act_kb
                                if gain > best_gain + 1e-6:
                                    best_gain = gain
                                    best_move = (b, nb, snb, kb)
                    if best_move is not None:
                        b, nb, snb, nbb = best_move
                        routes[a], stats[a] = na, sna
                        routes[b], stats[b], bus_of[b] = nb, snb, nbb
                        changed = True
                        moved = True
                        if nbb in top_free:
                            free_b = get_free_buses(bus_of)
                            top_free = list(dict.fromkeys(
                                sorted(free_b, key=lambda k: activation[k])[:4]
                                + sorted(free_b, key=lambda k: -cap_s_arr[k])[:4]
                            ))
                        break
        return changed

    def run_trip_swap(routes, bus_of, stats, deadline):
        """1-for-1 trip swap between two routes (focuses on routes with dh_int>0 or app>=4)."""
        changed = False
        N = len(routes)
        for a in range(N):
            if time.time() >= deadline:
                break
            sta = stats[a]
            if sta[2] == 0 and sta[3] <= 3:
                continue
            ra, ba = routes[a], bus_of[a]
            for i in range(len(ra)):
                tr_a = ra[i]
                ra_wo = ra[:i] + ra[i + 1 :]
                best_gain = 0.0
                best_mv = None
                for b in range(a + 1, N):
                    rb, stb, bb = routes[b], stats[b], bus_of[b]
                    for j in range(len(rb)):
                        tr_b = rb[j]
                        if abs(tr_a[0] - tr_b[0]) > 25:
                            continue
                        rb_wo = rb[:j] + rb[j + 1 :]
                        pa = can_insert_trip(ra_wo, tr_b)
                        if pa == -1:
                            continue
                        pb = can_insert_trip(rb_wo, tr_a)
                        if pb == -1:
                            continue
                        na = ra_wo[:pa] + [tr_b] + ra_wo[pa:]
                        nb = rb_wo[:pb] + [tr_a] + rb_wo[pb:]
                        sna, snb = calc_route(na), calc_route(nb)
                        gain = (r_cost(sta) + r_cost(stb)) - (r_cost(sna) + r_cost(snb))
                        if gain > best_gain + 1e-6:
                            if bus_feas(ba, sna[0], sna[1]) and bus_feas(bb, snb[0], snb[1]):
                                best_gain = gain
                                best_mv = (b, na, nb, sna, snb, ba, bb)
                            elif bus_feas(bb, sna[0], sna[1]) and bus_feas(ba, snb[0], snb[1]):
                                best_gain = gain
                                best_mv = (b, na, nb, sna, snb, bb, ba)
                if best_mv is not None:
                    b, na, nb, sna, snb, nba, nbb = best_mv
                    routes[a], routes[b] = na, nb
                    stats[a], stats[b] = sna, snb
                    bus_of[a], bus_of[b] = nba, nbb
                    ra, sta, ba = na, sna, nba
                    changed = True
                    break
        return changed

    def run_timetable_polish(routes, bus_of, stats, deadline):
        """Full timetable polish: Shift-and-Relocate, Add, Shift-to-Add, and Drop."""
        changed = False
        line_times = [[] for _ in range(L)]
        for rt in routes:
            for tr in rt:
                line_times[tr[4]].append(tr[0])
        for l in range(L):
            line_times[l].sort()

        def valid_shift_range(l, old_t):
            tmax = H - int(trip[l]) - dwell
            mg, Mg = int(min_gap[l]), int(max_gap[l])
            ts = line_times[l]
            idx_o = ts.index(old_t)
            prev_t = ts[idx_o - 1] if idx_o > 0 else -1
            next_t = ts[idx_o + 1] if idx_o + 1 < len(ts) else -1
            lo = 0 if prev_t == -1 else prev_t + mg
            hi = tmax if next_t == -1 else next_t - mg
            if prev_t != -1:
                hi = min(hi, prev_t + Mg)
            else:
                hi = min(hi, Mg - 1)
            if next_t != -1:
                lo = max(lo, next_t - Mg)
            else:
                lo = max(lo, tmax - Mg + 1)
            return lo, hi

        def can_add_line(l, new_t):
            tmax = H - int(trip[l]) - dwell
            if new_t < 0 or new_t > tmax:
                return False
            mg = int(min_gap[l])
            for t in line_times[l]:
                if abs(t - new_t) < mg:
                    return False
            return True

        def can_drop_line(l, old_t):
            tmax = H - int(trip[l]) - dwell
            Mg = int(max_gap[l])
            ts = line_times[l]
            idx_o = ts.index(old_t)
            prev_t = ts[idx_o - 1] if idx_o > 0 else -1
            next_t = ts[idx_o + 1] if idx_o + 1 < len(ts) else -1
            if prev_t == -1 and next_t == -1:
                return False
            if prev_t == -1:
                return next_t < Mg
            if next_t == -1:
                return (tmax - prev_t) < Mg
            return (next_t - prev_t) <= Mg

        # 1) Shift-and-Relocate for trips adjacent to deadhead or route endpoints
        for a in range(len(routes)):
            if time.time() >= deadline:
                break
            ra, sta, ba = routes[a], stats[a], bus_of[a]
            if len(ra) <= 1 or (sta[2] == 0 and sta[3] <= 2):
                continue
            shifted_a = False
            for i in range(len(ra)):
                tr = ra[i]
                # Check if tr touches deadhead or endpoint
                touches_dh = (i == 0) or (i == len(ra) - 1)
                if i > 0 and dist_empty[ra[i - 1][3], tr[2]] > 0:
                    touches_dh = True
                if i + 1 < len(ra) and dist_empty[tr[3], ra[i + 1][2]] > 0:
                    touches_dh = True
                if not touches_dh:
                    continue
                l_id, old_t = tr[4], tr[0]
                lo, hi = valid_shift_range(l_id, old_t)
                if lo > hi or (lo == old_t and hi == old_t):
                    continue
                na = ra[:i] + ra[i + 1 :]
                sna = calc_route(na)
                if not bus_feas(ba, sna[0], sna[1]):
                    continue
                gain_a = r_cost(sta) - r_cost(sna)
                best_gain = 0.0
                best_mv = None
                dur = tr[5]
                for new_t in range(lo, hi + 1):
                    if new_t == old_t:
                        continue
                    tr_new = (new_t, new_t + dur, tr[2], tr[3], l_id, dur, tr[6])
                    for b in range(len(routes)):
                        if b == a:
                            continue
                        stb = stats[b]
                        if stb[0] + dur > max_cap_s:
                            continue
                        pos = can_insert_trip(routes[b], tr_new)
                        if pos == -1:
                            continue
                        nb = routes[b][:pos] + [tr_new] + routes[b][pos:]
                        snb = calc_route(nb)
                        if not bus_feas(bus_of[b], snb[0], snb[1]):
                            continue
                        gain = gain_a + (r_cost(stb) - r_cost(snb))
                        if gain > best_gain + 1e-6:
                            best_gain = gain
                            best_mv = (b, nb, snb, new_t)
                if best_mv is not None:
                    b, nb, snb, new_t = best_mv
                    routes[a], stats[a] = na, sna
                    routes[b], stats[b] = nb, snb
                    line_times[l_id].remove(old_t)
                    line_times[l_id].append(new_t)
                    line_times[l_id].sort()
                    changed = True
                    shifted_a = True
                    break
            if shifted_a:
                continue

        # 2) Add missing trips into existing routes (checking current bus AND free buses!)
        free_b = get_free_buses(bus_of)
        for l in range(L):
            if time.time() >= deadline:
                break
            tmax = H - int(trip[l]) - dwell
            dur = int(trip[l]) + dwell
            u, v, rev_l = int(origin[l]), int(dest[l]), int(revenue[l])
            for t in range(tmax + 1):
                if not can_add_line(l, t):
                    continue
                tr = (t, t + dur, u, v, l, dur, rev_l)
                best_gain = 0.0
                best_b, best_nb, best_snb, best_bk = -1, None, None, -1
                for b in range(len(routes)):
                    stb = stats[b]
                    if stb[0] + dur > max_cap_s:
                        continue
                    pos = can_insert_trip(routes[b], tr)
                    if pos == -1:
                        continue
                    nb = routes[b][:pos] + [tr] + routes[b][pos:]
                    snb = calc_route(nb)
                    bb = bus_of[b]
                    if bus_feas(bb, snb[0], snb[1]):
                        gain = rev_l - (r_cost(snb) - r_cost(stb))
                        if gain > best_gain + 1e-6:
                            best_gain, best_b, best_nb, best_snb, best_bk = gain, b, nb, snb, bb
                    elif free_b:
                        kb, act_kb = best_bus_for(snb[0], snb[1], free_b)
                        if kb != -1:
                            gain = rev_l - (r_cost(snb) - r_cost(stb)) - (act_kb - int(activation[bb]))
                            if gain > best_gain + 1e-6:
                                best_gain, best_b, best_nb, best_snb, best_bk = gain, b, nb, snb, kb
                if best_b != -1:
                    routes[best_b], stats[best_b], bus_of[best_b] = best_nb, best_snb, best_bk
                    if best_bk in free_b:
                        free_b = get_free_buses(bus_of)
                    line_times[l].append(t)
                    line_times[l].sort()
                    changed = True

        # 2b) Shift-to-Add: shift one trip by +-1..2 ticks to open a valid slot for a new trip!
        for l in range(L):
            if time.time() >= deadline:
                break
            tmax = H - int(trip[l]) - dwell
            mg = int(min_gap[l])
            max_cnt = 1 + tmax // mg
            if len(line_times[l]) >= max_cnt:
                continue
            dur = int(trip[l]) + dwell
            u, v, rev_l = int(origin[l]), int(dest[l]), int(revenue[l])
            # Map (l, t) -> (route_idx, trip_pos)
            t_loc = {}
            for ri, rt in enumerate(routes):
                for pi, tr_x in enumerate(rt):
                    if tr_x[4] == l:
                        t_loc[tr_x[0]] = (ri, pi)
            ts = list(line_times[l])
            for idx_t in range(len(ts) - 1):
                gap = ts[idx_t + 1] - ts[idx_t]
                if 2 * mg - 2 <= gap < 2 * mg:
                    # Try shifting ts[idx_t] earlier or ts[idx_t+1] later
                    t1, t2 = ts[idx_t], ts[idx_t + 1]
                    lo1, hi1 = valid_shift_range(l, t1)
                    lo2, hi2 = valid_shift_range(l, t2)
                    need = 2 * mg - gap
                    shifted = False
                    for d1 in range(0, min(need, t1 - lo1) + 1):
                        d2 = need - d1
                        if t2 + d2 > hi2:
                            continue
                        nt1, nt2 = t1 - d1, t2 + d2
                        t_new = nt1 + mg
                        # Check if routes holding t1 and t2 stay time-feasible with nt1, nt2
                        r1, p1 = t_loc[t1]
                        r2, p2 = t_loc[t2]
                        ok1 = True
                        if d1 > 0:
                            rt1 = routes[r1]
                            if p1 > 0 and rt1[p1 - 1][1] + int(dist_empty[rt1[p1 - 1][3], u]) > nt1:
                                ok1 = False
                        ok2 = True
                        if d2 > 0:
                            rt2 = routes[r2]
                            if p2 + 1 < len(rt2) and nt2 + dur + int(dist_empty[v, rt2[p2 + 1][2]]) > rt2[p2 + 1][0]:
                                ok2 = False
                        if not (ok1 and ok2):
                            continue
                        # Find best route to insert brand new trip at t_new
                        tr_new = (t_new, t_new + dur, u, v, l, dur, rev_l)
                        best_gain, best_b, best_nb, best_snb, best_bk = 0.0, -1, None, None, -1
                        for b in range(len(routes)):
                            if b == r1 or b == r2:
                                continue
                            stb = stats[b]
                            if stb[0] + dur > max_cap_s:
                                continue
                            pos = can_insert_trip(routes[b], tr_new)
                            if pos == -1:
                                continue
                            nb = routes[b][:pos] + [tr_new] + routes[b][pos:]
                            snb = calc_route(nb)
                            bb = bus_of[b]
                            if bus_feas(bb, snb[0], snb[1]):
                                gain = rev_l - (r_cost(snb) - r_cost(stb))
                                if gain > best_gain + 1e-6:
                                    best_gain, best_b, best_nb, best_snb, best_bk = gain, b, nb, snb, bb
                            elif free_b:
                                kb, act_kb = best_bus_for(snb[0], snb[1], free_b)
                                if kb != -1:
                                    gain = rev_l - (r_cost(snb) - r_cost(stb)) - (act_kb - int(activation[bb]))
                                    if gain > best_gain + 1e-6:
                                        best_gain, best_b, best_nb, best_snb, best_bk = gain, b, nb, snb, kb
                        if best_b != -1:
                            if d1 > 0:
                                routes[r1][p1] = (nt1, nt1 + dur, u, v, l, dur, rev_l)
                                line_times[l].remove(t1)
                                line_times[l].append(nt1)
                            if d2 > 0:
                                routes[r2][p2] = (nt2, nt2 + dur, u, v, l, dur, rev_l)
                                line_times[l].remove(t2)
                                line_times[l].append(nt2)
                            routes[best_b], stats[best_b], bus_of[best_b] = best_nb, best_snb, best_bk
                            if best_bk in free_b:
                                free_b = get_free_buses(bus_of)
                            line_times[l].append(t_new)
                            line_times[l].sort()
                            changed = True
                            shifted = True
                            break
                    if shifted:
                        break

        # 3) Drop unprofitable trips
        for a in range(len(routes)):
            if time.time() >= deadline:
                break
            ra, sta, ba = routes[a], stats[a], bus_of[a]
            if len(ra) <= 1:
                continue
            for i in range(len(ra)):
                tr = ra[i]
                if not can_drop_line(tr[4], tr[0]):
                    continue
                na = ra[:i] + ra[i + 1 :]
                sna = calc_route(na)
                gain = (r_cost(sta) - r_cost(sna)) - tr[6]
                if gain > 1e-6 and bus_feas(ba, sna[0], sna[1]):
                    routes[a], stats[a] = na, sna
                    line_times[tr[4]].remove(tr[0])
                    changed = True
                    break

        return changed

    gp_env = gp.Env(params={"OutputFlag": 0}) if HAS_GUROBI else None

    def run_gurobi_mip_lns(routes, bus_of, stats, mode="dh", m_routes=4, time_lim=2.0):
        """Exact Multi-Commodity Trip-DAG MIP via Gurobi 13.0 (<= 1950 vars) on a cluster of m routes!"""
        if not HAS_GUROBI:
            return False
        N = len(routes)
        if N <= m_routes:
            return False

        # Choose seed route
        if mode == "dh":
            scores = np.array([0.2 + 4.0 * st[2] + 1.5 * max(0, st[3] - 2) for st in stats])
        elif mode == "dissolve":
            scores = np.array([
                0.2 + max(0.0, 82.0 - st[0]) * 1.5 + 2.0 * st[2] + 1.0 * st[3]
                for st in stats
            ])
        else:
            scores = np.ones(N, dtype=np.float64)

        probs = scores / scores.sum()
        seed = int(np.random.choice(N, p=probs))

        # Select m_routes - 1 neighbor routes with highest space-time compatibility with seed
        seed_rt = routes[seed]
        compat = np.zeros(N, dtype=np.float64)
        for b in range(N):
            if b == seed:
                continue
            rb = routes[b]
            c_sc = 0.0
            for t1 in seed_rt:
                for t2 in rb:
                    dt1 = t2[0] - t1[1]
                    if 0 <= dt1 <= 12 and dist_empty[t1[3], t2[2]] <= min(4, dt1):
                        c_sc += 3.0 / (1.0 + dist_empty[t1[3], t2[2]])
                    dt2 = t1[0] - t2[1]
                    if 0 <= dt2 <= 12 and dist_empty[t2[3], t1[2]] <= min(4, dt2):
                        c_sc += 3.0 / (1.0 + dist_empty[t2[3], t1[2]])
            # Bonus for routes with spare battery or deadhead
            c_sc += 0.3 * stats[b][2] + 0.1 * max(0, 75 - stats[b][0])
            compat[b] = c_sc + 0.05

        compat[seed] = 0.0
        p_nb = compat / compat.sum()
        neighbors = np.random.choice(N, size=m_routes - 1, replace=False, p=p_nb).tolist()
        chosen = sorted([seed] + neighbors)
        chosen_set = set(chosen)

        # Collect sub-trips and record current route memberships for warm start
        sub_trips = []
        trip_to_cur_pos = {}  # (orig_route_slot, pos_in_route) -> trip_idx
        cur_route_trip_idxs = [[] for _ in range(len(chosen))]
        for slot, ridx in enumerate(chosen):
            for tr in routes[ridx]:
                sub_trips.append((tr, slot))
        sub_trips.sort(key=lambda x: x[0])
        trips_only = [x[0] for x in sub_trips]
        n = len(trips_only)
        if n == 0:
            return False

        for tid, (tr, slot) in enumerate(sub_trips):
            cur_route_trip_idxs[slot].append(tid)

        # Candidate bus pool: current m buses + up to 1 best free bus (if room in var budget)
        cur_buses = [bus_of[ridx] for ridx in chosen]
        free_b = get_free_buses(bus_of)
        extra_buses = []
        if free_b:
            # Pick highest-capacity-per-cost free bus
            free_sorted = sorted(free_b, key=lambda k: activation[k] - 0.55 * cap_s_arr[k])
            extra_buses = free_sorted[:1]
        cand_buses = cur_buses + extra_buses
        B = len(cand_buses)

        # Budget: B * (|E| + 2*n + 6) <= 1950
        max_E = (1940 // B) - 2 * n - 6
        if max_E < n:
            # Drop extra bus to fit Gurobi limit
            cand_buses = cur_buses
            B = len(cand_buses)
            max_E = (1940 // B) - 2 * n - 6
            if max_E < n:
                return False

        # Build directed compatibility arcs E (always include current route arcs!)
        cur_arcs = set()
        for tlist in cur_route_trip_idxs:
            for p in range(len(tlist) - 1):
                cur_arcs.add((tlist[p], tlist[p + 1]))

        max_deg = max(2, (max_E - len(cur_arcs)) // max(1, n))
        arcs_sub = set(cur_arcs)
        for i in range(n):
            ti = trips_only[i]
            cands_j = []
            for j in range(i + 1, n):
                tj = trips_only[j]
                de = int(dist_empty[ti[3], tj[2]])
                wt = tj[0] - ti[1] - de
                if wt < 0:
                    continue
                if de <= 8 and wt <= 35:
                    cands_j.append((dh_cost * de + 0.12 * wt, j))
            cands_j.sort()
            for _, j in cands_j[:max_deg]:
                if len(arcs_sub) < max_E:
                    arcs_sub.add((i, j))

        arcs_list = sorted(arcs_sub)
        E_cnt = len(arcs_list)
        total_vars = B * (E_cnt + 2 * n + 6)
        total_constrs = n + B * (n + 2 + D + 1) + 1
        if total_vars > 1990 or total_constrs > 1990:
            return False

        # Old subproblem cost
        old_sub_cost = sum(
            int(activation[bus_of[ridx]]) + dh_cost * stats[ridx][1] for ridx in chosen
        )

        try:
            m = gp.Model(env=gp_env)
            m.Params.OutputFlag = 0
            m.Params.Threads = 2
            m.Params.TimeLimit = float(time_lim)
            m.Params.MIPFocus = 1

            x = m.addVars(B, E_cnt, vtype=gp.GRB.BINARY)
            s_v = m.addVars(B, n, vtype=gp.GRB.BINARY)
            e_v = m.addVars(B, n, vtype=gp.GRB.BINARY)
            u_v = m.addVars(B, vtype=gp.GRB.BINARY)
            d_v = m.addVars(B, D, vtype=gp.GRB.BINARY)
            app_v = m.addVars(B, lb=0.0, ub=26.0, vtype=gp.GRB.CONTINUOUS)

            in_arcs = [[] for _ in range(n)]
            out_arcs = [[] for _ in range(n)]
            arc_dh = [0] * E_cnt
            for ei, (i, j) in enumerate(arcs_list):
                out_arcs[i].append(ei)
                in_arcs[j].append(ei)
                arc_dh[ei] = int(dist_empty[trips_only[i][3], trips_only[j][2]])

            # Every trip visited exactly once
            for i in range(n):
                m.addConstr(
                    gp.quicksum(s_v[b, i] + gp.quicksum(x[b, ei] for ei in in_arcs[i]) for b in range(B)) == 1
                )

            # Flow conservation, depot, and battery per bus b
            for b in range(B):
                bk = cand_buses[b]
                sr_k, er_k, bat_k = int(service_rate[bk]), int(empty_rate[bk]), int(battery[bk])
                for i in range(n):
                    m.addConstr(
                        s_v[b, i] + gp.quicksum(x[b, ei] for ei in in_arcs[i])
                        == e_v[b, i] + gp.quicksum(x[b, ei] for ei in out_arcs[i])
                    )
                m.addConstr(gp.quicksum(s_v[b, i] for i in range(n)) == u_v[b])
                m.addConstr(gp.quicksum(d_v[b, dd] for dd in range(D)) == u_v[b])
                for dd in range(D):
                    m.addConstr(
                        app_v[b]
                        >= gp.quicksum(int(approach[dd, trips_only[i][2]]) * s_v[b, i] for i in range(n))
                        + gp.quicksum(int(approach[dd, trips_only[i][3]]) * e_v[b, i] for i in range(n))
                        - 26.0 * (1.0 - d_v[b, dd])
                    )
                # Battery constraint
                m.addConstr(
                    sr_k
                    * gp.quicksum(
                        trips_only[i][5] * (s_v[b, i] + gp.quicksum(x[b, ei] for ei in in_arcs[i]))
                        for i in range(n)
                    )
                    + er_k * (app_v[b] + gp.quicksum(arc_dh[ei] * x[b, ei] for ei in range(E_cnt)))
                    <= bat_k * u_v[b]
                )

            # Never use more buses than current
            m.addConstr(gp.quicksum(u_v[b] for b in range(B)) <= m_routes)

            obj = gp.quicksum(
                int(activation[cand_buses[b]]) * u_v[b]
                + dh_cost * app_v[b]
                + dh_cost * gp.quicksum(arc_dh[ei] * x[b, ei] for ei in range(E_cnt))
                for b in range(B)
            )
            m.setObjective(obj, gp.GRB.MINIMIZE)

            # Provide exact warm start from current routes!
            arc_to_ei = {pair: ei for ei, pair in enumerate(arcs_list)}
            for b in range(B):
                if b < len(chosen):
                    tlist = cur_route_trip_idxs[b]
                    u_v[b].Start = 1.0
                    s_v[b, tlist[0]].Start = 1.0
                    e_v[b, tlist[-1]].Start = 1.0
                    bd = int(best_depot_mat[trips_only[tlist[0]][2], trips_only[tlist[-1]][3]])
                    d_v[b, bd].Start = 1.0
                    app_v[b].Start = float(best_app_mat[trips_only[tlist[0]][2], trips_only[tlist[-1]][3]])
                    for p in range(len(tlist) - 1):
                        x[b, arc_to_ei[(tlist[p], tlist[p + 1])]].Start = 1.0
                else:
                    u_v[b].Start = 0.0

            m.optimize()
            if m.SolCount == 0 or m.ObjVal >= old_sub_cost - 0.5:
                return False

            # Extract new routes
            new_sub_routes = []
            for b in range(B):
                if u_v[b].X < 0.5:
                    continue
                # Find start trip
                st_i = -1
                for i in range(n):
                    if s_v[b, i].X > 0.5:
                        st_i = i
                        break
                if st_i == -1:
                    continue
                rt = [trips_only[st_i]]
                cur_i = st_i
                visited = {st_i}
                while True:
                    nxt_i = -1
                    for ei in out_arcs[cur_i]:
                        if x[b, ei].X > 0.5:
                            nxt_i = arcs_list[ei][1]
                            break
                    if nxt_i == -1 or nxt_i in visited:
                        break
                    visited.add(nxt_i)
                    rt.append(trips_only[nxt_i])
                    cur_i = nxt_i
                new_sub_routes.append(rt)

            # Sanity check: exact trip count
            if sum(len(rt) for rt in new_sub_routes) != n:
                return False

            keep_routes = [routes[ridx] for ridx in range(N) if ridx not in chosen_set]
            cand_all = keep_routes + new_sub_routes
            info_c, prof_c, infeas_c = assign_buses(cand_all)
            if infeas_c == 0 and prof_c > cur_prof + 1e-6:
                routes[:] = cand_all
                bus_of[:] = info_c[0]
                stats[:] = info_c[1]
                return True
            return False
        except Exception:
            return False

    def run_mcf_lns_step(routes, bus_of, stats, k_destroy=10):
        """Destroy k_destroy routes, re-pack via MCF + penalty repair."""
        N = len(routes)
        if N <= k_destroy:
            return False
        weights = np.array([1.0 + 3.0 * st[2] + 1.5 * st[3] + max(0, 75 - st[0]) * 0.5 for st in stats])
        probs = weights / weights.sum()
        chosen = sorted(np.random.choice(N, size=k_destroy, replace=False, p=probs).tolist())
        chosen_set = set(chosen)

        sub_trips = []
        keep_routes = []
        for idx_r in range(N):
            if idx_r in chosen_set:
                sub_trips.extend(routes[idx_r])
            else:
                keep_routes.append(routes[idx_r])
        sub_trips.sort()

        for tN in [k_destroy - 1, k_destroy]:
            if tN < 1:
                continue
            raw_ch = solve_mcf_chains(
                sub_trips, S, H, D, L, dh_cost, origin, dest, empty, approach, target_N=tN, jitter=0.05
            )
            if not raw_ch:
                continue
            # Check direct or split
            cand_all = keep_routes + raw_ch
            info_c, prof_c, infeas_c = assign_buses(cand_all)
            if infeas_c == 0 and prof_c > cur_prof + 1e-6:
                routes[:] = cand_all
                bus_of[:] = info_c[0]
                stats[:] = info_c[1]
                return True
            for mS in [82, 86]:
                sub_r = []
                for ch in raw_ch:
                    sub_r.extend(split_chain_dp(ch, max_S=mS))
                if len(keep_routes) + len(sub_r) > K:
                    continue
                cand_all = keep_routes + sub_r
                info_c, prof_c, infeas_c = assign_buses(cand_all)
                if infeas_c == 0 and prof_c > cur_prof + 1e-6:
                    routes[:] = cand_all
                    bus_of[:] = info_c[0]
                    stats[:] = info_c[1]
                    return True
        return False

    deadline = t_global + budget
    outer_it = 0
    stagnation = 0
    while time.time() < deadline:
        outer_it += 1
        any_imp = False
        if run_merge(routes, bus_of, stats):
            any_imp = True
        if run_dissolve(routes, bus_of, stats, deadline):
            any_imp = True
        cur_prof_ref = [cur_prof]
        if run_2opt(routes, bus_of, stats, deadline, cur_prof_ref):
            any_imp = True
            cur_prof = cur_prof_ref[0]
        if run_subchain_relocate(routes, bus_of, stats, deadline, max_k=3):
            any_imp = True
        if run_trip_swap(routes, bus_of, stats, deadline):
            any_imp = True
        if run_timetable_polish(routes, bus_of, stats, deadline):
            any_imp = True

        info_new, prof_new, infeas_new = assign_buses(routes)
        assert infeas_new == 0
        bus_of[:] = info_new[0]
        stats[:] = info_new[1]
        if prof_new > cur_prof + 1e-6:
            cur_prof = prof_new
            any_imp = True
            stagnation = 0
        else:
            stagnation += 1

        print(
            f"[LS iter {outer_it}] {time.time()-t_global:.1f}s: N={len(routes)}, profit={cur_prof:.1f}, "
            f"dh_int={sum(x[2] for x in stats)}, app={sum(x[3] for x in stats)}",
            flush=True,
        )

        if not any_imp:
            # Launch Gurobi Exact Multi-Route MIP LNS!
            lns_improved = False
            mip_modes = ["dissolve", "dh", "dh", "dissolve", "random"]
            for step_i in range(25):
                if time.time() >= deadline:
                    break
                mode = mip_modes[step_i % len(mip_modes)]
                m_sz = random.choice([3, 4, 4, 5])
                t_lim = min(2.0 if m_sz <= 4 else 3.0, max(0.5, deadline - time.time()))
                if HAS_GUROBI and run_gurobi_mip_lns(routes, bus_of, stats, mode=mode, m_routes=m_sz, time_lim=t_lim):
                    info_new, prof_new, infeas_new = assign_buses(routes)
                    assert infeas_new == 0
                    bus_of[:] = info_new[0]
                    stats[:] = info_new[1]
                    cur_prof = prof_new
                    lns_improved = True
                    stagnation = 0
                    print(
                        f"[MIP-LNS] {time.time()-t_global:.1f}s: mode={mode}, m={m_sz}, N={len(routes)}, "
                        f"profit={cur_prof:.1f}, dh_int={sum(x[2] for x in stats)}, app={sum(x[3] for x in stats)}",
                        flush=True,
                    )
                    break
                if step_i % 6 == 5 and time.time() < deadline:
                    k_d = random.choice([8, 10, 14])
                    if run_mcf_lns_step(routes, bus_of, stats, k_destroy=k_d):
                        info_new, prof_new, infeas_new = assign_buses(routes)
                        assert infeas_new == 0
                        bus_of[:] = info_new[0]
                        stats[:] = info_new[1]
                        cur_prof = prof_new
                        lns_improved = True
                        stagnation = 0
                        print(
                            f"[MCF-LNS] {time.time()-t_global:.1f}s: k={k_d}, N={len(routes)}, profit={cur_prof:.1f}",
                            flush=True,
                        )
                        break
            if not lns_improved and time.time() >= deadline:
                break

    # Final exact bus assignment
    (bus_of, stats), final_prof, infeas = assign_buses(routes)
    assert infeas == 0

    # Convert routes to exact (bus, arc) decision arrays
    arcs, start_arc, end_arc, wait_arc, service_arc, empty_arc = build_arc_tables(
        S, H, D, L, origin, dest, trip, empty, dwell
    )

    bus_list = []
    arc_list = []
    used_buses = set()
    for ri, rt in enumerate(routes):
        k = int(bus_of[ri])
        used_buses.add(k)
        bd = int(stats[ri][4])
        s_first = rt[0][2]
        bus_list.append(k)
        arc_list.append(int(start_arc[bd, s_first]))
        for t in range(0, rt[0][0]):
            bus_list.append(k)
            arc_list.append(int(wait_arc[s_first, t]))
        for idx_i, tr in enumerate(rt):
            bus_list.append(k)
            arc_list.append(int(service_arc[(tr[4], tr[0])]))
            cur_s, cur_t = tr[3], tr[1]
            if idx_i + 1 < len(rt):
                nxt_s, nxt_t = rt[idx_i + 1][2], rt[idx_i + 1][0]
                while cur_s != nxt_s:
                    l_e = int(next_line_empty[cur_s, nxt_s])
                    bus_list.append(k)
                    arc_list.append(int(empty_arc[(l_e, cur_t)]))
                    cur_t += int(empty[l_e])
                    cur_s = int(dest[l_e])
                for t in range(cur_t, nxt_t):
                    bus_list.append(k)
                    arc_list.append(int(wait_arc[nxt_s, t]))
            else:
                for t in range(cur_t, H):
                    bus_list.append(k)
                    arc_list.append(int(wait_arc[cur_s, t]))
                bus_list.append(k)
                arc_list.append(int(end_arc[bd, cur_s]))

    for k in range(K):
        if k not in used_buses:
            bus_list.append(k)
            arc_list.append(0)

    order_pairs = sorted(zip(bus_list, arc_list))
    bus_arr = np.array([p[0] for p in order_pairs], dtype=np.int64)
    arc_arr = np.array([p[1] for p in order_pairs], dtype=np.int64)

    v_prof, v_rev, v_dh, v_act = verify_solution(
        bus_arr,
        arc_arr,
        arcs,
        S,
        H,
        K,
        D,
        L,
        dwell,
        dh_cost,
        origin,
        dest,
        trip,
        empty,
        min_gap,
        max_gap,
        revenue,
        approach,
        service_rate,
        empty_rate,
        battery,
        activation,
    )
    print(
        f"[VERIFIED] profit={v_prof} (rev={v_rev}, dh={v_dh}, act={v_act}), "
        f"active_buses={len(used_buses)}/{K}, M={len(bus_arr)}, total_time={time.time()-t_global:.1f}s",
        flush=True,
    )

    buf = io.BytesIO()
    np.savez_compressed(buf, bus=bus_arr, arc=arc_arr)
    b64 = base64.b64encode(buf.getvalue()).decode("ascii")
    out_obj = {
        "npz_base64": b64,
        "objective": float(v_prof),
    }
    with open(output_path, "w") as f:
        json.dump(out_obj, f)


if __name__ == "__main__":
    main()
