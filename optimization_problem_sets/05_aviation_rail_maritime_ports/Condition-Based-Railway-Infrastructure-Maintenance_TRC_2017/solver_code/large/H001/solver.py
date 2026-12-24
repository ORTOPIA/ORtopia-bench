import base64
import io
import json
import os
import sys
import time
from itertools import combinations

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

try:
    import gurobipy as gp
    HAS_GUROBI = True
except Exception:
    HAS_GUROBI = False


def generate_patterns(control_steps: int, max_renewals: int, spacing: int):
    patterns = [()]

    def backtrack(start: int, current: tuple):
        if len(current) == max_renewals:
            return
        for t in range(start, control_steps):
            nxt = current + (t,)
            patterns.append(nxt)
            backtrack(t + spacing, nxt)

    backtrack(0, ())
    return patterns


def precompute_pattern_tables(x0, inc, ren, lim, rcost, patterns):
    N, H, T = inc.shape
    P = len(patterns)
    cum_inc = np.zeros((N, H, T + 1), dtype=np.int32)
    cum_inc[:, :, 1:] = np.cumsum(inc, axis=2)

    costs = np.empty((N, P), dtype=np.float64)
    if H <= 64:
        fail_mask = np.zeros((N, P), dtype=np.uint64)
        bit_weights = np.uint64(1) << np.arange(H, dtype=np.uint64)
    else:
        fail_mask = np.zeros((N, P, H), dtype=np.bool_)
        bit_weights = None

    x_seg = np.empty((N, H, T), dtype=np.int32)
    for idx, pat in enumerate(patterns):
        if len(pat) == 0:
            x_seg[:] = x0[:, None, None] + cum_inc[:, :, 1:]
        else:
            prev_t = 0
            for k, t in enumerate(pat):
                if k == 0:
                    if t > 0:
                        x_seg[:, :, :t] = x0[:, None, None] + cum_inc[:, :, 1:t + 1]
                else:
                    x_seg[:, :, prev_t:t] = (
                        ren[:, :, prev_t:prev_t + 1]
                        + (cum_inc[:, :, prev_t + 1:t + 1] - cum_inc[:, :, prev_t + 1:prev_t + 2])
                    )
                prev_t = t
            x_seg[:, :, prev_t:] = (
                ren[:, :, prev_t:prev_t + 1]
                + (cum_inc[:, :, prev_t + 1:] - cum_inc[:, :, prev_t + 1:prev_t + 2])
            )
        costs[:, idx] = x_seg.mean(axis=1).sum(axis=1) + len(pat) * rcost
        f = (x_seg > lim[:, None, None]).any(axis=2)
        if H <= 64:
            fail_mask[:, idx] = (f * bit_weights[None, :]).sum(axis=1, dtype=np.uint64)
        else:
            fail_mask[:, idx, :] = f

    return costs, fail_mask


def get_valid_mask(fail_mask, F_tuple, H):
    if H <= 64:
        F_mask = np.uint64(0)
        for h in F_tuple:
            F_mask |= np.uint64(1) << np.uint64(h)
        return (fail_mask & ~F_mask) == 0
    else:
        keep_h = np.ones(H, dtype=np.bool_)
        for h in F_tuple:
            keep_h[h] = False
        return ~fail_mask[:, :, keep_h].any(axis=2)


def solve_lp_for_F(costs, fail_mask, pat_mat, lab, par, wtime, pbud, F_tuple, H):
    N, P = costs.shape
    C = pat_mat.shape[1]
    valid = get_valid_mask(fail_mask, F_tuple, H)
    jj, pp = np.nonzero(valid)
    num_vars = len(jj)
    c = costs[jj, pp]

    A_eq = csc_matrix((np.ones(num_vars), (jj, np.arange(num_vars))), shape=(N, num_vars))
    b_eq = np.ones(N, dtype=np.float64)

    rows, cols, vals = [], [], []
    for t in range(C):
        idx_t = np.nonzero(pat_mat[pp, t] == 1)[0]
        j_t = jj[idx_t]
        rows.append(np.full(len(idx_t), t, dtype=np.int32))
        cols.append(idx_t)
        vals.append(lab[j_t])
        rows.append(np.full(len(idx_t), C + t, dtype=np.int32))
        cols.append(idx_t)
        vals.append(par[j_t])

    A_ub = csc_matrix(
        (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
        shape=(2 * C, num_vars),
    )
    b_ub = np.concatenate([wtime, pbud]).astype(np.float64)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method="highs")
    return res, valid, jj, pp


def lagrangian_sweep_subsets(costs, fail_mask, pat_mat, lab, par, wtime, pbud, alpha, beta, H, max_fail):
    N, P = costs.shape
    rc = costs + lab[:, None] * (pat_mat @ alpha)[None, :] + par[:, None] * (pat_mat @ beta)[None, :]
    const_term = -float(alpha @ wtime + beta @ pbud)

    if H > 64 or max_fail == 0:
        return [((), const_term + np.where(get_valid_mask(fail_mask, (), H), rc, 1e18).min(axis=1).sum())]

    base_rc = np.where(fail_mask == 0, rc, 1e18).min(axis=1)
    base_lb = const_term + float(base_rc.sum())

    popcnt = np.zeros_like(fail_mask, dtype=np.int8)
    for b in range(H):
        popcnt += ((fail_mask >> np.uint64(b)) & np.uint64(1)).astype(np.int8)

    useful = (rc < base_rc[:, None] - 1e-9) & (popcnt <= max_fail) & (fail_mask != 0)
    comp_useful = []
    for j in range(N):
        ps = np.nonzero(useful[j])[0]
        if len(ps) > 0:
            order = np.argsort(rc[j, ps])
            ps = ps[order]
            comp_useful.append((fail_mask[j, ps], base_rc[j] - rc[j, ps]))

    subsets = list(combinations(range(H), max_fail))
    masks = np.zeros(len(subsets), dtype=np.uint64)
    for idx, comb in enumerate(subsets):
        m = np.uint64(0)
        for h in comb:
            m |= np.uint64(1) << np.uint64(h)
        masks[idx] = m

    total_sav = np.zeros(len(subsets), dtype=np.float64)
    for fms, savs in comp_useful:
        best_j = np.zeros(len(subsets), dtype=np.float64)
        for fm_val, sav_val in zip(fms, savs):
            hit = (fm_val & ~masks) == 0
            best_j = np.maximum(best_j, np.where(hit, sav_val, 0.0))
        total_sav += best_j

    lbs = base_lb - total_sav
    order = np.argsort(lbs)
    return [(subsets[i], float(lbs[i])) for i in order]


def choose_sub_thresh(mask_allowed, gap_rc, max_alt_vars=1800, max_sos_constrs=1900, warm_pat=None, hi_init=2.5):
    N = gap_rc.shape[0]
    lo, hi = 0.0, hi_init
    best_th = 0.0
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        keep = mask_allowed & (gap_rc <= mid)
        if warm_pat is not None:
            keep[np.arange(N), warm_pat] = True
        cnt = keep.sum(axis=1)
        # Ensure every component has at least 1 pattern
        n_alt = int(np.maximum(cnt - 1, 0).sum())
        n_sos = int((cnt >= 3).sum())
        if n_alt <= max_alt_vars and n_sos <= max_sos_constrs:
            best_th = mid
            lo = mid
        else:
            hi = mid
    return best_th


def solve_rc_sub_gurobi(
    costs, pat_mat, lab, par, wtime, pbud, alpha, beta, gap_rc, keep,
    time_limit=15.0, warm_pat=None, slack_ub_lab=None, slack_ub_par=None, mip_focus=1
):
    N, P = costs.shape
    C = pat_mat.shape[1]

    # Ensure every component has at least 1 kept pattern
    keep = keep.copy()
    if warm_pat is not None:
        keep[np.arange(N), warm_pat] = True
    empty = np.nonzero(keep.sum(axis=1) == 0)[0]
    for j in empty:
        keep[j, int(np.argmin(gap_rc[j]))] = True

    # Substitute base_pat[j] = min-gap_rc pattern in keep[j]
    base_pat = np.argmin(np.where(keep, gap_rc, 1e18), axis=1).astype(np.int32)
    rem_w = (wtime - (pat_mat[base_pat].T @ lab)).astype(np.float64)
    rem_p = (pbud - (pat_mat[base_pat].T @ par)).astype(np.float64)

    alt_mask = keep.copy()
    alt_mask[np.arange(N), base_pat] = False
    alt_j, alt_p = np.nonzero(alt_mask)
    nvars = len(alt_j)
    if nvars == 0:
        if rem_w.min() >= -1e-9 and rem_p.min() >= -1e-9:
            return base_pat, float(costs[np.arange(N), base_pat].sum()), True
        return None, None, False

    counts = np.bincount(alt_j, minlength=N)
    multi_j = np.nonzero(counts >= 2)[0]
    n_sos = len(multi_j)

    # Guard against Gurobi size-limited license (2000 vars, 2000 constrs)
    if nvars + 2 * C > 1995 or n_sos + 2 * C > 1995:
        return None, None, False

    m = gp.Model()
    m.setParam("OutputFlag", 0)
    m.setParam("Threads", 2)
    m.setParam("TimeLimit", max(0.5, float(time_limit)))
    m.setParam("MIPGap", 0.0)
    m.setParam("MIPGapAbs", 1e-6)
    m.setParam("MIPFocus", mip_focus)

    z = m.addMVar(nvars, vtype=gp.GRB.BINARY)
    dgap = gap_rc[alt_j, alt_p] - gap_rc[alt_j, base_pat[alt_j]]

    if slack_ub_lab is None:
        ub_lab = np.full(C, gp.GRB.INFINITY, dtype=np.float64)
    else:
        ub_lab = np.asarray(slack_ub_lab, dtype=np.float64)
    if slack_ub_par is None:
        ub_par = np.full(C, gp.GRB.INFINITY, dtype=np.float64)
    else:
        ub_par = np.asarray(slack_ub_par, dtype=np.float64)

    s_lab = m.addMVar(C, lb=0.0, ub=ub_lab)
    s_par = m.addMVar(C, lb=0.0, ub=ub_par)

    m.setObjective(dgap @ z + alpha @ s_lab + beta @ s_par, gp.GRB.MINIMIZE)

    if n_sos > 0:
        j_to_row = np.full(N, -1, dtype=np.int32)
        j_to_row[multi_j] = np.arange(n_sos, dtype=np.int32)
        in_multi = j_to_row[alt_j] >= 0
        rows_s = j_to_row[alt_j[in_multi]]
        cols_s = np.nonzero(in_multi)[0]
        A_sos = csc_matrix((np.ones(len(cols_s)), (rows_s, cols_s)), shape=(n_sos, nvars))
        m.addMConstr(A_sos, z, "<=", np.ones(n_sos))

    dpat = pat_mat[alt_p].astype(np.int32) - pat_mat[base_pat[alt_j]].astype(np.int32)
    R_rows, R_cols, R_vals = [], [], []
    for t in range(C):
        nz = np.nonzero(dpat[:, t] != 0)[0]
        if len(nz) > 0:
            R_rows.append(np.full(len(nz), t, dtype=np.int32))
            R_cols.append(nz)
            R_vals.append((dpat[nz, t] * lab[alt_j[nz]]).astype(np.float64))
            R_rows.append(np.full(len(nz), C + t, dtype=np.int32))
            R_cols.append(nz)
            R_vals.append((dpat[nz, t] * par[alt_j[nz]]).astype(np.float64))

    if R_rows:
        A_res = csc_matrix(
            (np.concatenate(R_vals), (np.concatenate(R_rows), np.concatenate(R_cols))),
            shape=(2 * C, nvars),
        )
        m.addConstr(A_res @ z + gp.hstack([s_lab, s_par]) == np.concatenate([rem_w, rem_p]))
    else:
        m.addConstr(gp.hstack([s_lab, s_par]) == np.concatenate([rem_w, rem_p]))

    if warm_pat is not None:
        z.Start = (warm_pat[alt_j] == alt_p).astype(np.float64)

    m.optimize()
    if m.SolCount == 0:
        return None, None, False

    sol_pat = base_pat.copy()
    chosen = np.nonzero(z.X > 0.5)[0]
    sol_pat[alt_j[chosen]] = alt_p[chosen]
    real_obj = float(costs[np.arange(N), sol_pat].sum())
    return sol_pat, real_obj, (m.Status == gp.GRB.OPTIMAL)


def solve_rc_sub_highs(
    costs, pat_mat, lab, par, wtime, pbud, alpha, beta, gap_rc, keep,
    time_limit=25.0, zero_slack=False
):
    N, P = costs.shape
    C = pat_mat.shape[1]
    keep = keep.copy()
    empty = np.nonzero(keep.sum(axis=1) == 0)[0]
    for j in empty:
        keep[j, int(np.argmin(gap_rc[j]))] = True

    base_pat = np.argmin(np.where(keep, gap_rc, 1e18), axis=1).astype(np.int32)
    rem_w = (wtime - (pat_mat[base_pat].T @ lab)).astype(np.float64)
    rem_p = (pbud - (pat_mat[base_pat].T @ par)).astype(np.float64)

    alt_mask = keep.copy()
    alt_mask[np.arange(N), base_pat] = False
    alt_j, alt_p = np.nonzero(alt_mask)
    nvars = len(alt_j)
    if nvars == 0:
        if rem_w.min() >= -1e-9 and rem_p.min() >= -1e-9:
            return base_pat, float(costs[np.arange(N), base_pat].sum())
        return None, None

    counts = np.bincount(alt_j, minlength=N)
    multi_j = np.nonzero(counts >= 2)[0]
    n_sos = len(multi_j)

    dgap = gap_rc[alt_j, alt_p] - gap_rc[alt_j, base_pat[alt_j]]
    c_all = np.concatenate([dgap, alpha, beta])
    integrality = np.concatenate([np.ones(nvars, dtype=np.int8), np.zeros(2 * C, dtype=np.int8)])
    ub_s_lab = np.where((alpha > 1e-6) & zero_slack, 0.0, np.inf)
    ub_s_par = np.where((beta > 1e-6) & zero_slack, 0.0, np.inf)
    ub_all = np.concatenate([np.ones(nvars), ub_s_lab, ub_s_par])

    rows, cols, vals = [], [], []
    if n_sos > 0:
        j_to_row = np.full(N, -1, dtype=np.int32)
        j_to_row[multi_j] = np.arange(n_sos, dtype=np.int32)
        in_multi = j_to_row[alt_j] >= 0
        rows.append(j_to_row[alt_j[in_multi]])
        cols.append(np.nonzero(in_multi)[0])
        vals.append(np.ones(int(in_multi.sum())))

    dpat = pat_mat[alt_p].astype(np.int32) - pat_mat[base_pat[alt_j]].astype(np.int32)
    for t in range(C):
        nz = np.nonzero(dpat[:, t] != 0)[0]
        if len(nz) > 0:
            rows.append(np.full(len(nz), n_sos + t, dtype=np.int32))
            cols.append(nz)
            vals.append((dpat[nz, t] * lab[alt_j[nz]]).astype(np.float64))
            rows.append(np.full(len(nz), n_sos + C + t, dtype=np.int32))
            cols.append(nz)
            vals.append((dpat[nz, t] * par[alt_j[nz]]).astype(np.float64))

    # Add identity for slacks
    rows.append(n_sos + np.arange(2 * C, dtype=np.int32))
    cols.append(nvars + np.arange(2 * C, dtype=np.int32))
    vals.append(np.ones(2 * C, dtype=np.float64))

    A = csc_matrix(
        (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
        shape=(n_sos + 2 * C, nvars + 2 * C),
    )
    lb_c = np.concatenate([np.full(n_sos, -np.inf), rem_w, rem_p])
    ub_c = np.concatenate([np.ones(n_sos), rem_w, rem_p])

    res = milp(
        c=c_all,
        integrality=integrality,
        bounds=Bounds(np.zeros(nvars + 2 * C), ub_all),
        constraints=LinearConstraint(A, lb_c, ub_c),
        options={"time_limit": max(1.0, float(time_limit)), "mip_rel_gap": 0.0},
    )
    if res.x is None:
        return None, None
    sol_pat = base_pat.copy()
    chosen = np.nonzero(res.x[:nvars] > 0.5)[0]
    sol_pat[alt_j[chosen]] = alt_p[chosen]
    return sol_pat, float(costs[np.arange(N), sol_pat].sum())


def compute_exact_slack_ubs(alpha, beta, best_gap):
    ub_lab = np.where(alpha > 1e-6, np.floor(np.maximum(0.0, (best_gap - 1e-6) / np.maximum(alpha, 1e-9))), np.inf)
    ub_par = np.where(beta > 1e-6, np.floor(np.maximum(0.0, (best_gap - 1e-6) / np.maximum(beta, 1e-9))), np.inf)
    return ub_lab, ub_par


def verify_solution(renewal, x0, inc, ren, lim, lab, par, rcost, wtime, pbud, max_ren, spacing, max_fail):
    N, H, T = inc.shape
    C = renewal.shape[1]
    assert renewal.shape == (N, C), f"Bad shape {renewal.shape}"
    assert np.all((renewal == 0) | (renewal == 1)), "Non-binary renewal"

    assert np.all(renewal.sum(axis=1) <= max_ren), "Max renewals violated"
    for t in range(C - spacing + 1):
        assert np.all(renewal[:, t:t + spacing].sum(axis=1) <= 1), f"Spacing violated at t={t}"

    lab_used = renewal.T @ lab
    par_used = renewal.T @ par
    assert np.all(lab_used <= wtime), f"Labor budget violated: max excess {(lab_used - wtime).max()}"
    assert np.all(par_used <= pbud), f"Parts budget violated: max excess {(par_used - pbud).max()}"

    x = np.broadcast_to(x0[:, None], (N, H)).astype(np.float64).copy()
    cond_sum = 0.0
    scen_fail = np.zeros(H, dtype=np.bool_)
    for l in range(T):
        if l < C:
            u = renewal[:, l].astype(np.bool_)
            x = np.where(u[:, None], ren[:, :, l], x + inc[:, :, l])
        else:
            x = x + inc[:, :, l]
        cond_sum += x.mean(axis=1).sum()
        scen_fail |= (x > lim[:, None]).any(axis=0)

    n_fail = int(scen_fail.sum())
    assert n_fail <= max_fail, f"Joint chance constraint violated: {n_fail} > {max_fail}"
    ren_cost_total = float((renewal.sum(axis=1) * rcost).sum())
    obj = float(cond_sum + ren_cost_total)
    return obj, n_fail, np.nonzero(scen_fail)[0].tolist()


def main():
    t_start = time.time()
    instance_path = sys.argv[1]
    output_path = sys.argv[2]
    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "300"))
    # Budget up to 210s (leaving ample margin on the shared clock)
    budget = max(30.0, min(210.0, seconds_left - 35.0))

    with open(instance_path, "r", encoding="utf-8") as f:
        inst = json.load(f)

    data_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)), inst["data_file"])
    data = np.load(data_path, allow_pickle=False)

    sev = data["unit_severity"]
    inc = data["increments"]
    ren = data["renewed"]
    lim = data["condition_limit"]
    lab = data["labor"]
    par = data["parts"]
    rcost = data["renewal_cost"]
    wtime = data["working_time"]
    pbud = data["parts_budget"]

    N, H, T = inc.shape
    C = int(inst["control"])
    max_fail = int(inst["failures"])
    max_ren = int(inst["max_renewals"])
    spacing = int(inst["spacing"])
    x0 = sev.mean(axis=1)
    if np.allclose(x0, np.round(x0)):
        x0_int = np.round(x0).astype(np.int32)
    else:
        x0_int = x0

    patterns = generate_patterns(C, max_ren, spacing)
    P = len(patterns)
    pat_mat = np.zeros((P, C), dtype=np.int8)
    for idx, pat in enumerate(patterns):
        for t in pat:
            pat_mat[idx, t] = 1

    costs, fail_mask = precompute_pattern_tables(x0_int, inc, ren, lim, rcost, patterns)

    # Step 1: Solve LP for F = () to get initial resource duals
    res0, _, _, _ = solve_lp_for_F(costs, fail_mask, pat_mat, lab, par, wtime, pbud, (), H)
    alpha0 = -res0.ineqlin.marginals[:C]
    beta0 = -res0.ineqlin.marginals[C:]

    # Step 2: Sweep all C(H, max_fail) subsets via Lagrangian relaxation
    ranked = lagrangian_sweep_subsets(
        costs, fail_mask, pat_mat, lab, par, wtime, pbud, alpha0, beta0, H, max_fail
    )
    best_F = ranked[0][0]

    # Step 3: Solve exact LP for best_F and verify against top alternative subsets
    res_best, valid_best, _, _ = solve_lp_for_F(
        costs, fail_mask, pat_mat, lab, par, wtime, pbud, best_F, H
    )
    lp_lb = float(res_best.fun)
    alpha = -res_best.ineqlin.marginals[:C]
    beta = -res_best.ineqlin.marginals[C:]

    ranked2 = lagrangian_sweep_subsets(
        costs, fail_mask, pat_mat, lab, par, wtime, pbud, alpha, beta, H, max_fail
    )
    checked = {best_F}
    for cand_F, cand_lb in ranked2[:5]:
        if cand_F in checked:
            continue
        if cand_lb < lp_lb + 15.0:
            checked.add(cand_F)
            res_c, valid_c, _, _ = solve_lp_for_F(
                costs, fail_mask, pat_mat, lab, par, wtime, pbud, cand_F, H
            )
            if res_c.success and res_c.fun < lp_lb - 1e-6:
                best_F = cand_F
                res_best = res_c
                valid_best = valid_c
                lp_lb = float(res_c.fun)
                alpha = -res_c.ineqlin.marginals[:C]
                beta = -res_c.ineqlin.marginals[C:]

    rc = costs + lab[:, None] * (pat_mat @ alpha)[None, :] + par[:, None] * (pat_mat @ beta)[None, :]
    min_rc = np.where(valid_best, rc, 1e18).min(axis=1)
    gap_rc = rc - min_rc[:, None]

    best_pat = None
    best_obj = float("inf")
    zero_ub_lab = np.where(alpha > 1e-6, 0.0, np.inf)
    zero_ub_par = np.where(beta > 1e-6, 0.0, np.inf)

    # Step 4: Progressive reduced-cost substituted Gurobi solves
    if HAS_GUROBI:
        stages = [
            (280, 12.0, True, 1),
            (650, 20.0, True, 1),
            (1300, 30.0, True, 1),
            (1850, 35.0, False, 1),
        ]
        for max_alt, tl, force_zero_slack, focus in stages:
            rem = budget - (time.time() - t_start)
            if rem < 12.0:
                break
            th = choose_sub_thresh(
                valid_best, gap_rc, max_alt_vars=max_alt, max_sos_constrs=1900,
                warm_pat=best_pat, hi_init=2.5
            )
            keep = valid_best & (gap_rc <= th)
            if force_zero_slack:
                ub_l, ub_p = zero_ub_lab, zero_ub_par
            elif best_pat is not None:
                ub_l, ub_p = compute_exact_slack_ubs(alpha, beta, best_obj - lp_lb)
            else:
                ub_l, ub_p = None, None
            try:
                sol_pat, sol_obj, _ = solve_rc_sub_gurobi(
                    costs, pat_mat, lab, par, wtime, pbud, alpha, beta, gap_rc, keep,
                    time_limit=min(tl, rem - 5.0), warm_pat=best_pat,
                    slack_ub_lab=ub_l, slack_ub_par=ub_p, mip_focus=focus
                )
                if sol_pat is not None and sol_obj < best_obj - 1e-9:
                    best_pat = sol_pat
                    best_obj = sol_obj
            except Exception:
                pass
            if best_pat is not None and (best_obj - lp_lb) < 1e-3:
                break

        # Fallback without zero_slack if no solution yet
        if best_pat is None:
            rem = budget - (time.time() - t_start)
            if rem > 10.0:
                th = choose_sub_thresh(valid_best, gap_rc, max_alt_vars=1200, max_sos_constrs=1900)
                keep = valid_best & (gap_rc <= th)
                try:
                    sol_pat, sol_obj, _ = solve_rc_sub_gurobi(
                        costs, pat_mat, lab, par, wtime, pbud, alpha, beta, gap_rc, keep,
                        time_limit=min(25.0, rem - 5.0), mip_focus=1
                    )
                    if sol_pat is not None and sol_obj < best_obj:
                        best_pat = sol_pat
                        best_obj = sol_obj
                except Exception:
                    pass

        # Step 5: Period-subset LNS polishing with exact dual-bounded slacks
        if best_pat is not None and (best_obj - lp_lb) >= 1e-3:
            rng = np.random.default_rng(42)
            # First try locking 1 period at a time (14 of 15 periods free), then random 11-13 period subsets
            lock_sets = [[t] for t in range(C)]
            for _ in range(30):
                k_lock = int(rng.integers(2, 5))
                lock_sets.append(rng.choice(C, size=k_lock, replace=False).tolist())

            for lock_list in lock_sets:
                rem = budget - (time.time() - t_start)
                if rem < 10.0 or (best_obj - lp_lb) < 1e-3:
                    break
                win_mask = np.ones(C, dtype=np.bool_)
                win_mask[lock_list] = False
                cur_pm = pat_mat[best_pat]
                diff_out = (pat_mat[None, :, ~win_mask] != cur_pm[:, None, ~win_mask]).any(axis=2)
                allowed = valid_best & (~diff_out)
                max_gap = min(2.5, best_obj - lp_lb + 0.05)
                th = choose_sub_thresh(
                    allowed, gap_rc, max_alt_vars=1650, max_sos_constrs=1900,
                    warm_pat=best_pat, hi_init=max_gap
                )
                keep = allowed & (gap_rc <= th)
                ub_l, ub_p = compute_exact_slack_ubs(alpha, beta, best_obj - lp_lb)
                tl = 5.0 if len(lock_list) == 1 else 4.0
                try:
                    sol_pat, sol_obj, _ = solve_rc_sub_gurobi(
                        costs, pat_mat, lab, par, wtime, pbud, alpha, beta, gap_rc, keep,
                        time_limit=min(tl, rem - 3.0), warm_pat=best_pat,
                        slack_ub_lab=ub_l, slack_ub_par=ub_p, mip_focus=1
                    )
                    if sol_pat is not None and sol_obj < best_obj - 1e-9:
                        best_pat = sol_pat
                        best_obj = sol_obj
                except Exception:
                    pass

    # Fallback with HiGHS if Gurobi didn't find a solution
    if best_pat is None:
        for th, zs in [(0.75, True), (1.0, False), (1.5, False)]:
            rem = budget - (time.time() - t_start)
            if rem < 5.0:
                break
            keep = valid_best & (gap_rc <= th)
            sol_pat, sol_obj = solve_rc_sub_highs(
                costs, pat_mat, lab, par, wtime, pbud, alpha, beta, gap_rc, keep,
                time_limit=min(25.0, rem - 2.0), zero_slack=zs
            )
            if sol_pat is not None and sol_obj < best_obj:
                best_pat = sol_pat
                best_obj = sol_obj
                break

    assert best_pat is not None, "Failed to find feasible solution"

    renewal = np.zeros((N, C), dtype=np.int64)
    for j in range(N):
        for t in patterns[best_pat[j]]:
            renewal[j, t] = 1

    verified_obj, n_fail, fail_list = verify_solution(
        renewal, x0_int, inc, ren, lim, lab, par, rcost, wtime, pbud, max_ren, spacing, max_fail
    )

    buf = io.BytesIO()
    np.savez_compressed(buf, renewal=renewal)
    b64 = base64.b64encode(buf.getvalue()).decode("ascii")
    out_obj = {
        "npz_base64": b64,
        "objective": verified_obj,
    }
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(out_obj, f)

    print(
        f"Done in {time.time() - t_start:.2f}s | F={best_F} (actual_fails={fail_list}) | "
        f"LP_LB={lp_lb:.6f} | obj={verified_obj:.6f} | gap={verified_obj - lp_lb:.6f}",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
