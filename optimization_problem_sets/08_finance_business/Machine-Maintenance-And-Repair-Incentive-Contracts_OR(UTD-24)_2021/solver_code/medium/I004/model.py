# -*- coding: utf-8 -*-
# P0511 machine maintenance / repair contract -- instance medium_04


import math
import numpy as np


def _params(data):
    p = dict(
        r=float(data["r"]), R=float(data["R"]),
        mu_u=float(data["mu_up"]), mubar_u=float(data["mu_up_shirk"]),
        mu_d=float(data["mu_down"]), mulow_d=float(data["mu_down_shirk"]),
        c_u=float(data["c_up"]), c_d=float(data["c_down"]),
    )
    p["beta_u"] = p["c_u"] / (p["mubar_u"] - p["mu_u"])
    p["beta_d"] = p["c_d"] / (p["mu_d"] - p["mulow_d"])
    den = p["r"] + p["mubar_u"] + p["mulow_d"]
    p["vlow_u"] = p["R"] / p["r"] * (p["r"] + p["mulow_d"]) / den
    p["vlow_d"] = p["R"] / p["r"] * p["mulow_d"] / den
    r, mu_u, mu_d = p["r"], p["mu_u"], p["mu_d"]
    a = np.array([[r + mu_u, -mu_u], [-mu_d, r + mu_d]])
    b = np.array([p["R"] - p["c_u"], -p["c_d"]])
    fb = np.linalg.solve(a, b)
    p["fb_u"], p["fb_d"] = float(fb[0]), float(fb[1])
    b2 = np.array([p["R"], 0.0])
    rv = np.linalg.solve(a, b2)
    p["rev_u"], p["rev_d"] = float(rv[0]), float(rv[1])
    return p


def _banded_solve(n, rows, cols, vals, rhs):
    """Solve sparse banded system (diagonally dominant; no pivoting) given COO entries; rhs may be 2-D."""
    rows = np.asarray(rows, dtype=np.int64)
    cols = np.asarray(cols, dtype=np.int64)
    vals = np.asarray(vals, dtype=float)
    off = cols - rows
    lb = int(max(0, -off.min()))
    ub = int(max(0, off.max()))
    w = lb + ub + 1
    band = np.zeros((n + lb + 1, w + lb))
    np.add.at(band, (rows, off + lb), vals)
    B = np.array(rhs, dtype=float).reshape(n, -1).copy()
    B = np.vstack([B, np.zeros((lb + 1, B.shape[1]))])
    ms = np.arange(1, lb + 1)
    idx = (lb - ms)[:, None] + np.arange(ub + 1)[None, :]
    for k in range(n):
        piv = band[k, lb]
        if lb == 0:
            continue
        rr = k + ms
        f = band[rr, lb - ms] / piv
        band[rr[:, None], idx] -= f[:, None] * band[k, lb:lb + ub + 1][None, :]
        B[rr] -= f[:, None] * B[k][None, :]
    X = np.zeros((n, B.shape[1]))
    for k in range(n - 1, -1, -1):
        hi = min(n, k + ub + 1)
        s = B[k] - band[k, lb + 1:lb + (hi - k)] @ X[k + 1:hi]
        X[k] = s / band[k, lb]
    return X


def _evaluate_dynamic(p, k, A, lstar):
    """Principal (F) and agent (V) values of the minimal-incentive drifting-W contract on its grid."""
    r, R = p["r"], p["R"]
    mu_u, mu_d = p["mu_u"], p["mu_d"]
    bu, bd = p["beta_u"], p["beta_d"]
    delta = min(bu, bd) / k
    Ju = int(math.ceil(bu / delta - 1e-9))
    Jd = int(math.ceil(bd / delta - 1e-9))
    M = int(math.ceil(A / delta))
    Md = M - Ju
    if Md < max(2, lstar + 1) or Ju < 1 or Jd < 1:
        return None
    Ku = mu_u * Ju * delta
    Kd = mu_d * Jd * delta
    if Kd / r <= M * delta * 1.0001:
        return None
    jlow = Ju - Jd
    pos_d = 2 * np.arange(Md + 1)
    pos_u_full = 2 * np.arange(M + 1) + 1
    allpos = np.concatenate([pos_d, pos_u_full[Ju:]])
    order = np.argsort(allpos)
    n = allpos.size
    rank = np.empty(n, dtype=np.int64)
    rank[order] = np.arange(n)
    D = lambda i: rank[i]
    U = lambda i: rank[Md + 1 + (i - Ju)]
    rows, cols, vals = [], [], []
    rhsF = np.zeros(n)
    rhsV = np.zeros(n)
    W = delta * np.arange(M + 1)
    # --- down state ---
    rows.append(D(0)); cols.append(D(0)); vals.append(1.0); rhsF[D(0)] = p["vlow_d"]; rhsV[D(0)] = 0.0
    lam = r + mu_d
    for i in range(1, Md + 1):
        if i <= jlow:
            a_, K_ = r + mu_d, mu_d * Ju * delta
            l0 = l1 = Ju
        else:
            a_, K_ = r, Kd
            l0, l1 = i + Jd, i - 1 + Jd
        tau = math.log((K_ / a_ - W[i - 1]) / (K_ / a_ - W[i])) / a_
        E = math.exp(-lam * tau)
        I0 = -math.expm1(-lam * tau) / lam
        x = lam * tau
        I1 = (I0 - tau * E) / (lam * tau) if x > 1e-8 else tau / 2.0
        ri = D(i)
        rows += [ri, ri]; cols += [ri, D(i - 1)]; vals += [1.0, -E]

        def addu(j, wgt, ri=ri):
            if j > M:
                rows.append(ri); cols.append(U(M)); vals.append(-wgt)
                return wgt * (j - M) * delta
            rows.append(ri); cols.append(U(j)); vals.append(-wgt)
            return 0.0
        lumpF = addu(l0, mu_d * (I0 - I1)) + addu(l1, mu_d * I1)
        rhsF[ri] = -p["c_d"] * I0 - lumpF
        rhsV[ri] = lumpF
    # --- up state ---
    lamu = r + mu_u

    def addG(ri, i, wgt):
        j = i - Ju
        if lstar > 0 and j < lstar:
            s = j / lstar
            if s > 0:
                rows.append(ri); cols.append(D(lstar)); vals.append(-wgt * s)
            return wgt * (1 - s) * p["vlow_d"], 0.0
        rows.append(ri); cols.append(D(j)); vals.append(-wgt)
        return 0.0, 0.0
    for i in range(Ju, M):
        tau = math.log((W[i + 1] + Ku / r) / (W[i] + Ku / r)) / r
        E = math.exp(-lamu * tau)
        I0 = -math.expm1(-lamu * tau) / lamu
        x = lamu * tau
        I1 = (I0 - tau * E) / (lamu * tau) if x > 1e-8 else tau / 2.0
        ri = U(i)
        rows += [ri, ri]; cols += [ri, U(i + 1)]; vals += [1.0, -E]
        cF0, _ = addG(ri, i, mu_u * (I0 - I1))
        cF1, _ = addG(ri, i + 1, mu_u * I1)
        rhsF[ri] = (R - p["c_u"]) * I0 + cF0 + cF1
        rhsV[ri] = 0.0
    ri = U(M)
    ell = r * W[M] + Ku
    rows.append(ri); cols.append(ri); vals.append(lamu)
    cF, _ = addG(ri, M, mu_u)
    rhsF[ri] = R - p["c_u"] - ell + cF
    rhsV[ri] = ell
    X = _banded_solve(n, rows, cols, vals, np.stack([rhsF, rhsV], axis=1))
    Fd = X[[D(i) for i in range(Md + 1)], 0]
    Vd = X[[D(i) for i in range(Md + 1)], 1]
    Fu = X[[U(i) for i in range(Ju, M + 1)], 0]
    Vu = X[[U(i) for i in range(Ju, M + 1)], 1]
    return dict(delta=delta, Ju=Ju, Jd=Jd, M=M, Md=Md, W=W, Fd=Fd, Vd=Vd, Fu=Fu, Vu=Vu, lstar=lstar, A=M * delta)


INSTANCE_SHA256 = "139d092627a9700f22d108cdf0a7c9c518ab07f079c25eb69c33b6c97b2fa14d"


def _baselines(p):
    out = {"immediate_termination": {"u": p["vlow_u"], "d": p["vlow_d"]}}
    if p["beta_u"] >= 0 and p["beta_d"] >= 0:
        dlt = max(p["beta_u"], p["beta_d"])
        wd = p["mu_d"] * dlt / p["r"]
        wu = wd + dlt
        out["stationary_markov"] = {"u": p["fb_u"] - wu, "d": p["fb_d"] - wd, "W_u": wu, "W_d": wd, "delta": dlt}
    return out


def _dyn_summary(p, res):
    Ju, Md = res["Ju"], res["Md"]
    W = res["W"]
    iu = int(np.argmax(res["Fu"]))
    idd = int(np.argmax(res["Fd"]))
    return dict(Uu=float(res["Fu"][iu]), Ud=float(res["Fd"][idd]), iu=Ju + iu, id=idd,
                W0u=float(W[Ju + iu]), W0d=float(W[idd]),
                pk_err=float(max(np.abs(res["Vu"] - W[Ju:]).max(), np.abs(res["Vd"] - W[:Md + 1]).max())))


def _eval_at(p, k, A, lstar, iu, idd):
    res = _evaluate_dynamic(p, k, A, lstar)
    return res, float(res["Fu"][iu - res["Ju"]]), float(res["Fd"][idd])


def solve_algorithm(data, remaining=None):
    if remaining is None:
        remaining = lambda: 120.0
    p = _params(data)
    base = _baselines(p)
    best_dyn = None
    if min(p["beta_u"], p["beta_d"]) > 0:
        Kd = p["mu_d"] * p["beta_d"]
        A0 = min(0.45 * Kd / p["r"], 2000.0 * max(p["beta_u"], p["beta_d"]))
        res = _evaluate_dynamic(p, 2, A0, 0)
        if res is not None:
            s = _dyn_summary(p, res)
            A = min(A0, max(3.0 * max(s["W0u"], s["W0d"]), 200.0 * max(p["beta_u"], p["beta_d"])))
            best_l, best_v = 0, -1e300
            for ls in (0, 2, 8):
                r2 = _evaluate_dynamic(p, 2, A, ls)
                if r2 is None:
                    continue
                s2 = _dyn_summary(p, r2)
                if s2["Uu"] + s2["Ud"] > best_v + 1e-12:
                    best_v, best_l = s2["Uu"] + s2["Ud"], ls
            k = 2
            while True:
                before = remaining()
                r3 = _evaluate_dynamic(p, k, A, best_l * k // 2)
                el = max(0.0, before - remaining())
                if r3 is None:
                    break
                s3 = _dyn_summary(p, r3)
                best_dyn = (k, A, best_l * k // 2, r3, s3)
                if k >= 32 or remaining() < 8.0 * el + 10.0:
                    break
                k *= 2
    cands = {}
    cands["immediate_termination"] = (base["immediate_termination"]["u"], base["immediate_termination"]["d"])
    if "stationary_markov" in base:
        cands["stationary_markov"] = (base["stationary_markov"]["u"], base["stationary_markov"]["d"])
    if best_dyn is not None:
        cands["drifting_promise"] = (best_dyn[4]["Uu"], best_dyn[4]["Ud"])
    choice = {}
    for th, j in (("u", 0), ("d", 1)):
        choice[th] = max(cands, key=lambda c: cands[c][j])
    Uu = cands[choice["u"]][0]
    Ud = cands[choice["d"]][1]
    variables = {
        "contract_by_initial_state": choice,
        "beta_u": p["beta_u"], "beta_d": p["beta_d"],
        "vlow_u": p["vlow_u"], "vlow_d": p["vlow_d"],
        "termination_lottery_q": "q_t = 0 at every state change unless stated in lottery rule",
    }
    if "stationary_markov" in base:
        variables["stationary_markov_contract"] = {
            "W_up": base["stationary_markov"]["W_u"], "W_down": base["stationary_markov"]["W_d"],
            "H_on_failure": -base["stationary_markov"]["delta"], "H_on_recovery": base["stationary_markov"]["delta"],
            "payment_rate_up": p["r"] * base["stationary_markov"]["W_u"] + p["mu_u"] * base["stationary_markov"]["delta"],
            "payment_rate_down": 0.0, "q": 0.0, "tau": "infinity"}
    ref = {"profit_initial_up": Uu, "profit_initial_down": Ud,
           "first_best_effort_value_upper_bound": {"u": p["fb_u"], "d": p["fb_d"]},
           "total_revenue_upper_bound_effort": {"u": p["rev_u"], "d": p["rev_d"]},
           "permanent_operation_bound_R_over_r": p["R"] / p["r"],
           "candidates": {c: {"u": v[0], "d": v[1]} for c, v in cands.items()},
           "objective_definition": "sum over observed initial states (up, down) of the principal's expected discounted profit of the contract chosen for that state"}
    if best_dyn is not None:
        k, A, ls, res, s = best_dyn
        d = res["delta"]
        Ju, Jd, M, Md = res["Ju"], res["Jd"], res["M"], res["Md"]
        W = res["W"]
        step = max(1, (M + 1) // 400)
        variables["drifting_promise_contract"] = {
            "state_variable": "promised utility W (pre-change, pre-payment), deterministic between state changes",
            "grid_k": k, "grid_step": d, "J_u": Ju, "J_d": Jd,
            "failure_loss": Ju * d, "recovery_gain_min": Jd * d,
            "cap_A": M * d,
            "initial_promise": {"u": s["W0u"], "d": s["W0d"]},
            "up_state_rule": {
                "drift": "dW/dt = r W + mu_u * failure_loss  (while W < A); at W = A pay ell = r A + mu_u*failure_loss so W stays at A",
                "payment_rate_at_cap": p["r"] * M * d + p["mu_u"] * Ju * d,
                "on_failure": ("W -> W - failure_loss, q = 0" if ls == 0 else
                               "if W - failure_loss >= L*: W -> W - failure_loss, q=0; else q = 1-(W-failure_loss)/L* and continuation lands at L*"),
                "lottery_landing_L_star": ls * d,
                "lump_sum": 0.0},
            "down_state_rule": {
                "H": "H(W) = max(beta_d_grid, failure_loss - W)  (recovery lands at max(W+beta_d, beta_u)); any excess above cap A paid as lump sum",
                "drift": "dW/dt = r W - mu_d * H(W)  (negative)",
                "payments": 0.0, "q": 0.0,
                "termination": "direct termination tau when W reaches 0 while down (agent loses nothing, principal gets vlow_d)"},
            "value_tables_sampled": {
                "W": [float(x) for x in W[::step]],
                "F_up": [float(res["Fu"][i - Ju]) if i >= Ju else None for i in range(0, M + 1, step)],
                "F_down": [float(res["Fd"][i]) if i <= Md else None for i in range(0, M + 1, step)],
                "agent_value_up": [float(res["Vu"][i - Ju]) if i >= Ju else None for i in range(0, M + 1, step)],
                "agent_value_down": [float(res["Vd"][i]) if i <= Md else None for i in range(0, M + 1, step)]},
            "certificates": {
                "max_promise_keeping_error_agent_value_minus_W": s["pk_err"],
                "ic_up_margin": Ju * d - p["beta_u"], "ic_down_margin": Jd * d - p["beta_d"],
                "min_up_promise_minus_beta_u": Ju * d - p["beta_u"],
            },
            "eval_indices": {"k": k, "A": A, "lstar_idx": ls, "iu": s["iu"], "id": s["id"]},
        }
    return {"instance_id": data.get("id"), "instance_sha256": INSTANCE_SHA256, "problem_id": "P0511",
            "objective_value": Uu + Ud, "reference_evaluation": ref, "variables": variables}


def solution_value(data, answer):
    if answer is None:
        return None
    try:
        p = _params(data)
        base = _baselines(p)
        v = answer["variables"]
        ch = v["contract_by_initial_state"]
        tot = 0.0
        dyn_vals = None
        if "drifting_promise" in ch.values():
            e = v["drifting_promise_contract"]["eval_indices"]
            _, fu, fd = _eval_at(p, e["k"], e["A"], e["lstar_idx"], e["iu"], e["id"])
            dyn_vals = {"u": fu, "d": fd}
        for th in ("u", "d"):
            c = ch[th]
            if c == "drifting_promise":
                tot += dyn_vals[th]
            else:
                tot += base[c][th]
        return float(tot)
    except Exception:
        return float(answer.get("objective_value")) if answer.get("objective_value") is not None else None


import math
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

def compute_lower_bound(data, remaining):
    d = data
    result = solve_algorithm(d, remaining)
    v = result['variables']
    r, lu, lu0, ld, ld0, cu, cd, R = [d[j] for j in ('r', 'mu_up', 'mu_up_shirk', 'mu_down', 'mu_down_shirk', 'c_up', 'c_down', 'R')]
    bu, bd = (cu / (lu0 - lu), cd / (ld - ld0))
    assert set(v['contract_by_initial_state'].values()) == {'drifting_promise'}
    p = v['drifting_promise_contract']
    A = p['cap_A']
    w0 = p['initial_promise']
    assert math.isclose(p['failure_loss'], bu) and math.isclose(p['recovery_gain_min'], bd) and (p['up_state_rule']['lottery_landing_L_star'] == 0) and (p['down_state_rule']['q'] == 0) and ('max(beta_d_grid, failure_loss - W)' in p['down_state_rule']['H']) and ('when W reaches 0 while down' in p['down_state_rule']['termination'])
    assert A > bu + bd and all((0 < w <= A for w in w0.values())) and (w0['u'] >= bu) and (r * A < ld * bd)
    gross = np.linalg.solve(np.array([[r + lu, -lu], [-ld, r + ld]]), np.array([R - cu, -cd]))
    outside = np.linalg.solve(np.array([[r + lu0, -lu0], [-ld0, r + ld0]]), np.array([R, 0]))
    assert np.all(gross > outside)
    assert (lu0 - lu) * (gross[0] - gross[1]) > cu and (ld - ld0) * (gross[0] - gross[1]) > cd
    N = round(A / (bd / 8))
    grid = np.linspace(0, A, N + 1)
    grid = np.sort(np.r_[grid, bu, bu - bd])
    grid = grid[np.r_[True, np.diff(grid) > 1e-12]]
    grid[0] = 0.0
    grid[-1] = A
    idbu = int(np.argmin(abs(grid - bu)))
    grid[idbu] = bu
    up = grid[idbu:]
    dn = grid
    gu = [up, dn]
    offset = [0, len(up)]
    size = len(up) + len(dn)
    I = []
    J = []
    X = []
    rhs = np.zeros(size)

    def insert(i, j, z):
        I.append(i)
        J.append(j)
        X.append(z)
    for s, gg in enumerate(gu):
        og = gu[1 - s]
        rate = (lu, ld)[s]
        for i, x in enumerate(gg):
            ix = offset[s] + i
            if s and i == 0:
                insert(ix, ix, 1.0)
                rhs[ix] = 1
                continue
            H = max(bd, bu - x)
            target = x - bu if not s else min(A, x + H)
            dr = r * x + lu * bu if not s else r * x - ld * H
            edge = not s and i == len(gg) - 1
            j = min(len(og) - 2, max(0, int(np.searchsorted(og, target, side='right')) - 1))
            t = np.clip((target - og[j]) / (og[j + 1] - og[j]), 0, 1)
            insert(ix, offset[1 - s] + j, -rate * (1 - t))
            insert(ix, offset[1 - s] + j + 1, -rate * t)
            diag = r + rate
            if not edge:
                nxt = i + (1 if dr > 0 else -1)
                flow = abs(dr / (gg[nxt] - x))
                diag += flow
                insert(ix, offset[s] + nxt, -flow)
            insert(ix, ix, diag)
    V = spsolve(coo_matrix((X, (I, J)), shape=(size, size)).tocsr(), rhs)
    vu = V[:len(up)]
    vd = V[len(up):]
    errs = []
    for s, gg in enumerate(gu):
        w = vu if not s else vd
        og = gu[1 - s]
        other = vd if not s else vu
        rate = (lu, ld)[s]
        pts = np.unique(np.clip(np.r_[gg, og + bu] if not s else np.r_[gg, og - bd, bu - bd, A - bd], gg[0], gg[-1]))
        pts = pts[np.r_[True, np.diff(pts) > 1e-13]]
        mid = (pts[1:] + pts[:-1]) / 2
        idx = np.searchsorted(gg, mid) - 1
        slope = np.diff(w)[idx] / np.diff(gg)[idx]
        for x in (pts[:-1], pts[1:]):
            P = np.interp(x, gg, w)
            H = np.maximum(bd, bu - x)
            q = x - bu if not s else np.minimum(A, x + H)
            dr = r * x + lu * bu if not s else r * x - ld * H
            res = r * P - dr * slope - rate * (np.interp(q, og, other) - P)
            errs.extend((res.min(), res.max()))
        if not s:
            errs.append(r * w[-1] - rate * (np.interp(A - bu, og, other) - w[-1]))
    prof = {}
    allow = 1e-05
    low, hi = (min(0, min(errs)) / r - allow, max(0, max(errs)) / r + allow)
    for s, tag in enumerate(('u', 'd')):
        P = np.interp(w0[tag], gu[s], [vu, vd][s])
        l = max(0, P - hi)
        h = min(1, P - low)
        delta = gross[1] - outside[1]
        prof['up' if s == 0 else 'down'] = [float(gross[s] - w0[tag] - h * delta - allow), float(gross[s] - w0[tag] - l * delta + allow)]
    return {tag: interval[0] for tag, interval in prof.items()}
