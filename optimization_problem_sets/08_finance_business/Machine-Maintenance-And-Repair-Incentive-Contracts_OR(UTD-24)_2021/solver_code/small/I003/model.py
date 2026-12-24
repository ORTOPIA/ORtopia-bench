import math
import numpy as np


def _params(data):
    p = {}
    p["r"] = float(data["r"]); p["R"] = float(data["R"])
    p["mu_u"] = float(data["mu_up"]); p["mu_us"] = float(data["mu_up_shirk"])
    p["mu_d"] = float(data["mu_down"]); p["mu_ds"] = float(data["mu_down_shirk"])
    p["c_u"] = float(data["c_up"]); p["c_d"] = float(data["c_down"])
    r = p["r"]
    p["bu"] = p["c_u"] / (p["mu_us"] - p["mu_u"])
    p["bd"] = p["c_d"] / (p["mu_d"] - p["mu_ds"])
    den = r + p["mu_us"] + p["mu_ds"]
    p["vlow_u"] = p["R"] / r * (r + p["mu_ds"]) / den
    p["vlow_d"] = p["R"] / r * p["mu_ds"] / den
    fu = p["R"] - p["c_u"]; fd = -p["c_d"]
    M = np.array([[r + p["mu_u"], -p["mu_u"]], [-p["mu_d"], r + p["mu_d"]]])
    v = np.linalg.solve(M, np.array([fu, fd]))
    p["Veff_u"], p["Veff_d"] = float(v[0]), float(v[1])
    return p


def _grid(p, nmax):
    r = p["r"]; bu = p["bu"]; bd = p["bd"]
    pi_u = p["mu_d"] / (p["mu_u"] + p["mu_d"]); pi_d = 1.0 - pi_u
    sig = math.sqrt(max(pi_u * p["mu_u"] * bu ** 2 + pi_d * p["mu_d"] * bd ** 2, 1e-18))
    k = math.sqrt(2 * r) / sig
    L = max(p["Veff_u"] - p["vlow_u"], p["Veff_d"] - p["vlow_d"], 1e-9)
    Wt = (math.log(max(L * k, math.e)) + 10.0) / k + 3 * max(bu, bd)
    if bu > 0:
        m_u = max(1, int(math.ceil(bu * nmax / Wt)))
        h = bu / m_u
        if Wt / h > 1.3 * nmax:
            h = Wt / nmax
    else:
        h = Wt / nmax
    n = max(4, int(math.ceil(Wt / h)))
    return h, n


def _solve_values(p, h, n):
    r = p["r"]; bu = p["bu"]; bd = p["bd"]
    mu_u = p["mu_u"]; mu_d = p["mu_d"]
    D = n + 1; N = 2 * D
    A = np.zeros((N, N)); b = np.zeros(N)
    w = np.arange(n + 1) * h
    Wbar = n * h

    def add_interp(row, base, x, rate):
        pos = x / h
        if pos >= n:
            A[row, base + n] -= rate; return
        if pos <= 0:
            A[row, base] -= rate; return
        j = int(math.floor(pos + 1e-9)); fr = pos - j
        if fr < 1e-9:
            A[row, base + j] -= rate; return
        if fr > 1 - 1e-9:
            A[row, base + j + 1] -= rate; return
        A[row, base + j] -= rate * (1 - fr)
        A[row, base + j + 1] -= rate * fr

    for i in range(n + 1):
        # up state
        row = i; tot = 0.0
        if i < n:
            a = (r * w[i] + mu_u * bu) / h
            A[row, i + 1] -= a; tot += a
        add_interp(row, D, w[i] - bu, mu_u); tot += mu_u
        A[row, row] += r + tot; b[row] = p["R"] - p["c_u"]
        # down state
        row = D + i
        if i == 0:
            A[row, row] = 1.0; b[row] = p["vlow_d"]; continue
        H = max(bd, bu - w[i]); x = min(w[i] + H, Wbar)
        add_interp(row, 0, x, mu_d); tot = mu_d
        drift = r * w[i] - mu_d * H
        if drift < 0:
            a = -drift / h; A[row, row - 1] -= a; tot += a
        elif drift > 0 and i < n:
            a = drift / h; A[row, row + 1] -= a; tot += a
        A[row, row] += r + tot; b[row] = -p["c_d"]
    S = np.linalg.solve(A, b)
    return w, S[:D], S[D:]


def _evaluate(p, h, n, iu, idn):
    w, Su, Sd = _solve_values(p, h, n)
    Uu = p["vlow_u"] if iu is None else float(Su[iu] - w[iu])
    Ud = float(Sd[idn] - w[idn])
    return Uu, Ud


def solve_algorithm(data, remaining):
    p = _params(data)
    try:
        rem = remaining()
    except Exception:
        rem = 60.0
    nmax = 1500 if rem > 20 else 600
    h, n = _grid(p, nmax)
    w, Su, Sd = _solve_values(p, h, n)
    bu = p["bu"]
    cand = [i for i in range(n + 1) if w[i] >= bu - 1e-12]
    iu = max(cand, key=lambda i: Su[i] - w[i]) if cand else None
    Uu = float(Su[iu] - w[iu]) if iu is not None else -1e300
    if Uu < p["vlow_u"]:
        iu = None; Uu = p["vlow_u"]
    idn = int(np.argmax(Sd - w)); Ud = float(Sd[idn] - w[idn])
    W0u = None if iu is None else float(w[iu])
    W0d = float(w[idn])
    variables = {
        "contract_class": "Markov promised-utility contract in (theta, W)",
        "beta_u": p["bu"], "beta_d": p["bd"],
        "W_cap": float(n * h), "grid_step": float(h), "grid_points": int(n),
        "initial_promise": {"u": W0u, "d": W0d},
        "initial_grid_index": {"u": iu, "d": idn},
        "immediate_termination": {"u": iu is None, "d": idn == 0},
        "up_rule": "H=-beta_u, q=0, dW/dt=rW+mu_u*beta_u, no payment below cap; at cap pay ell=r*W_cap+mu_u*beta_u",
        "down_rule": "H=max(beta_d, beta_u-W_-), q=0, dW/dt=rW-mu_d*H, ell=0 (pay ell=drift only if at cap with positive drift)",
        "lump_payment_rule": "on recovery, if W_-+H>W_cap pay I=W_-+H-W_cap",
        "termination_rule": "tau = first time W reaches 0 while the machine is down (including a failure from W=beta_u); never otherwise; q_t=0 always",
        "continuation_value_after_termination": {"u": p["vlow_u"], "d": p["vlow_d"]},
    }
    evaluation = {
        "profit_up_start": Uu, "profit_down_start": Ud,
        "revenue_upper_bound": p["R"] / p["r"],
        "first_best_effort_value": {"u": p["Veff_u"], "d": p["Veff_d"]},
        "no_agent_value": {"u": p["vlow_u"], "d": p["vlow_d"]},
        "evaluation_method": "upwind finite-difference Markov-chain evaluation of the contract value (U = surplus - W0)",
    }
    return {
        "decisions": {
            "instance_id": data.get("id", "small_03"),
            "objective_value": None,
            "reference_evaluation": evaluation,
            "variables": variables,
        },
        "instance_sha256": "cd26953f97712b57e98f4d4f18916f2b03261b40f499ceaecdafaba1bc5c62ba",
        "problem_id": "P0511",
        "schema_version": "benchmark.template.v1",
    }


def solution_value(data, answer):
    if answer is None:
        return None
    dec = answer.get("decisions", answer)
    v = dec["variables"]
    p = _params(data)
    h = float(v["grid_step"]); n = int(v["grid_points"])
    iu = v["initial_grid_index"]["u"]; idn = int(v["initial_grid_index"]["d"])
    Uu, Ud = _evaluate(p, h, n, iu, idn)
    return Uu + Ud


import math
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

def compute_lower_bound(data, remaining):
    d = data
    result = solve_algorithm(d, remaining)
    v = result['decisions']['variables']
    r, lu, lu0, ld, ld0, cu, cd, R = [d[j] for j in ('r', 'mu_up', 'mu_up_shirk', 'mu_down', 'mu_down_shirk', 'c_up', 'c_down', 'R')]
    bu, bd = (cu / (lu0 - lu), cd / (ld - ld0))
    A = v['W_cap']
    w0 = v['initial_promise']
    assert np.isclose(bu, v['beta_u']) and np.isclose(bd, v['beta_d']) and ('H=-beta_u' in v['up_rule']) and ('H=max(beta_d, beta_u-W_-)' in v['down_rule']) and ('on recovery' in v['lump_payment_rule']) and ('reaches 0' in v['termination_rule'])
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
