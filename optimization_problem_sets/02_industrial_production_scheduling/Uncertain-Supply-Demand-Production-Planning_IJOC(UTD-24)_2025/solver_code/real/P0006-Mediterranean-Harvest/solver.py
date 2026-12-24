#!/usr/bin/env python3
"""
Solver for P0006 -- Production and Sales Planning with
Production-Dependent Supply and Demand (empirical crop instance).

Reads instance.json (path in argv[1]) and writes a decision JSON to argv[2].

Decision schema:
  {"decisions": {"plan": [ [code, [ha_region0, ha_region1]] , ... ] },
   "instance_sha256": "<sha256 of instance file>"}

code = interval_index_region0 + 2 * interval_index_region1,
interval_index in {0,1} selecting which of the two area intervals
(defined by the three breakpoints in crop['bounds'][region]) is used.

Model (general statement, mapped to the empirical data):
  p : crop (0..8);  f : facility/region (0=Italy, 1=Spain)
  level l in {0,1} selects interval [bounds[p][f][l], bounds[p][f][l+1]].
  distribution d in {0,1,2,3} encodes level l(p,0,d)=d%2, l(p,1,d)=d//2.
  Choose exactly one d per crop (delta binary, sum=1).
  Production x[p][f] (ha) must lie in the interval implied by the chosen d.
  Scenario s (year, 0..14):
     z = sum_f x[p][f] * kg[p][s][f]   (inventory, kg)
     w + o = z ;  w <= D[p][s] (tonnes->kg = *1000) ; o <= N[p][s]
     credited sales = actual sales iff d selected
     profit contribution = pi[d][s] * (P[p]*w + O[p]*o)
     pi[d][s] = weights[p][d][s] / sum_s weights[p][d][s]
  minus production cost sum_f per_kha[p][f] * x[p][f] / 1000
  facility capacity: sum_p x[p][f] <= B[f]  (and x[p][f] <= b[f])

Solved as MILP through scipy.optimize.milp (HiGHS).
If the MILP is unavailable/fails we fall back to a per-crop independent
optimizer (ignoring the shared facility capacity) plus coordinate refinement.
"""

import json, os, sys, time, hashlib
import numpy as np

try:
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    HAS_MILP = True
except Exception:
    HAS_MILP = False


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for blk in iter(lambda: fh.read(65536), b''):
            h.update(blk)
    return h.hexdigest()


# --------------------------------------------------------------------------
# per-crop evaluator (heuristic baseline)
# --------------------------------------------------------------------------
def crop_profit(bounds, kg, D, N, W, P, O, per_kha, code, x0, x1):
    """Expected profit for one crop with code and areas x0,x1 (ha).
    Returns None if infeasible."""
    l0, l1 = code % 2, code // 2
    if not (bounds[0][l0] - 1e-6 <= x0 <= bounds[0][l0 + 1] + 1e-6):
        return None
    if not (bounds[1][l1] - 1e-6 <= x1 <= bounds[1][l1 + 1] + 1e-6):
        return None
    w = W[code]
    tot = w.sum()
    if tot <= 0:
        return None
    pi = w / tot
    prod_kg = x0 * kg[:, 0] + x1 * kg[:, 1]        # kg per scenario
    Dkg = D * 1000.0                                # tonnes -> kg
    full = np.minimum(prod_kg, Dkg)                 # full-price sales (kg)
    disc = prod_kg - full
    if np.any(disc > N + 1e-9 * np.maximum(1.0, N)):
        return None
    rev = np.sum(pi * (P * full + O * disc)) / 1000.0   # price USD/t, kg/1000=t
    cost = (per_kha[0] * x0 + per_kha[1] * x1) / 1000.0
    return float(rev - cost)


def best_single(bounds, kg, D, N, W, P, O, per_kha):
    best = None
    for code in range(4):
        l0, l1 = code % 2, code // 2
        a0, b0 = bounds[0][l0], bounds[0][l0 + 1]
        a1, b1 = bounds[1][l1], bounds[1][l1 + 1]
        g0 = np.unique(np.concatenate([[a0, b0, 0.5 * (a0 + b0)],
                                       np.linspace(a0, b0, 9)]))
        g1 = np.unique(np.concatenate([[a1, b1, 0.5 * (a1 + b1)],
                                       np.linspace(a1, b1, 9)]))
        for x0 in g0:
            for x1 in g1:
                v = crop_profit(bounds, kg, D, N, W, P, O, per_kha,
                                code, x0, x1)
                if v is not None and (best is None or v > best[0]):
                    best = (v, code, float(x0), float(x1))
    if best is None:
        return None
    # coordinate refinement
    val, code, x0, x1 = best
    l0, l1 = code % 2, code // 2
    a0, b0 = bounds[0][l0], bounds[0][l0 + 1]
    a1, b1 = bounds[1][l1], bounds[1][l1 + 1]
    s0, s1 = 0.5 * (b0 - a0), 0.5 * (b1 - a1)
    for _ in range(120):
        moved = False
        for dx in (s0, -s0, 0.0):
            for dy in (s1, -s1, 0.0):
                if dx == 0.0 and dy == 0.0:
                    continue
                nx = min(max(x0 + dx, a0), b0)
                ny = min(max(x1 + dy, a1), b1)
                v = crop_profit(bounds, kg, D, N, W, P, O, per_kha,
                                code, nx, ny)
                if v is not None and v > val + 1e-6:
                    val, x0, x1 = v, nx, ny
                    moved = True
        if not moved:
            s0 *= 0.5; s1 *= 0.5
            if s0 < 1e-9 and s1 < 1e-9:
                break
    return val, code, x0, x1


# --------------------------------------------------------------------------
# full MILP
# --------------------------------------------------------------------------
def solve_milp(inst, time_limit):
    crops = inst['crops']
    Pn = len(crops)
    B = np.array(inst['B'], dtype=float)
    nS = len(inst['years'])

    cp = []
    for crop in crops:
        bnd = np.array(crop['bounds'], dtype=float)
        kg = np.array(crop['kg'], dtype=float)
        D = np.array(crop['D'], dtype=float) * 1000.0
        N = np.array(crop['N'], dtype=float)
        W = np.array(crop['weights'], dtype=float)
        pk = np.array(crop['per_kha'], dtype=float)
        pi = np.zeros_like(W)
        for d in range(W.shape[0]):
            s = W[d].sum()
            if s > 0:
                pi[d] = W[d] / s
        cp.append(dict(bnd=bnd, kg=kg, D=D, N=N, pi=pi, pk=pk,
                       P=float(crop['P']), O=float(crop['O'])))

    lb, ub, integ = [], [], []
    def add(l, u, it=False):
        lb.append(l); ub.append(u); integ.append(1 if it else 0)
        return len(lb) - 1

    delta = {}
    for p in range(Pn):
        for d in range(4):
            delta[p, d] = add(0.0, 1.0, True)
    yv = {}
    for p in range(Pn):
        for f in range(2):
            for l in range(2):
                yv[p, f, l] = add(0.0, 1.0, True)
    X = {}
    for p in range(Pn):
        for f in range(2):
            for d in range(4):
                X[p, f, d] = add(0.0, float(cp[p]['bnd'][f].max()))
    ws, oo = {}, {}
    for p in range(Pn):
        for d in range(4):
            for s in range(nS):
                ws[p, d, s] = add(0.0, float(cp[p]['D'][s]))
                oo[p, d, s] = add(0.0, float(cp[p]['N'][s]))

    nvar = len(lb)
    c = np.zeros(nvar)
    for p in range(Pn):
        for d in range(4):
            for s in range(nS):
                c[ws[p, d, s]] = -cp[p]['pi'][d, s] * cp[p]['P'] / 1000.0
                c[oo[p, d, s]] = -cp[p]['pi'][d, s] * cp[p]['O'] / 1000.0
        for f in range(2):
            for d in range(4):
                c[X[p, f, d]] = cp[p]['pk'][f] / 1000.0

    rows = []
    def addrow(coefs, lo, hi):
        rows.append((coefs, lo, hi))

    for p in range(Pn):
        addrow({delta[p, d]: 1.0 for d in range(4)}, 1.0, 1.0)
        for f in range(2):
            addrow({yv[p, f, l]: 1.0 for l in range(2)}, 1.0, 1.0)
        for d in range(4):
            l0, l1 = d % 2, d // 2
            addrow({delta[p, d]: 1.0, yv[p, 0, l0]: -1.0}, -np.inf, 0.0)
            addrow({delta[p, d]: 1.0, yv[p, 1, l1]: -1.0}, -np.inf, 0.0)
        for f in range(2):
            for d in range(4):
                lf = (d % 2) if f == 0 else (d // 2)
                a = cp[p]['bnd'][f][lf]
                bb = cp[p]['bnd'][f][lf + 1]
                addrow({X[p, f, d]: 1.0, delta[p, d]: -a}, 0.0, np.inf)
                addrow({X[p, f, d]: 1.0, delta[p, d]: -bb}, -np.inf, 0.0)
        for d in range(4):
            for s in range(nS):
                addrow({ws[p, d, s]: 1.0, oo[p, d, s]: 1.0,
                        X[p, 0, d]: -cp[p]['kg'][s, 0],
                        X[p, 1, d]: -cp[p]['kg'][s, 1]}, 0.0, 0.0)

    for f in range(2):
        addrow({X[p, f, d]: 1.0 for p in range(Pn) for d in range(4)},
               -np.inf, float(B[f]))

    A = lil_matrix((len(rows), nvar), dtype=float)
    lo = np.empty(len(rows)); hi = np.empty(len(rows))
    for i, (coefs, a_, b_) in enumerate(rows):
        for j, v in coefs.items():
            A[i, j] = v
        lo[i] = a_; hi[i] = b_
    A = A.tocoo()

    res = milp(c=c, constraints=LinearConstraint(A, lo, hi),
               integrality=np.array(integ),
               bounds=Bounds(np.array(lb), np.array(ub)),
               options={"time_limit": float(time_limit), "disp": False,
                        "mip_rel_gap": 1e-4})
    if res is None or res.x is None:
        return None
    xs = res.x
    out = []
    for p in range(Pn):
        d = max(range(4), key=lambda k: xs[delta[p, k]])
        x0 = float(sum(xs[X[p, 0, k]] for k in range(4)))
        x1 = float(sum(xs[X[p, 1, k]] for k in range(4)))
        out.append([int(d), [x0, x1]])
    return out


def main():
    t0 = time.time()
    inst_path, out_path = sys.argv[1], sys.argv[2]
    try:
        secs = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    except Exception:
        secs = 3600.0
    budget = max(5.0, secs - 30.0)

    with open(inst_path) as fh:
        inst = json.load(fh)
    crops = inst['crops']

    # --- baseline per-crop optimum (independent) ---
    plan = []
    for crop in crops:
        bnd = np.array(crop['bounds'], dtype=float)
        kg = np.array(crop['kg'], dtype=float)
        D = np.array(crop['D'], dtype=float)
        N = np.array(crop['N'], dtype=float)
        W = np.array(crop['weights'], dtype=float)
        pk = np.array(crop['per_kha'], dtype=float)
        b = best_single(bnd, kg, D, N, W, float(crop['P']),
                        float(crop['O']), pk)
        if b is None:
            plan.append([0, [float(0.5*(bnd[0][0]+bnd[0][1])),
                             float(0.5*(bnd[1][0]+bnd[1][1]))]])
        else:
            _, code, x0, x1 = b
            plan.append([int(code), [float(x0), float(x1)]])

    # --- shared-capacity MILP solution ---
    if HAS_MILP:
        try:
            tl = max(5.0, min(0.8 * budget, 900.0))
            m = solve_milp(inst, tl)
            if m is not None:
                plan = [[int(d), [float(x[0]), float(x[1])]] for d, x in m]
        except Exception:
            pass

    out = {"decisions": {"plan": plan},
           "instance_sha256": sha256_file(inst_path)}
    with open(out_path, "w") as fh:
        json.dump(out, fh, indent=2)
    print("wrote", out_path, "in %.1fs" % (time.time() - t0), file=sys.stderr)


if __name__ == "__main__":
    main()
