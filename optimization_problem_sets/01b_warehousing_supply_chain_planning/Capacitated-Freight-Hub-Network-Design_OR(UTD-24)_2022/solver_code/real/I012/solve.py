"""Two-hub exchange search and optional all-cardinality transport relaxation.

Usage: python solve.py instance.json solution.json [--bound]
The optional bound uses Gurobi. The assignment search uses NumPy.
"""

import json, math, hashlib, sys
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from native_cost import assess


def solve(c, lower=False):
    n = c["n"]
    scale = c["cost_ticks_per_benchmark_unit"]
    assert scale == 5 * 10**12
    W = np.asarray(c["OD"], dtype=np.int64)
    D = np.asarray(c["distance"], dtype=np.int64)
    C = np.array(c["origin_flow_capacity_micro"], dtype=np.int64)
    O = W.sum(axis=1)
    I = W.sum(axis=0)
    flow = O.sum()
    idx = np.arange(n)
    fixed = np.asarray(c["opening_cost_micro"], float) * 5.0e6
    fee = D.astype(float) * (3 * O + 2 * I)[:, None] * 5

    best = math.inf
    seed = None

    def offer(x):
        nonlocal best, seed
        v = assess(c, x)
        if v is not None and v < best:
            best = v
            seed = x

    # Search two-hub starts by local assignment cost. This stage does not
    # restrict the number of hubs in the independent lower-bound model.
    pairs = []
    for i in range(n):
        for j in range(i):
            if C[i] + C[j] >= flow:
                pairs.append(
                    (fixed[i] + fixed[j] + np.minimum(fee[:, i], fee[:, j]).sum(), i, j)
                )
    rng = np.random.default_rng(6301)

    def tariff(q):
        return np.minimum.reduce([(5 - h) * q + 5e6 * b for h, b in enumerate([0, 10, 30, 70])])

    def solve_pair(a, b, x):
        d = D[a, b]
        g = fee[:, a] - fee[:, b]
        # x=1 assigns a, otherwise b. Both open centers self-assign.
        for turn in range(36):
            y = 1 - x
            px = W @ x
            py = O - px
            ix = W.T @ x
            iy = I - ix
            u = x @ py
            v = y @ px
            z = x @ O
            a1 = idx[(x == 1) & (idx != a)]
            a0 = idx[(x == 0) & (idx != b)]
            if not len(a1) or not len(a0):
                break
            i = a1[:, None]
            j = a0[None, :]
            w = np.diag(W)
            rv = -w[i] - w[j] + W[i, j] + W[j, i]
            U = u - py[i] + py[j] + ix[i] - ix[j] + rv
            V = v + px[i] - px[j] - iy[i] + iy[j] + rv
            load = z - O[i] + O[j]
            valid = (load <= C[a]) & (flow - load <= C[b])
            swap = g[j] - g[i] + d * (tariff(U) + tariff(V) - tariff(u) - tariff(v))
            swap[~valid] = math.inf
            direction = 1 - 2 * x
            movez = z + direction * O
            mv = g * direction + d * (
                tariff(u + direction * (py - ix) - w)
                + tariff(v + direction * (iy - px) - w)
                - tariff(u)
                - tariff(v)
            )
            mv[(movez > C[a]) | (flow - movez > C[b])] = math.inf
            mv[a] = mv[b] = math.inf
            if min(swap.min(), mv.min()) >= -100:
                break
            if mv.min() < swap.min():
                x[mv.argmin()] ^= 1
            else:
                t, f = np.unravel_index(swap.argmin(), swap.shape)
                x[a1[t]] = 0
                x[a0[f]] = 1
        offer(np.where(x, a, b).tolist())

    for l, a, b in sorted(pairs):
        if l > best + 1.0e6:
            break
        nearest = (fee[:, a] < fee[:, b]).astype(np.int64)
        nearest[a] = 1
        nearest[b] = 0
        if nearest @ O <= C[a] and flow - nearest @ O <= C[b]:
            solve_pair(a, b, nearest)
        for _ in range(12):
            z = (fee[:, a] - fee[:, b]) / np.maximum(1, O)
            order = np.argsort(z + rng.normal(0, np.std(z) * 0.075, size=n))
            x = np.zeros(n, np.int64)
            x[a] = 1
            have = O[a]
            for i in order:
                if i == a or i == b or have + O[i] > C[a]:
                    continue
                if z[i] > 0 and flow - have <= C[b]:
                    break
                x[i] = 1
                have += O[i]
            if flow - have <= C[b]:
                solve_pair(a, b, x)

    # Full cardinality lower model. For every pair of distinct hubs, the
    # directed interhub volume is a subflow of a cut U -> complement(U).
    # Writing its origin signs as s_i in {-1,1}, the cut value is
    # (sum W + s.(O-I) - s' W s)/4. A scaled eigenvalue bound on the last
    # term gives a global slope minorant on every concave transfer tariff.
    # A shortest-path metric potential for each anchor then prices actual
    # coupling between assignments, without fixing the number of hubs.
    def certified_slope():
        H = W + W.T
        v = O + I
        assert min(v) > 0 and H.min() >= 0
        T = H / np.sqrt(v[:, None].astype(float) * v[None, :])
        lam = math.ceil(max(0.0, -float(np.linalg.eigvalsh(T)[0])) * 1000000) + 3
        # Verify H + lambda diag(v) is positive via a rounded Cholesky factor
        # and a strictly diagonally dominant residual, in integer arithmetic.
        A = H.astype(object) * 1000000 + np.diag(v.astype(object) * lam)
        for sg in (12, 8, 6, 4):
            pad = np.diag(v.astype(object))
            try:
                L = np.linalg.cholesky(np.asarray(A - pad, dtype=float))
            except Exception:
                continue
            K = 10**sg if sg <= 8 else 10**9
            L0 = np.rint(L * K).astype(np.int64).astype(object)
            R = A * K * K - L0 @ L0.T
            if np.all(2 * np.diag(R) > np.abs(R).sum(axis=1)):
                break
        else:
            lam = 1000000  # always valid by weighted diagonal dominance
        upper = (
            int(flow) * (1000000 + lam) + 1000000 * int(np.abs(O - I).sum()) + 3999999
        ) // 4000000
        ratio = min(
            F(m * upper + 5 * e * 1000000, upper) for m, e in zip([5, 4, 3, 2], [0, 10, 30, 70])
        )
        return ratio

    def strengthen():
        import gurobipy as gp

        G = gp.GRB
        ratio = certified_slope()
        A = D.copy()
        assert np.array_equal(A, A.T) and A.min() >= 0 and not np.diag(A).any()
        for k in range(n):
            A = np.minimum(A, A[:, k, None] + A[k, None, :])
        A = A / 1.0e6
        demand = (W + W.T) / 2.0e6
        # q in 10^6 units, distance in 10^6 units; divide by five.
        coeff = math.floor(float(ratio) * 1.0e8) / 5.0e8
        assert F(round(coeff * 5.0e8), 10**8) <= ratio
        opening = fixed / scale
        cost = fee / scale
        M = gp.Model("all-hubs")
        M.Params.Threads = 1
        M.Params.OutputFlag = 0
        M.Params.MIPFocus = 3
        M.Params.MIPGap = 0.0005
        M.Params.Seed = 63
        X = M.addMVar((n, n), vtype=G.BINARY, obj=cost)
        H = M.addMVar(n, vtype=G.BINARY, obj=opening)
        M.addConstr(X.sum(axis=1) == 1)
        M.addConstr(X <= H[None, :])
        M.addConstr(X[np.arange(n), np.arange(n)] == H)
        M.addConstr((O / 1.0e6) @ X <= (C / 1.0e6) * H)
        M.addConstr(H.sum() >= math.ceil(int(flow) / int(C.max())))
        # Split assignment projection: triangle inequalities yield a linear
        # piecewise lower bound for the weighted row transport at each source.
        # No assumption about the number or identities of open hubs enters.
        t = M.addMVar(n, obj=coeff)
        mix = demand - np.diag(demand.sum(axis=1))
        support = []
        seen = set()

        def add(h):
            if h in seen:
                return
            seen.add(h)
            support.append(h)

        for h in sorted(set(seed)):
            add(h)
        for h in np.argsort(cost.sum(axis=0) + opening)[:4]:
            add(int(h))
        while len(support) < min(26, n):
            a = A[:, support].min(axis=1)
            a[support] = -1
            add(int(np.argmax(a)))

        def block(ids):
            if not ids:
                return
            P = M.addMVar((n, len(ids)))
            M.addConstr(P == X @ A[:, ids])
            M.addConstr(t[:, None] >= mix @ P)

        block(support)
        warm = np.zeros((n, n))
        warm[np.arange(n), np.asarray(seed)] = 1
        X.Start = warm
        H.Start = np.diag(warm).copy()
        # Select more supporting directions from the full LP assignment.
        M.update()
        lp = M.relax()
        lp.Params.Method = 1
        lp.optimize()
        if lp.Status == G.OPTIMAL:
            ym = np.array(lp.getAttr("X", lp.getVars()[n * n : n * n + n]))
            previous = len(support)
            for h in np.argsort(-ym)[:15]:
                if ym[h] > 1.0e-5:
                    add(int(h))
            block(support[previous:])
        lp.dispose()
        M.optimize()
        if M.Status != G.OPTIMAL or not math.isfinite(M.ObjBound):
            raise ArithmeticError("The potential MILP did not finish")
        return math.floor(M.ObjBound - 1.0e-3)

    if seed is None:
        raise ValueError("No two-hub assignment")
    if lower:
        bound = strengthen()
        if bound > F(best, scale):
            raise ArithmeticError("Inconsistent bound")
        print(bound)
    hubs = sorted(set(seed))
    from collections import Counter

    tot = Counter()
    fl = Counter()
    for i, row in enumerate(c["OD"]):
        for j, v in enumerate(row):
            if v:
                tot[seed[i], seed[j]] += v
                fl[i, seed[i], seed[j]] += v
    seg = {}
    for a in hubs:
        for b in hubs:
            flow_ab = tot[a, b]
            seg[a, b] = (
                min(
                    ((5 - j) * flow_ab + 5 * 10**6 * z, j)
                    for j, z in enumerate([0, 10, 30, 70])
                    if c["segment_upper_flow_micro"][j] >= flow_ab
                )[1]
                if a != b
                else 0
            )
    return dict(
        assignment=seed,
        hubs=hubs,
        omitted_values=0,
        x_ones=list(enumerate(seed)),
        z_ones=[[i, j, s] for (i, j), s in seg.items() if i != j],
        y_positive_micro=[[i, h, j, seg[h, j], v] for (i, h, j), v in fl.items()],
    )


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes()
    data = json.loads(raw)
    answer = dict(
        problem_id=data["problem_id"],
        instance_id=data["instance_id"],
        instance_sha256=hashlib.sha256(raw).hexdigest(),
        decisions=solve(data, "--bound" in sys.argv[3:]),
    )
    Path(sys.argv[2]).write_text(json.dumps(answer, allow_nan=False), encoding="utf8")
