import sys, os, json, time, hashlib, itertools
from fractions import Fraction
import numpy as np
import scipy.sparse as sp

T0 = time.time()
try:
    SECS = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
except Exception:
    SECS = 600


def main():
    inst_path, out_path = sys.argv[1], sys.argv[2]
    raw = open(inst_path, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    d = json.loads(raw)
    areas = d["areas"]
    n = len(areas) - 1
    K = int(d["vehicles"]); T = int(d["periods"])
    D = np.array(d["demand"], dtype=float)  # [w][t][i]
    W = D.shape[0]
    prob_s = d.get("probability")
    if isinstance(prob_s, list):
        prob = [float(Fraction(str(x))) for x in prob_s]
    else:
        pr = float(Fraction(str(prob_s))) if prob_s is not None else 1.0 / W
        prob = [pr] * W
    C = float(d["C"]); Q = float(d["Q"]); L = [float(x) for x in d["L"]]
    init = [float(x) for x in d["initial"]]
    u = float(d["production_cost"]); f = float(d["setup_cost"])
    h = [float(x) for x in d["holding"]]
    sig = [float(x) for x in d["shortage"]]
    c = np.array(d["travel"], dtype=float)

    # ---- allowances
    Mp = np.zeros((W, T)); Mq = np.zeros((W, T, n))
    for w in range(W):
        for t in range(T):
            rem = D[w, t:, :].sum(axis=0)
            Mp[w, t] = min(C, rem.sum())
            for i in range(n):
                Mq[w, t, i] = min(L[i + 1], Q, rem[i])

    # ---- TSP on every customer subset (Held-Karp), nodes 1..n
    NS = 1 << n
    INF = float('inf')
    dp = [[INF] * n for _ in range(NS)]
    par = [[-1] * n for _ in range(NS)]
    for i in range(n):
        dp[1 << i][i] = c[0, i + 1]
    for S in range(1, NS):
        for j in range(n):
            if not (S >> j) & 1 or dp[S][j] == INF:
                continue
            for k in range(n):
                if (S >> k) & 1:
                    continue
                S2 = S | (1 << k)
                v = dp[S][j] + c[j + 1, k + 1]
                if v < dp[S2][k] - 1e-9:
                    dp[S2][k] = v; par[S2][k] = j
    tsp_cost = [0.0] * NS; tsp_tour = [None] * NS
    for S in range(1, NS):
        best = INF; bj = -1
        for j in range(n):
            if (S >> j) & 1 and dp[S][j] + c[j + 1, 0] < best:
                best = dp[S][j] + c[j + 1, 0]; bj = j
        tour = []; cur = S; j = bj
        while j != -1:
            tour.append(j + 1); pj = par[cur][j]; cur ^= (1 << j); j = pj
        tour.reverse()
        tsp_cost[S] = best; tsp_tour[S] = tour
    subsets = list(range(1, NS))
    nS = len(subsets)

    # ---- variable indexing
    idx = 0
    def alloc(k):
        nonlocal idx
        s = idx; idx += k; return s
    oy = alloc(T)
    ow = alloc(nS * K * T)
    def iw(s, k, t): return ow + (t * K + k) * nS + s
    op = alloc(W * T)
    def ip(w, t): return op + w * T + t
    oq = alloc(W * T * K * n)
    def iq(w, t, k, i): return oq + ((w * T + t) * K + k) * n + i
    oI = alloc(W * T * n)
    def iI(w, t, i): return oI + (w * T + t) * n + i
    NV = idx
    lb = np.zeros(NV); ub = np.full(NV, np.inf); integ = np.zeros(NV)
    ub[oy:oy + T] = 1; integ[oy:oy + T] = 1
    ub[ow:ow + nS * K * T] = 1; integ[ow:ow + nS * K * T] = 1
    for w in range(W):
        for t in range(T):
            ub[ip(w, t)] = Mp[w, t]
            for k in range(K):
                for i in range(n):
                    ub[iq(w, t, k, i)] = Mq[w, t, i]
            for i in range(n):
                ub[iI(w, t, i)] = max(0.0, L[i + 1] - D[w, t, i])
    obj = np.zeros(NV); const = 0.0
    obj[oy:oy + T] = f
    for t in range(T):
        for k in range(K):
            for s, S in enumerate(subsets):
                obj[iw(s, k, t)] = tsp_cost[S]
    for w in range(W):
        pw = prob[w]
        for t in range(T):
            obj[ip(w, t)] += pw * u
            # factory holding: h0 * (init0 + sum_{s<=t}(p_s - sum q_s))
            const += pw * h[0] * init[0]
            for s_ in range(t + 1):
                obj[ip(w, s_)] += pw * h[0]
                for k in range(K):
                    for i in range(n):
                        obj[iq(w, s_, k, i)] -= pw * h[0]
            for i in range(n):
                obj[iI(w, t, i)] += pw * h[i + 1]
                # shortage sig*(d + I_t - I_{t-1} - sum_k q)
                const += pw * sig[i] * D[w, t, i]
                obj[iI(w, t, i)] += pw * sig[i]
                if t > 0:
                    obj[iI(w, t - 1, i)] -= pw * sig[i]
                else:
                    const -= pw * sig[i] * init[i + 1]
                for k in range(K):
                    obj[iq(w, t, k, i)] -= pw * sig[i]

    rows = []; cols = []; vals = []; rlo = []; rhi = []
    r = [0]
    def addrow(entries, lo, hi):
        for j, v in entries:
            rows.append(r[0]); cols.append(j); vals.append(v)
        rlo.append(lo); rhi.append(hi); r[0] += 1
    # first stage
    for t in range(T):
        for k in range(K):
            addrow([(iw(s, k, t), 1.0) for s in range(nS)], -np.inf, 1.0)
        for i in range(n):
            addrow([(iw(s, k, t), 1.0) for k in range(K) for s, S in enumerate(subsets) if (S >> i) & 1], -np.inf, 1.0)
        # symmetry: vehicle k (k>=1) with min customer i requires vehicle k-1 has min customer < i
        for k in range(1, K):
            for i in range(n):
                ent = [(iw(s, k, t), 1.0) for s, S in enumerate(subsets) if (S & -S) == (1 << i)]
                ent += [(iw(s, k - 1, t), -1.0) for s, S in enumerate(subsets) if (S & -S) < (1 << i)]
                addrow(ent, -np.inf, 0.0)
    for w in range(W):
        for t in range(T):
            ent = []
            for s_ in range(t + 1):
                ent.append((ip(w, s_), 1.0))
                for k in range(K):
                    for i in range(n):
                        ent.append((iq(w, s_, k, i), -1.0))
            addrow(ent, -init[0], L[0] - init[0])
            for i in range(n):
                ent = [(iI(w, t, i), 1.0)] + [(iq(w, t, k, i), -1.0) for k in range(K)]
                rhs = -D[w, t, i]
                if t > 0:
                    ent.append((iI(w, t - 1, i), -1.0))
                else:
                    rhs += init[i + 1]
                addrow(ent, rhs, np.inf)
            addrow([(ip(w, t), 1.0), (oy + t, -Mp[w, t])], -np.inf, 0.0)
            for k in range(K):
                ent = [(iq(w, t, k, i), 1.0) for i in range(n)] + [(iw(s, k, t), -Q) for s in range(nS)]
                addrow(ent, -np.inf, 0.0)
                for i in range(n):
                    if Mq[w, t, i] <= 0:
                        continue
                    ent = [(iq(w, t, k, i), 1.0)] + [(iw(s, k, t), -Mq[w, t, i]) for s, S in enumerate(subsets) if (S >> i) & 1]
                    addrow(ent, -np.inf, 0.0)
    NR = r[0]
    A = sp.csr_matrix((vals, (rows, cols)), shape=(NR, NV))
    rlo = np.array(rlo); rhi = np.array(rhi)
    print("vars", NV, "rows", NR, flush=True)

    budget = max(10.0, SECS - (time.time() - T0) - 90)
    xsol = None
    try:
        import gurobipy as gp
        from gurobipy import GRB
        m = gp.Model(); m.Params.OutputFlag = 1; m.Params.Threads = 2
        m.Params.TimeLimit = budget; m.Params.MIPGap = 1e-9; m.Params.MIPGapAbs = 1e-6
        vt = np.where(integ > 0, GRB.BINARY, GRB.CONTINUOUS)
        x = m.addMVar(NV, lb=lb, ub=ub, vtype=vt, obj=obj)
        fin_lo = np.isfinite(rlo); fin_hi = np.isfinite(rhi)
        eq = fin_lo & fin_hi
        # two-sided rows -> split
        sel = np.where(fin_hi)[0]
        m.addMConstr(A[sel], x, '<', rhi[sel])
        sel = np.where(fin_lo)[0]
        m.addMConstr(A[sel], x, '>', rlo[sel])
        m.ModelSense = GRB.MINIMIZE
        m.optimize()
        if m.SolCount > 0:
            xsol = np.array(x.X)
            print("gurobi obj", m.ObjVal + const, "bound", m.ObjBound + const, flush=True)
    except Exception as ex:
        print("gurobi failed:", ex, flush=True)
    if xsol is None:
        from scipy.optimize import milp, LinearConstraint, Bounds
        budget = max(10.0, SECS - (time.time() - T0) - 60)
        res = milp(obj, constraints=[LinearConstraint(A, rlo, rhi)], integrality=integ,
                   bounds=Bounds(lb, ub), options={"time_limit": budget, "disp": False, "mip_rel_gap": 1e-9})
        print("scipy", res.status, res.message, flush=True)
        if res.x is not None:
            xsol = res.x
    if xsol is None:
        # trivial fallback: no production, no routes
        xsol = np.zeros(NV)

    # ---- extract first stage
    y = [int(round(xsol[oy + t])) for t in range(T)]
    routes = [[0] * K for _ in range(T)]  # subset mask per (t,k)
    for t in range(T):
        for k in range(K):
            for s, S in enumerate(subsets):
                if xsol[iw(s, k, t)] > 0.5:
                    routes[t][k] = S
        # enforce ordering: sort by lex (vehicle with lowest customer first; empty last)
        masks = sorted(routes[t], key=lambda S: (S == 0, (S & -S) if S else 0))
        routes[t] = masks

    # ---- re-solve second stage exactly per scenario given first stage (LP)
    from scipy.optimize import linprog
    def solve_second(w):
        # vars: p[t], q[t][k][i], I[t][i], I0[t], e[t][i]
        nv = 0; vp = {}; vq = {}; vI = {}; v0 = {}; ve = {}
        for t in range(T):
            vp[t] = nv; nv += 1
            v0[t] = nv; nv += 1
            for i in range(n):
                vI[t, i] = nv; nv += 1
                ve[t, i] = nv; nv += 1
                for k in range(K):
                    vq[t, k, i] = nv; nv += 1
        cc = np.zeros(nv); bnd = [(0, None)] * nv
        Aeq = []; beq = []; Aub = []; bub = []
        for t in range(T):
            cc[vp[t]] = u; cc[v0[t]] = h[0]
            bnd[vp[t]] = (0, Mp[w, t] * y[t]); bnd[v0[t]] = (0, L[0])
            row = np.zeros(nv); row[v0[t]] = 1; row[vp[t]] = -1
            if t > 0: row[v0[t - 1]] = -1
            for k in range(K):
                for i in range(n): row[vq[t, k, i]] = 1
            Aeq.append(row); beq.append(init[0] if t == 0 else 0.0)
            for i in range(n):
                cc[vI[t, i]] = h[i + 1]; cc[ve[t, i]] = sig[i]
                bnd[vI[t, i]] = (0, max(0.0, L[i + 1] - D[w, t, i]))
                row = np.zeros(nv); row[vI[t, i]] = 1; row[ve[t, i]] = -1
                if t > 0: row[vI[t - 1, i]] = -1
                for k in range(K): row[vq[t, k, i]] = -1
                Aeq.append(row); beq.append(-D[w, t, i] + (init[i + 1] if t == 0 else 0.0))
                for k in range(K):
                    vis = (routes[t][k] >> i) & 1
                    bnd[vq[t, k, i]] = (0, Mq[w, t, i] * vis)
            for k in range(K):
                row = np.zeros(nv)
                for i in range(n): row[vq[t, k, i]] = 1
                Aub.append(row); bub.append(Q if routes[t][k] else 0.0)
        res = linprog(cc, A_ub=np.array(Aub), b_ub=bub, A_eq=np.array(Aeq), b_eq=beq, bounds=bnd, method='highs')
        xx = res.x
        out = []
        for t in range(T):
            out.append({
                "p": xx[vp[t]], "I0": xx[v0[t]],
                "I": [xx[vI[t, i]] for i in range(n)],
                "e": [xx[ve[t, i]] for i in range(n)],
                "q": [[xx[vq[t, k, i]] for i in range(n)] for k in range(K)]})
        return out
    sec = [solve_second(w) for w in range(W)]

    def cl(v):
        v = float(v)
        if abs(v) < 1e-7: return 0.0
        rv = round(v)
        if abs(v - rv) < 1e-6: return float(rv)
        return round(v, 6)
    # clean & recompute balances with cleaned numbers
    for w in range(W):
        prevI = init[1:]; prev0 = init[0]
        for t in range(T):
            s = sec[w][t]
            s["p"] = cl(s["p"]); s["q"] = [[cl(v) for v in row] for row in s["q"]]
            s["I"] = [cl(v) for v in s["I"]]
            tot = sum(sum(row) for row in s["q"])
            s["I0"] = cl(prev0 + s["p"] - tot)
            s["e"] = [cl(D[w, t, i] + s["I"][i] - prevI[i] - sum(s["q"][k][i] for k in range(K))) for i in range(n)]
            prevI = s["I"]; prev0 = s["I0"]

    # ---- objective & feasibility check
    travel = 0.0
    plan = []
    for t in range(T):
        vehs = []
        for k in range(K):
            S = routes[t][k]
            if S:
                tour = [0] + tsp_tour[S] + [0]
                travel += tsp_cost[S]
                edges = {}
                for a, b in zip(tour[:-1], tour[1:]):
                    e = (min(a, b), max(a, b)); edges[e] = edges.get(e, 0) + 1
                vehs.append({"vehicle": k + 1, "used": 1,
                             "route": [areas[v] for v in tour], "route_node_indices": tour,
                             "visited_customers": [areas[i + 1] for i in range(n) if (S >> i) & 1],
                             "edges": [{"from": areas[a], "to": areas[b], "count": cnt} for (a, b), cnt in sorted(edges.items())],
                             "travel_cost": tsp_cost[S]})
            else:
                vehs.append({"vehicle": k + 1, "used": 0, "route": [], "route_node_indices": [],
                             "visited_customers": [], "edges": [], "travel_cost": 0})
        plan.append({"week": t + 1, "setup": y[t], "vehicles": vehs})
    exp = 0.0; viol = 0.0
    scen = []
    for w in range(W):
        sc = 0.0; weeks = []
        for t in range(T):
            s = sec[w][t]
            sc += u * s["p"] + h[0] * s["I0"] + sum(h[i + 1] * s["I"][i] + sig[i] * s["e"][i] for i in range(n))
            viol = max(viol, s["p"] - Mp[w, t] * y[t], -s["I0"], s["I0"] - L[0], *[-v for v in s["e"]],
                       *[s["I"][i] + D[w, t, i] - L[i + 1] for i in range(n)],
                       *[sum(s["q"][k]) - (Q if routes[t][k] else 0) for k in range(K)],
                       *[s["q"][k][i] - Mq[w, t, i] * ((routes[t][k] >> i) & 1) for k in range(K) for i in range(n)])
            weeks.append({"week": t + 1, "production": s["p"],
                          "inventory": {areas[0]: s["I0"], **{areas[i + 1]: s["I"][i] for i in range(n)}},
                          "shortage": {areas[i + 1]: s["e"][i] for i in range(n)},
                          "delivered": [{"vehicle": k + 1, "quantities": {areas[i + 1]: s["q"][k][i] for i in range(n)}} for k in range(K)]})
        exp += prob[w] * sc
        scen.append({"scenario": w + 1, "probability": prob[w], "weeks": weeks})
    objective = f * sum(y) + travel + exp
    print("objective", objective, "setup", f * sum(y), "travel", travel, "expected", exp, "maxviol", viol, flush=True)
    out = {"problem_id": d.get("topic", "P0030"), "instance_sha256": sha,
           "decisions": {"plan": plan, "scenarios": scen},
           "objective": objective,
           "objective_breakdown": {"setup": f * sum(y), "travel": travel, "expected_operational": exp},
           "units": d.get("units")}
    with open(out_path, "w") as fh:
        json.dump(out, fh, indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
