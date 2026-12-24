import sys, os, json, time, random, hashlib

def main():
    t0 = time.time()
    inst_path, out_path = sys.argv[1], sys.argv[2]
    try:
        left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
    except Exception:
        left = 600
    budget = max(5.0, min(left * 0.5, left - 60, 900))
    raw = open(inst_path, 'rb').read()
    inst = json.loads(raw)
    K, T = int(inst["K"]), int(inst["T"])
    cap = [int(c) for c in inst["fixed_capacity"]]
    P = [[int(a) for a in row] for row in inst["patients"]]
    n = len(P)
    rc = inst.get("relative_cost", {})
    co = rc.get("scaled_per_slot_overtime", [2, 1])
    ce = rc.get("scaled_capacity", [150, 54])
    R1, R2 = cap

    def evaluate(sol):
        # sol: list of (start, orroom, pacuroom); returns cost or None if infeasible
        occ = [[[0] * K for _ in range(cap[s])] for s in range(2)]
        g = [[0] * cap[s] for s in range(2)]
        for i, (st, r1, r2) in enumerate(sol):
            p1, p2 = P[i]
            if st < 0 or st + p1 + p2 > K: return None
            if not (0 <= r1 < R1 and 0 <= r2 < R2): return None
            for (s, r, a, d) in ((0, r1, st, p1), (1, r2, st + p1, p2)):
                for t in range(a, a + d):
                    if occ[s][r][t]: return None
                    occ[s][r][t] = 1
                g[s][r] = max(g[s][r], a + d)
        cost = sum(ce[s] * cap[s] for s in range(2))
        h = [[max(0, g[s][r] - T) for r in range(cap[s])] for s in range(2)]
        cost += sum(co[s] * sum(h[s]) for s in range(2))
        return cost, g, h

    # ---------- heuristic ----------
    def decode(order):
        # greedy append scheduling: for each patient pick earliest feasible t
        endR1 = [0] * R1; endR2 = [0] * R2
        sol = [None] * n
        for i in order:
            p1, p2 = P[i]
            best = None
            for r2 in range(R2):
                for r1 in range(R1):
                    t = max(endR1[r1], endR2[r2] - p1)
                    if t + p1 + p2 > K: continue
                    # incremental cost
                    inc = co[0] * (max(0, t + p1 - T) - max(0, endR1[r1] - T)) + \
                          co[1] * (max(0, t + p1 + p2 - T) - max(0, endR2[r2] - T))
                    key = (inc, t)
                    if best is None or key < best[0]:
                        best = (key, t, r1, r2)
            if best is None: return None
            _, t, r1, r2 = best
            sol[i] = (t, r1, r2)
            endR1[r1] = t + p1; endR2[r2] = t + p1 + p2
        return sol

    rng = random.Random(1)
    best_sol, best_cost = None, None
    order = sorted(range(n), key=lambda i: P[i][0])
    def try_order(o):
        nonlocal best_sol, best_cost
        s = decode(o)
        if s is None: return None
        e = evaluate(s)
        if e is None: return None
        if best_cost is None or e[0] < best_cost:
            best_cost, best_sol = e[0], s
        return e[0]
    cur = order[:]; cc = try_order(cur) or 10**9
    hend = time.time() + min(20, budget * 0.1)
    while time.time() < hend:
        o = cur[:]
        a, b = rng.randrange(n), rng.randrange(n)
        if rng.random() < 0.5:
            o[a], o[b] = o[b], o[a]
        else:
            x = o.pop(a); o.insert(b, x)
        c = try_order(o)
        if c is not None and (c <= cc or rng.random() < 0.01):
            cur, cc = o, c
    print("heuristic", best_cost, flush=True)

    # ---------- time-indexed MIP (gurobi) ----------
    def color(starts):
        # reverse-time first-fit per stage: room k used by interval ending at e has k < occupancy -> optimal overtime
        res = [[None, None] for _ in range(n)]
        for st in range(2):
            iv = []
            for i in range(n):
                a_ = starts[i] + (0 if st == 0 else P[i][0]); iv.append((a_ + P[i][st], a_, i))
            iv.sort(key=lambda x: (-x[0], -x[1]))
            free_at = [10**9] * cap[st]  # earliest start (in forward time) of assigned intervals in room
            for e, a_, i in iv:
                k = None
                for r in range(cap[st]):
                    if free_at[r] >= e:
                        k = r; break
                if k is None: return None
                free_at[k] = a_; res[i][st] = k
        return [(starts[i], res[i][0], res[i][1]) for i in range(n)]
    try:
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
        from scipy.sparse import coo_matrix
        idx = {}
        for i in range(n):
            for t in range(0, K - P[i][0] - P[i][1] + 1):
                idx[i, t] = len(idx)
        nx = len(idx)
        nidx = {}
        for st in range(2):
            for t in range(T, K):
                nidx[st, t] = nx + len(nidx)
        N = nx + len(nidx)
        rows, cols, vals, lo, hi = [], [], [], [], []
        r = 0
        for i in range(n):
            for t in range(0, K - P[i][0] - P[i][1] + 1):
                rows.append(r); cols.append(idx[i, t]); vals.append(1)
            lo.append(1); hi.append(1); r += 1
        for st in range(2):
            for t in range(K):
                for i in range(n):
                    off = 0 if st == 0 else P[i][0]
                    for tt in range(t - off - P[i][st] + 1, t - off + 1):
                        if (i, tt) in idx:
                            rows.append(r); cols.append(idx[i, tt]); vals.append(1)
                if t >= T:
                    rows.append(r); cols.append(nidx[st, t]); vals.append(-1)
                    lo.append(-np.inf); hi.append(0)
                else:
                    lo.append(-np.inf); hi.append(cap[st])
                r += 1
            for t in range(T, K - 1):
                rows += [r, r]; cols += [nidx[st, t], nidx[st, t + 1]]; vals += [1, -1]
                lo.append(0); hi.append(np.inf); r += 1
        A = coo_matrix((vals, (rows, cols)), shape=(r, N)).tocsr()
        c = np.zeros(N)
        for (st, t), j in nidx.items(): c[j] = co[st]
        ub = np.ones(N)
        for (st, t), j in nidx.items(): ub[j] = cap[st]
        # incumbent cutoff: objective <= best - 1 (integer costs)
        cons = [LinearConstraint(A, lo, hi)]
        rem = budget - (time.time() - t0)
        res = milp(c, constraints=cons, integrality=np.ones(N), bounds=Bounds(np.zeros(N), ub),
                   options={"time_limit": max(1.0, rem), "disp": True})
        print("milp status", res.status, res.message, flush=True)
        if res.x is not None:
            xs = res.x
            starts = []
            for i in range(n):
                starts.append(max((t for t in range(0, K - P[i][0] - P[i][1] + 1)), key=lambda t: xs[idx[i, t]]))
            sol = color(starts)
            e = evaluate(sol) if sol is not None else None
            if e is not None and (best_cost is None or e[0] <= best_cost):
                best_cost, best_sol = e[0], sol
            print("mip", e[0] if e else None, "bound", getattr(res, "mip_dual_bound", None), flush=True)
    except Exception as ex:
        print("milp failed:", ex, flush=True)

    cost, g, h = evaluate(best_sol)
    patients = []
    for i, (st, r1, r2) in enumerate(best_sol):
        patients.append({
            "patient": i,
            "case_key": inst.get("case_keys", [None] * n)[i] if i < len(inst.get("case_keys", [])) else None,
            "starts": [st, st + P[i][0]],
            "assignment": [r1, r2],
            "completion": [st + P[i][0], st + P[i][0] + P[i][1]],
            "durations": P[i],
        })
    out = {
        "problem_id": inst.get("problem_id"),
        "instance_sha256": hashlib.sha256(raw).hexdigest(),
        "decisions": {
            "time_unit_minutes": inst.get("time_unit_minutes"),
            "index_base": 0,
            "stages": inst.get("stages"),
            "starts": [[p["starts"][0], p["starts"][1]] for p in patients],
            "assignment": [[p["assignment"][0], p["assignment"][1]] for p in patients],
            "patients": patients,
            "capacity_used": cap,
            "room_end_of_use": g,
            "overtime_slots": h,
            "overtime_minutes": [[x * inst.get("time_unit_minutes", 1) for x in hs] for hs in h],
        },
        "objective": cost,
        "objective_units": "scaled integer cost (relative_cost.integer_objective_scale)",
        "objective_unscaled": cost / rc.get("integer_objective_scale", 1),
    }
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)
    print("final", cost, "time", time.time() - t0)

main()
