import json, sys, os, time
from fractions import Fraction as F

def frac(x):
    return F(str(x)) if not isinstance(x, str) else F(x)

def simulate(inst, deps):
    T = inst['T']; C = inst['C']; tau = frac(inst['tau']); eps = frac(inst['epsilon'])
    off = inst['offset']; dw = inst['dwell']
    probs = [frac(p) for p in inst['probabilities']]
    depset = set(deps)
    res = []
    total = F(0)
    for s, p in enumerate(inst['p']):
        q = 0; samples = []; board = []; leftover = []
        for t in range(1, T + 1):
            q += p[t - 1]
            if t in depset:
                b = min(q, C); q -= b; board.append(b); leftover.append(q)
            samples.append(q)
        ext = sum(p)
        pwt = tau / 2 * ext + tau * sum(samples[:-1]) + eps * samples[-1]
        total += probs[s] * pwt
        res.append(dict(day_type=inst['day_types'][s], boarding=board, departing_load_station1=board,
                        alighting_station2=board, leftover_after_departure=leftover,
                        final_queue=samples[-1], late_transfer_waiting=0,
                        PWT=float(pwt), queue_samples_station1=samples))
    obj = inst['c'] * len(deps) + frac(inst['mu']) * total
    return obj, res

def solve(inst, deadline):
    T = inst['T']; C = inst['C']; tau = float(frac(inst['tau'])); eps = float(frac(inst['epsilon']))
    hmin, hmax = inst['headway']; Kmin, Kmax = inst['K']; c = inst['c']; mu = float(frac(inst['mu']))
    probs = [float(frac(p)) for p in inst['probabilities']]
    P = inst['p']; S = len(P)
    # cumulative arrivals
    cum = [[0] * (T + 1) for _ in range(S)]
    for s in range(S):
        for t in range(1, T + 1):
            cum[s][t] = cum[s][t - 1] + P[s][t - 1]
    ccum = [[0] * (T + 1) for _ in range(S)]  # sum_{u<=t} cum[u]
    for s in range(S):
        for t in range(1, T + 1):
            ccum[s][t] = ccum[s][t - 1] + cum[s][t]
    def seg(a, b, q):
        # departure at a with leftover q (sample at a = q), next departure at b
        # samples a..b-1 charged tau. w_t = q + cum[t]-cum[a]
        cost = 0.0; nq = []
        for s in range(S):
            n = b - a
            ssum = n * (q[s] - cum[s][a]) + (ccum[s][b - 1] - (ccum[s][a - 1] if a >= 1 else 0)) if a >= 1 else \
                   (q[s] * 0 + ccum[s][b - 1])  # a=0: samples 1..b-1, cum[0]=0
            cost += probs[s] * tau * ssum
            Q = q[s] + cum[s][b] - cum[s][a]
            nq.append(max(0, Q - C))
        return mu * cost, tuple(nq)
    def tail(a, q):
        cost = 0.0
        for s in range(S):
            ssum = (T - a) * (q[s] - cum[s][a]) + ccum[s][T - 1] - ccum[s][a - 1]
            wT = q[s] + cum[s][T] - cum[s][a]
            cost += probs[s] * (tau * ssum + eps * wT)
        return mu * cost
    MAXL = 60
    # labels[t] = list of (cost, q, prev_ref)
    layers = []
    cur = {}
    for b in range(hmin, min(hmax, T) + 1):
        co, nq = seg(0, b, (0,) * S)
        cur[b] = [(co + c, nq, None)]
    layers.append(cur)
    best = None
    for k in range(1, Kmax + 1):
        cur = layers[-1]
        if k >= Kmin:
            for a, labs in cur.items():
                for i, (co, q, _) in enumerate(labs):
                    tot = co + tail(a, q)
                    if best is None or tot < best[0]:
                        best = (tot, k, a, i)
        if k == Kmax or time.time() > deadline:
            break
        nxt = {}
        for a, labs in cur.items():
            for i, (co, q, _) in enumerate(labs):
                for b in range(a + hmin, min(a + hmax, T) + 1):
                    sc, nq = seg(a, b, q)
                    nxt.setdefault(b, []).append((co + sc + c, nq, (a, i)))
        # pareto prune
        for b in nxt:
            L = sorted(nxt[b], key=lambda x: (x[0], x[1]))
            kept = []
            for lab in L:
                dom = False
                for kl in kept:
                    if all(kl[1][s] <= lab[1][s] for s in range(S)):
                        dom = True; break
                if not dom:
                    kept.append(lab)
                    if len(kept) >= MAXL: break
            nxt[b] = kept
        layers.append(nxt)
    if best is None:
        return None, None
    tot, k, a, i = best
    deps = []
    layer = k - 1
    while True:
        deps.append(a)
        lab = layers[layer][a][i]
        if lab[2] is None: break
        a, i = lab[2]; layer -= 1
    deps.reverse()
    return deps, tot

def main():
    ip, op = sys.argv[1], sys.argv[2]
    t0 = time.time()
    left = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '600'))
    deadline = t0 + max(5, left * 0.6)
    inst = json.load(open(ip))
    try:
        deps, est = solve(inst, deadline)
    except Exception:
        deps = None
    if deps is None:
        T = inst['T']; h0, h1 = inst['headway']; K0, K1 = inst['K']
        h = max(h0, min(h1, T // K0)); K = min(K1, max(K0, T // h))
        deps = [T - h * (K - 1 - i) for i in range(K)]; est = None
    obj, res = simulate(inst, deps)
    T = inst['T']; h0, h1 = inst['headway']
    assert h0 <= deps[0] <= h1 and deps[-1] <= T
    assert all(h0 <= b - a <= h1 for a, b in zip(deps, deps[1:]))
    assert inst['K'][0] <= len(deps) <= inst['K'][1]
    sol = {
        "problem_id": inst.get('topic', 'P0412'),
        "decisions": {
            "departures": deps,
            "K": len(deps),
            "time_unit": "half-minute steps from 06:00 = 0",
            "departures_with_offset_station2": [d + inst['offset'][1] for d in deps],
            "scenarios": res,
        },
        "objective": float(obj),
        "objective_exact": str(obj),
        "objective_breakdown": {"service_cost": inst['c'] * len(deps),
                                "expected_weighted_waiting": float(obj - inst['c'] * len(deps))},
    }
    try:
        tpl = json.load(open(os.path.join(os.path.dirname(os.path.abspath(ip)), 'solution_template.json')))
        sol["instance_sha256"] = tpl.get("instance_sha256")
        sol["schema_version"] = tpl.get("schema_version")
    except Exception:
        import hashlib
        sol["instance_sha256"] = hashlib.sha256(open(ip, 'rb').read()).hexdigest()
    json.dump(sol, open(op, 'w'), indent=1)
    print("K", len(deps), "obj", float(obj), "dp_est", est, "time", time.time() - t0)

if __name__ == '__main__':
    main()
