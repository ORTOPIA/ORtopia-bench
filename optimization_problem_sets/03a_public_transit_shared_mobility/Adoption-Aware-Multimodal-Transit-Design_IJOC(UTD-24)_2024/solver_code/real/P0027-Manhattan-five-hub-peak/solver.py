import sys, os, json, time, hashlib, heapq
from fractions import Fraction

def main():
    t0 = time.time()
    inst_path, out_path = sys.argv[1], sys.argv[2]
    try:
        budget = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
    except Exception:
        budget = 600
    raw = open(inst_path, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    D = json.loads(raw)
    nodes = list(D['nodes']); hubs = list(D['hubs'])
    arcs = D['arcs']
    phi = int(D.get('weighted_fare', 0))
    alpha = Fraction(str(D.get('adoption_ratio', '3/2')))
    tlim = int(D.get('transfer_limit', 2))
    fixed = set()
    for key in ('fixed_links', 'z_fixed', 'Z_fixed', 'mandatory_links'):
        if key in D:
            for k in D[key]:
                fixed.add(k if isinstance(k, str) else "%s-%s" % tuple(k))
    gam = {}; stime = {}; tau = {}; btime = {}; beta = {}
    for k, v in arcs.items():
        i, j = map(int, k.split('-'))
        gam[(i, j)] = int(v['gamma']); stime[(i, j)] = int(v.get('shuttle_time_micro_min', 0))
        if 'tau' in v:
            tau[(i, j)] = int(v['tau']); btime[(i, j)] = int(v.get('bus_time_micro_min', 0))
            beta[(i, j)] = int(v['beta'])
    B = sorted(tau.keys())
    hidx = {h: i for i, h in enumerate(hubs)}
    riders = D['riders']
    P = [Fraction(r['passengers']) for r in riders]

    # enumerate balanced bus designs
    designs = []
    nb = len(B)
    fixmask = 0
    for j, (i, k) in enumerate(B):
        if "%d-%d" % (i, k) in fixed:
            fixmask |= 1 << j
    if nb <= 22:
        for m in range(1 << nb):
            if m & fixmask != fixmask:
                continue
            bal = [0] * len(hubs)
            for j in range(nb):
                if m >> j & 1:
                    a, b = B[j]; bal[hidx[a]] += 1; bal[hidx[b]] -= 1
            if not any(bal):
                designs.append(m)
    else:
        designs = [fixmask]  # fallback (not expected)

    # group riders by OD
    ods = {}
    for ri, r in enumerate(riders):
        ods.setdefault((r['o'], r['d']), []).append(ri)
    origins = sorted(set(o for o, d in ods))

    def thr_ok(ri, T):
        # attractive if path time <= alpha * outside time (minutes)
        sec = riders[ri].get('outside_seconds')
        if sec is None:
            return False
        return Fraction(T, 10**6) <= alpha * Fraction(int(sec), 60)

    canon_cache = {}
    def canon(o, d, S):
        """canonical candidate path for hub-service set S (frozenset of arcs)."""
        key = (o, d, S)
        if key in canon_cache:
            return canon_cache[key]
        res = None
        if not S:
            res = [('S', o, d)]
        else:
            succ = {}; indeg = {}
            okc = True
            for (a, b) in S:
                if a in succ: okc = False
                succ[a] = b; indeg[b] = indeg.get(b, 0) + 1
            if okc and all(v == 1 for v in indeg.values()):
                starts = [a for a in succ if a not in indeg]
                if len(starts) == 1:
                    chain = [starts[0]]
                    while chain[-1] in succ and len(chain) <= len(S) + 1:
                        chain.append(succ[chain[-1]])
                    if len(chain) == len(S) + 1:
                        legs = []
                        if o != chain[0]: legs.append(('S', o, chain[0]))
                        for a, b in zip(chain, chain[1:]): legs.append(('B', a, b))
                        if chain[-1] != d: legs.append(('S', chain[-1], d))
                        seq = [legs[0][1]] + [l[2] for l in legs]
                        if len(set(seq)) == len(seq):
                            res = legs
        if res is not None:
            g = sum(gam[(a, b)] if m == 'S' else tau[(a, b)] for m, a, b in res)
            T = sum(stime[(a, b)] if m == 'S' else btime[(a, b)] for m, a, b in res)
            res = (res, g, T, len(res) - 1 <= tlim)
        canon_cache[key] = res
        return res

    def shortest(m, o):
        adj_cost = {}
        dist = {n: None for n in nodes}
        dist[o] = 0
        pq = [(0, o)]
        done = set()
        while pq:
            dv, u = heapq.heappop(pq)
            if u in done: continue
            done.add(u)
            for v in nodes:
                if v == u: continue
                c = gam[(u, v)]
                j = bidx.get((u, v))
                if j is not None and m >> j & 1:
                    c = min(c, tau[(u, v)])
                nd = dv + c
                if dist[v] is None or nd < dist[v]:
                    dist[v] = nd; heapq.heappush(pq, (nd, v))
        return dist
    bidx = {a: j for j, a in enumerate(B)}

    def all_sp(m, o, d, dist):
        # enumerate all shortest paths (as leg lists) from o to d
        out = []
        def rec(v, tail):
            if len(out) > 50: return
            if v == o:
                out.append(list(reversed(tail))); return
            for u in nodes:
                if u == v or dist[u] is None: continue
                if dist[u] + gam[(u, v)] == dist[v]:
                    rec(u, tail + [('S', u, v)])
                j = bidx.get((u, v))
                if j is not None and m >> j & 1 and dist[u] + tau[(u, v)] == dist[v]:
                    rec(u, tail + [('B', u, v)])
        rec(d, [])
        return out

    def evaluate(m, exact=False, detail=False):
        Fz = Fraction if exact else float
        obj = Fz(0)
        for j in range(nb):
            if m >> j & 1: obj += beta[B[j]]
        det = []
        for o in origins:
            dist = shortest(m, o)
            for (oo, d), rl in ods.items():
                if oo != o: continue
                paths = all_sp(m, o, d, dist)
                g = dist[d]
                opts = []
                for pth in paths:
                    S = frozenset((a, b) for mm, a, b in pth if mm == 'B')
                    opts.append((pth, canon(o, d, S)))
                for ri in rl:
                    p = P[ri] if exact else float(P[ri])
                    r = riders[ri]
                    if r['kind'] == 'core':
                        obj += p * g
                        if detail: det.append((ri, opts[0][0], g, None, 0))
                        continue
                    best = None
                    for pth, cn in opts:
                        if cn is not None and cn[3] and thr_ok(ri, cn[2]):
                            c = p * (cn[1] - phi); cand = cn
                        else:
                            c = 0; cand = None
                        if best is None or c < best[0]:
                            best = (c, pth, cand)
                    obj += best[0]
                    if detail: det.append((ri, best[1], g, best[2], best[0]))
        return (obj, det) if detail else obj

    # precompute threshold quick: use float evaluation for all designs
    best_m, best_v = None, None
    deadline = t0 + max(5, min(budget - 60, 3000))
    for m in designs:
        if time.time() > deadline: break
        v = evaluate(m)
        if best_v is None or v < best_v - 1e-6:
            best_v, best_m = v, m
    if best_m is None:
        best_m = fixmask
    obj, det = evaluate(best_m, exact=True, detail=True)

    def legname(l):
        return "%s%d-%d" % l
    open_links = ["%d-%d" % B[j] for j in range(nb) if best_m >> j & 1]
    assign = []
    for ri, pth, g, cand, c in sorted(det):
        r = riders[ri]
        T = sum(stime[(a, b)] if mm == 'S' else btime[(a, b)] for mm, a, b in pth)
        rec = {"rider_index": ri, "kind": r['kind'], "o": r['o'], "d": r['d'],
               "passengers": r['passengers'],
               "path": [legname(l) for l in pth],
               "hub_services_used": [legname(l) for l in pth if l[0] == 'B'],
               "generalized_cost": g,
               "travel_time_micro_min": T,
               "transfers": len(pth) - 1}
        if r['kind'] != 'core':
            rec["outside_seconds"] = r.get('outside_seconds')
            rec["adoption_limit_micro_min"] = str(alpha * Fraction(int(r['outside_seconds']), 60) * 10**6)
            rec["adopts"] = cand is not None
            if cand is not None:
                rec["counted_candidate_path"] = [legname(l) for l in cand[0]]
                rec["counted_path_cost"] = cand[1]
                rec["counted_path_time_micro_min"] = cand[2]
                rec["objective_contribution"] = str(c)
            else:
                rec["objective_contribution"] = "0"
        else:
            rec["objective_contribution"] = str(P[ri] * g)
        assign.append(rec)
    # OD summary
    odsum = {}
    for rec in assign:
        k = "%d-%d" % (rec['o'], rec['d'])
        odsum.setdefault(k, {"path": rec['path'], "generalized_cost": rec['generalized_cost'],
                             "travel_time_micro_min": rec['travel_time_micro_min'],
                             "core_riders": 0, "latent_riders": 0, "latent_adopters": 0})
        if rec['kind'] == 'core': odsum[k]['core_riders'] += 1
        else:
            odsum[k]['latent_riders'] += 1
            if rec['adopts']: odsum[k]['latent_adopters'] += 1
    opening = sum(beta[B[j]] for j in range(nb) if best_m >> j & 1)
    core_cost = sum(Fraction(a['objective_contribution']) for a in assign if a['kind'] == 'core')
    lat_cost = sum(Fraction(a['objective_contribution']) for a in assign if a['kind'] != 'core')
    out = {
        "problem_id": D.get('topic', 'P0027'),
        "instance_sha256": sha,
        "schema_version": "benchmark.template.v1",
        "decisions": {
            "open_bus_links": open_links,
            "od_assignment": odsum,
            "rider_assignment": assign,
        },
        "objective": {
            "value": float(obj), "exact": str(obj),
            "opening_cost": opening, "core_cost": str(core_cost), "latent_cost": str(lat_cost),
            "weighted_fare_phi": phi,
        },
        "units": "costs in instance cost units (gamma/tau/beta); times in micro-minutes; bus time includes wait",
        "model_notes": "Candidate path A^r: direct shuttle, or [shuttle o->h1] + contiguous bus chain + [shuttle hk->d], <= transfer_limit transfers, time <= adoption_ratio * outside time. Riders take generalized-cost shortest paths over all shuttle arcs and open bus arcs; latent marker counted iff the rider's used hub-service set equals an attractive candidate path's set.",
        "designs_evaluated": len(designs),
    }
    with open(out_path, 'w') as f:
        json.dump(out, f, indent=1)
    print("objective", float(obj), "open", open_links, "time", time.time() - t0)

if __name__ == '__main__':
    main()
