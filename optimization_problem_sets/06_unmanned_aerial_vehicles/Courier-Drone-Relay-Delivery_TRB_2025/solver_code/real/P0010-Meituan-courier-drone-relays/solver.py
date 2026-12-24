import sys, os, json, time, itertools, hashlib

def main():
    t0 = time.time()
    inst_path, out_path = sys.argv[1], sys.argv[2]
    try:
        left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
    except Exception:
        left = 600
    deadline = t0 + max(20.0, min(left * 0.8, left - 60))
    raw = open(inst_path, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    d = json.loads(raw)
    n, R, D = d['n'], d['r'], d['d']
    W, L, G, I = d['job'], d['latest'], d['ground'], d['initial']
    LA, FL = d['launch'], d['fly']
    BG, BAT = d['ground_budget'], d['battery']
    REW, cC, cD = d['reward'], d['costC'], d['costD']
    N = 4 * n
    H = max(L) if N else 0
    rel_r = d.get('courier_release', [0] * R)
    rel_d = d.get('drone_release', [0] * D)
    def otype(a): return 0 if a % 4 < 2 else 1   # 0 pickup 1 delivery
    def cand(a): return (a % 4) % 2
    # drone feasibility per (o,p,q,dr)
    def dflight(o, p, q, dr): return LA[dr][2 * o + p] + FL[o][p][q]
    # lower bound on delivery start (for pruning)
    lbdel = [0] * N
    for o in range(n):
        for q in range(2):
            b = 4 * o + 2 + q
            best = None
            for p in range(2):
                a = 4 * o + p
                pc = min(rel_r[r] + I[r][a] for r in range(R)) + W[a]
                for dr in range(D):
                    if dflight(o, p, q, dr) <= BAT:
                        v = max(pc, rel_d[dr] + LA[dr][2 * o + p]) + FL[o][p][q]
                        best = v if best is None else min(best, v)
            lbdel[b] = best  # None -> unusable
    usable = [lbdel[a] is not None if otype(a) == 1 else any(
        lbdel[4 * (a // 4) + 2 + q] is not None and any(dflight(a // 4, cand(a), q, dr) <= BAT for dr in range(D)) for q in range(2))
        for a in range(N)]
    lbst = [0 if otype(a) == 0 else lbdel[a] for a in range(N)]
    maxk = min(n, D)

    # enumerate courier sequences
    opsets = []  # per courier: dict opmask -> list of (cost, seq)
    for r in range(R):
        dct = {}
        dct[0] = [(0, ())]
        def dfs(seq, cost, t, items, orders):
            m = 0
            for x in seq: m |= 1 << x
            dct.setdefault(m, []).append((cost, tuple(seq)))
            a = seq[-1]
            Ga = G[a]
            for b in range(N):
                if not usable[b]: continue
                it = 1 << (2 * (b // 4) + otype(b))
                if items & it: continue
                c = cost + Ga[b] + W[b]
                if c > BG: continue
                tb = max(t + W[a] + Ga[b], lbst[b])
                if tb > L[b]: continue
                ob = 1 << (b // 4)
                no = orders | ob
                if bin(no).count('1') > maxk: continue
                seq.append(b)
                dfs(seq, c, tb, items | it, no)
                seq.pop()
        for a in range(N):
            if not usable[a]: continue
            c = I[r][a] + W[a]
            st = max(rel_r[r] + I[r][a], lbst[a])
            if c <= BG and st <= L[a]:
                dfs([a], c, st, 1 << (2 * (a // 4) + otype(a)), 1 << (a // 4))
        for m in dct:
            dct[m].sort()
        opsets.append(dct)
    print("seq enumeration", [len(x) for x in opsets], time.time() - t0, file=sys.stderr)

    # item masks
    PM = 0; DM = 0
    for o in range(n):
        PM |= 1 << (2 * o); DM |= 1 << (2 * o + 1)
    def info(m):
        items = 0
        for a in range(N):
            if m >> a & 1:
                items |= 1 << (2 * (a // 4) + otype(a))
        return items
    # min drone cost per order for given p,q
    def mindc(o, p, q):
        v = [dflight(o, p, q, dr) for dr in range(D) if dflight(o, p, q, dr) <= BAT]
        return cD * min(v) if v else None

    best = {'val': 0, 'sol': None}

    def write(sol, val):
        routes, flights, times = sol if sol else ([[] for _ in range(R)], [], {})
        served = set(f[0] for f in flights)
        ccost = []
        for r in range(R):
            s = routes[r]
            if not s: ccost.append(0); continue
            c = I[r][s[0]] + sum(W[x] for x in s) + sum(G[s[i]][s[i + 1]] for i in range(len(s) - 1))
            ccost.append(c)
        dcost = [0] * D
        for f in flights:
            dcost[f[3]] = dflight(f[0], f[1], f[2], f[3])
        obj = REW * len(served) - cC * sum(ccost) - cD * sum(dcost)
        out = {
            "problem_id": "P0010",
            "instance_sha256": sha,
            "decisions": {
                "ground": routes,
                "flights": flights,
                "unserved_orders": [o for o in range(n) if o not in served],
                "accepted_orders": sorted(served),
                "courier_schedule": [[{"op": a, "order": a // 4,
                                       "kind": "pickup" if otype(a) == 0 else "delivery",
                                       "candidate": cand(a),
                                       "start": times.get(('C', a)),
                                       "finish": times.get(('C', a), 0) + W[a],
                                       "latest_departure": L[a]} for a in routes[r]] for r in range(R)],
                "drone_schedule": [{"order": f[0], "pickup_candidate": f[1], "delivery_candidate": f[2],
                                    "drone": f[3],
                                    "station_departure": times.get(('DP', f[0])),
                                    "station_arrival": times.get(('DA', f[0])),
                                    "flight_time": dflight(*f)} for f in flights],
                "courier_travel_totals": ccost,
                "drone_travel_totals": dcost,
                "units": "seconds",
                "op_indexing": "order i: pickup candidates 4i,4i+1; delivery candidates 4i+2,4i+3",
            },
            "objective": obj,
        }
        tmp = out_path + ".tmp"
        with open(tmp, 'w') as f:
            json.dump(out, f, indent=1)
        os.replace(tmp, out_path)
        return obj

    write(None, 0)

    def evaluate(masks):
        # masks: per courier opmask. returns (val, sol) best or None
        ops = []
        for m in masks:
            for a in range(N):
                if m >> a & 1: ops.append(a)
        orders = sorted(set(a // 4 for a in ops))
        pq = {}
        for a in ops:
            o = a // 4
            if otype(a) == 0: pq.setdefault(o, [None, None])[0] = a
            else: pq.setdefault(o, [None, None])[1] = a
        k = len(orders)
        if k > D: return None
        # drone assignments: all injective maps orders->drones feasible
        dopts = []
        for o in orders:
            a, b = pq[o]
            dopts.append([dr for dr in range(D) if dflight(o, cand(a), cand(b), dr) <= BAT])
        assigns = []
        for perm in itertools.permutations(range(D), k):
            ok = True; dc = 0
            for i, o in enumerate(orders):
                if perm[i] not in dopts[i]: ok = False; break
                a, b = pq[o]
                dc += cD * dflight(o, cand(a), cand(b), perm[i])
            if ok: assigns.append((dc, perm))
        if not assigns: return None
        assigns.sort()
        seqlists = [opsets[r][masks[r]] for r in range(R)]
        cands = []
        for combo in itertools.product(*seqlists):
            cc = sum(x[0] for x in combo) * cC
            cands.append((cc, combo))
        cands.sort(key=lambda x: x[0])
        bestv = None
        for cc, combo in cands:
            if bestv is not None and REW * k - cc - assigns[0][0] <= bestv[0]: break
            for dc, perm in assigns:
                v = REW * k - cc - dc
                if bestv is not None and v <= bestv[0]: break
                tm = schedule([x[1] for x in combo], orders, pq, perm)
                if tm is not None:
                    bestv = (v, ([list(x[1]) for x in combo],
                                 [[o, cand(pq[o][0]), cand(pq[o][1]), perm[i]] for i, o in enumerate(orders)], tm))
                    break
        return bestv

    def schedule(seqs, orders, pq, perm):
        # earliest-time propagation over difference constraints
        t = {}
        for r, s in enumerate(seqs):
            for a in s: t[('C', a)] = 0
        for o in orders:
            t[('DP', o)] = 0; t[('DA', o)] = 0
        cons = []  # (u, v, w): t[v] >= t[u] + w ; u None -> constant
        for r, s in enumerate(seqs):
            if s:
                cons.append((None, ('C', s[0]), rel_r[r] + I[r][s[0]]))
                for i in range(len(s) - 1):
                    cons.append((('C', s[i]), ('C', s[i + 1]), W[s[i]] + G[s[i]][s[i + 1]]))
        for i, o in enumerate(orders):
            a, b = pq[o]; dr = perm[i]
            cons.append((('C', a), ('DP', o), W[a]))
            cons.append((None, ('DP', o), rel_d[dr] + LA[dr][2 * o + cand(a)]))
            cons.append((('DP', o), ('DA', o), FL[o][cand(a)][cand(b)]))
            cons.append((('DA', o), ('C', b), 0))
        nv = len(t)
        for it in range(nv + 2):
            ch = False
            for u, v, w in cons:
                val = (0 if u is None else t[u]) + w
                if val > t[v]:
                    t[v] = val; ch = True
            if not ch: break
        else:
            return None
        if ch: return None
        for key, val in t.items():
            if key[0] == 'C':
                if val > L[key[1]]: return None
            elif val > H:
                return None
        return t

    # join
    lists = []
    for r in range(R):
        lst = []
        for m, sl in opsets[r].items():
            lst.append((m, info(m), sl[0][0] * cC))
        lst.sort(key=lambda x: x[2])
        lists.append(lst)
    # index last courier by half-signature
    def halfsig(items):
        full = items & (items >> 1) & PM
        fullboth = full | (full << 1)
        return items & ~fullboth, fullboth
    def orders_of(items):
        return (items | (items >> 1)) & PM
    # minimal drone cost per op-pair for bound
    def dlb(m):
        tot = 0
        pq = {}
        for a in range(N):
            if m >> a & 1:
                pq.setdefault(a // 4, [None, None])[otype(a)] = a
        for o, (a, b) in pq.items():
            if a is not None and b is not None:
                v = mindc(o, cand(a), cand(b))
                if v is None: return None
                tot += v
        return tot
    # generic join for R couriers via recursion over courier index
    # Precompute per courier: entries (m, items, cost)
    triples = []
    cnt = [0]
    def rec(r, items, m_all, chosen, cost):
        if r == R:
            # all orders touched must be complete
            ords = orders_of(items)
            if (items & PM) != ords or ((items >> 1) & PM) != ords: return
            k = bin(ords).count('1')
            if k == 0: return
            dl = dlb(m_all)
            if dl is None: return
            triples.append((REW * k - cost - dl, tuple(chosen)))
            return
        ords = orders_of(items)
        for (m, it, c) in lists[r]:
            if it & items: continue
            ni = items | it
            if bin(orders_of(ni)).count('1') > maxk: continue
            if r == R - 1:
                o2 = orders_of(ni)
                if (ni & PM) != o2 or ((ni >> 1) & PM) != o2: continue
            chosen.append(m)
            rec(r + 1, ni, m_all | m, chosen, cost + c)
            chosen.pop()
            if time.time() > deadline: return
    # For efficiency on last courier use index lookup
    if R >= 1:
        last = R - 1
        idx = {}
        for (m, it, c) in lists[last]:
            hs, fb = halfsig(it)
            idx.setdefault(hs, []).append((m, it, c))
        def rec2(r, items, m_all, chosen, cost):
            if time.time() > deadline: return
            if r == last:
                ords = orders_of(items)
                # needed half items: complement of incomplete orders
                P = items & PM; Dd = (items >> 1) & PM
                needP = ords & ~P; needD = ords & ~Dd
                need = needP | (needD << 1)
                for (m, it, c) in idx.get(need, ()):
                    hs, fb = halfsig(it)
                    if fb & (items | (items << 1) | (items >> 1)): continue
                    ni = items | it
                    k = bin(orders_of(ni)).count('1')
                    if k == 0 or k > maxk: continue
                    dl = dlb(m_all | m)
                    if dl is None: continue
                    triples.append((REW * k - cost - c - dl, tuple(chosen) + (m,)))
                return
            for (m, it, c) in lists[r]:
                if it & items: continue
                ni = items | it
                if bin(orders_of(ni)).count('1') > maxk: continue
                chosen.append(m)
                rec2(r + 1, ni, m_all | m, chosen, cost + c)
                chosen.pop()
        rec2(0, 0, 0, [], 0)
    print("triples", len(triples), time.time() - t0, file=sys.stderr)
    triples.sort(key=lambda x: -x[0])
    nev = 0
    for ub, masks in triples:
        if ub <= best['val']: break
        if time.time() > deadline: break
        res = evaluate(list(masks))
        nev += 1
        if res is not None and res[0] > best['val']:
            best['val'] = res[0]; best['sol'] = res[1]
            obj = write(res[1], res[0])
            print("improved", res[0], obj, "after", nev, time.time() - t0, file=sys.stderr)
    print("done evals", nev, "best", best['val'], time.time() - t0, file=sys.stderr)

main()
