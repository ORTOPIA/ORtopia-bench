#!/usr/bin/env python3
import os
import sys
import time
import json
import math
import random
from itertools import combinations

START = time.time()
try:
    SEC_LEFT = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
except Exception:
    SEC_LEFT = 3600.0

os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")


def vec_or_scalar(raw, n):
    if isinstance(raw, (list, tuple)):
        a = [float(x) for x in raw]
        if len(a) < n:
            a += [a[-1] if a else 0.0] * (n - len(a))
        return a[:n]
    return [float(raw)] * n


def main():
    inst_path = sys.argv[1]
    out_path = sys.argv[2]

    with open(inst_path, "r", encoding="utf-8") as fh:
        D = json.load(fh)

    stations = D["stations"]
    operators = D["operators"]
    lines_raw = D["lines"]
    nS = len(stations)
    nL = len(lines_raw)
    nF = len(operators)

    cost_s = vec_or_scalar(D["cost_s"], nS)
    line_cost = vec_or_scalar(D.get("cost_l", 0.0), nL)
    fleet_cost = vec_or_scalar(D.get("cost_f", 0.0), nF)
    cap_s = vec_or_scalar(D["capacity_s"], nS)
    cap_l = vec_or_scalar(D["capacity_l"], nL)
    budget = float(D["budget"])

    max_s = int(D.get("max_s", D.get("maxstops", nS)))
    max_l = int(D.get("max_l", D.get("maxlines", nL)))
    max_f = int(D.get("max_f", D.get("maxfleets", nF)))

    orders = D["orders"]
    P = [int(round(float(o[2]))) for o in orders]
    nK = len(P)

    fleet_of = []
    load = []
    unl = []
    for row in lines_raw:
        f = int(row[0])
        ll = [int(x) for x in row[1] if 0 <= int(x) < nS]
        uu = [int(x) for x in row[2] if 0 <= int(x) < nS]
        ll = list(dict.fromkeys(ll))
        uu = list(dict.fromkeys(uu))
        fleet_of.append(f)
        load.append(ll)
        unl.append(uu)

    load_sets = [set(x) for x in load]
    unl_sets = [set(x) for x in unl]

    raw_paths = []
    for p in D["paths"]:
        raw_paths.append((int(p[0]), int(p[1]), int(p[2]), int(p[3])))

    pk = []
    pl = []
    ps = []
    pt = []
    pcap = []
    urep = []
    seen = set()

    for idx, (k, l, s, t) in enumerate(raw_paths):
        if not (0 <= k < nK and 0 <= l < nL and 0 <= s < nS and 0 <= t < nS):
            continue
        if P[k] <= 0:
            continue
        if s not in load_sets[l] or t not in unl_sets[l]:
            continue
        if s == t:
            continue
        key = (k, l, s, t)
        if key in seen:
            continue
        seen.add(key)

        if max_s < 2 or max_l < 1 or max_f < 1:
            continue
        f = fleet_of[l]
        mincost = line_cost[l] + fleet_cost[f] + cost_s[s] + cost_s[t]
        if mincost > budget + 1e-9:
            continue

        cmin = min(float(P[k]), cap_l[l], cap_s[s], cap_s[t])
        ub_i = int(math.floor(cmin + 1e-9))
        if ub_i <= 0:
            continue

        pk.append(k)
        pl.append(l)
        ps.append(s)
        pt.append(t)
        pcap.append(ub_i)
        urep.append(idx)

    nU = len(pk)

    by_line = [[] for _ in range(nL)]
    by_order = [[] for _ in range(nK)]
    stop_inc = [[] for _ in range(nS)]
    for i in range(nU):
        by_line[pl[i]].append(i)
        by_order[pk[i]].append(i)
        stop_inc[ps[i]].append(i)
        stop_inc[pt[i]].append(i)

    serving = [[] for _ in range(nS)]
    for l in range(nL):
        for s in (load_sets[l] | unl_sets[l]):
            if 0 <= s < nS:
                serving[s].append(l)

    def validate_decisions(X, Y, Z, flow):
        try:
            Xs = set(int(v) for v in X)
            Ys = set(int(v) for v in Y)
            Zs = set(int(v) for v in Z)
        except Exception:
            return False

        if len(Xs) != len(X) or len(Ys) != len(Y) or len(Zs) != len(Z):
            return False
        if any(s < 0 or s >= nS for s in Xs):
            return False
        if any(l < 0 or l >= nL for l in Ys):
            return False
        if any(f < 0 or f >= nF for f in Zs):
            return False

        if len(Xs) > max_s or len(Ys) > max_l or len(Zs) > max_f:
            return False

        totcost = (
            sum(cost_s[s] for s in Xs)
            + sum(line_cost[l] for l in Ys)
            + sum(fleet_cost[f] for f in Zs)
        )
        if totcost > budget + 1e-6:
            return False

        for l in Ys:
            if fleet_of[l] not in Zs:
                return False
            if not any(s in Xs for s in load[l]):
                return False
            if not any(s in Xs for s in unl[l]):
                return False

        for f in Zs:
            if not any(fleet_of[l] == f for l in Ys):
                return False

        for s in Xs:
            if not any(s in load_sets[l] or s in unl_sets[l] for l in Ys):
                return False

        dk = {}
        dl = {}
        ds = {}

        for item in flow:
            if not isinstance(item, (list, tuple)) or len(item) < 2:
                return False
            idx = int(item[0])
            qv = item[1]
            if int(qv) != qv:
                return False
            q = int(qv)
            if q < 0:
                return False
            if q == 0:
                continue
            if idx < 0 or idx >= len(raw_paths):
                return False

            k, l, s, t = raw_paths[idx]
            if not (0 <= k < nK and 0 <= l < nL and 0 <= s < nS and 0 <= t < nS):
                return False
            if l not in Ys or s not in Xs or t not in Xs:
                return False
            if s not in load_sets[l] or t not in unl_sets[l]:
                return False

            dk[k] = dk.get(k, 0) + q
            dl[l] = dl.get(l, 0) + q
            ds[s] = ds.get(s, 0) + q
            ds[t] = ds.get(t, 0) + q

        for k, v in dk.items():
            if v > P[k]:
                return False
        for l, v in dl.items():
            if v > cap_l[l] + 1e-6:
                return False
        for s, v in ds.items():
            if v > cap_s[s] + 1e-6:
                return False

        return True

    def build_decisions(fl):
        items = [(int(i), int(q)) for i, q in fl.items() if int(q) > 0]
        if not items:
            return [], [], [], []

        Ys = sorted({pl[i] for i, q in items})
        Xs = sorted({ps[i] for i, q in items} | {pt[i] for i, q in items})
        Zs = sorted({fleet_of[l] for l in Ys})
        flow = [
            [int(urep[i]), int(q)]
            for i, q in sorted(items, key=lambda z: urep[z[0]])
        ]
        return Xs, Ys, Zs, flow

    def flow_is_feasible(fl):
        ul = [0] * nL
        us = [0] * nS
        uk = [0] * nK

        for i, q in fl.items():
            if q <= 0:
                continue
            if i < 0 or i >= nU:
                return False
            q = int(q)
            k = pk[i]
            l = pl[i]
            s = ps[i]
            t = pt[i]
            uk[k] += q
            ul[l] += q
            us[s] += q
            us[t] += q
            if uk[k] > P[k]:
                return False
            if ul[l] > cap_l[l] + 1e-6:
                return False
            if us[s] > cap_s[s] + 1e-6 or us[t] > cap_s[t] + 1e-6:
                return False
        return True

    def clean_flow(fl):
        raw = []
        for i, q in fl.items():
            ii = int(i)
            qq = int(q)
            if qq > 0 and 0 <= ii < nU:
                raw.append((ii, qq))
        if not raw:
            return {}

        d = {i: q for i, q in raw}
        if flow_is_feasible(d):
            return d

        def attempt(order):
            uk = [0] * nK
            ul = [0] * nL
            us = [0] * nS
            out = {}
            tot = 0

            for i, qq in order:
                k = pk[i]
                l = pl[i]
                s = ps[i]
                t = pt[i]

                ro = P[k] - uk[k]
                if ro <= 0:
                    continue
                rl = int(math.floor(cap_l[l] - ul[l] + 1e-9))
                if rl <= 0:
                    continue
                rs = int(math.floor(cap_s[s] - us[s] + 1e-9))
                if rs <= 0:
                    continue
                rt = int(math.floor(cap_s[t] - us[t] + 1e-9))
                if rt <= 0:
                    continue

                avail = min(qq, ro, rl, rs, rt)
                if s == t:
                    avail = min(avail, rs // 2)
                if avail <= 0:
                    continue

                out[i] = out.get(i, 0) + avail
                uk[k] += avail
                ul[l] += avail
                us[s] += avail
                us[t] += avail
                tot += avail

            return tot, out

        orderings = []
        orderings.append(sorted(raw, key=lambda z: z[0]))
        orderings.append(sorted(raw, key=lambda z: (pl[z[0]], ps[z[0]], pt[z[0]], z[0])))
        orderings.append(sorted(raw, key=lambda z: -z[1]))

        rng = random.Random(777)
        for _ in range(6):
            tmp = list(raw)
            rng.shuffle(tmp)
            orderings.append(tmp)

        besttot = -1
        bestout = {}
        for od in orderings:
            tot, out = attempt(od)
            if tot > besttot:
                besttot = tot
                bestout = out
        return bestout

    best_flow = {}
    best_val = 0

    def consider_flow(fl):
        nonlocal best_flow, best_val
        fl2 = clean_flow(fl)
        val = sum(fl2.values())
        if val <= best_val:
            return
        X, Y, Z, flow = build_decisions(fl2)
        if validate_decisions(X, Y, Z, flow):
            best_flow = fl2
            best_val = val

    def greedy_flow(Xset, Yset, trials=1, rng=None):
        if rng is None:
            rng = random.Random(1)

        avail = {}
        for l in Yset:
            for i in by_line[l]:
                if ps[i] in Xset and pt[i] in Xset:
                    avail.setdefault(pk[i], []).append(i)

        if not avail:
            return 0, {}

        items0 = list(avail.items())
        best_total = -1
        best_fl = {}

        for tr in range(max(1, trials)):
            if tr == 0:
                items = sorted(items0, key=lambda kv: (len(kv[1]), kv[0]))
            elif tr == 1:
                items = sorted(items0, key=lambda kv: (-len(kv[1]), kv[0]))
            else:
                items = list(items0)
                rng.shuffle(items)

            line_used = [0] * nL
            stop_used = [0] * nS
            fl = {}
            total = 0
            strategy = tr % 3

            for k, lst in items:
                rem = int(P[k])
                if rem <= 0:
                    continue

                if tr > 1:
                    cand = list(lst)
                    rng.shuffle(cand)
                else:
                    cand = lst

                while rem > 0:
                    best_i = -1
                    best_score = None
                    best_q = 0

                    for i in cand:
                        l = pl[i]
                        s = ps[i]
                        t = pt[i]

                        av_l = int(math.floor(cap_l[l] - line_used[l] + 1e-9))
                        if av_l <= 0:
                            continue
                        av_s = int(math.floor(cap_s[s] - stop_used[s] + 1e-9))
                        if av_s <= 0:
                            continue

                        if t == s:
                            av_t = av_s
                            av = min(rem, av_l, av_s // 2)
                        else:
                            av_t = int(math.floor(cap_s[t] - stop_used[t] + 1e-9))
                            if av_t <= 0:
                                continue
                            av = min(rem, av_l, av_s, av_t)

                        if av <= 0:
                            continue

                        slack = min(av_l, av_s, av_t)
                        if strategy == 0:
                            score = (slack, -i)
                        elif strategy == 1:
                            score = (-slack, i)
                        else:
                            score = (rng.random(), i)

                        if best_score is None or score > best_score:
                            best_score = score
                            best_i = i
                            best_q = av

                    if best_i < 0:
                        break

                    q = best_q
                    l = pl[best_i]
                    s = ps[best_i]
                    t = pt[best_i]
                    line_used[l] += q
                    stop_used[s] += q
                    stop_used[t] += q
                    fl[best_i] = fl.get(best_i, 0) + q
                    total += q
                    rem -= q

            if total > best_total:
                best_total = total
                best_fl = fl

        return best_total, best_fl

    def heuristic_for_lines(Yt, pY, deg, cand, base, restarts, rng, hdeadline):
        rem0 = budget - base
        Yset = set(Yt)

        for rr in range(restarts):
            if time.time() > hdeadline:
                return

            X = set()
            rem = rem0

            while len(X) < max_s:
                options = []

                for s in cand:
                    if s in X:
                        continue
                    if cost_s[s] > rem + 1e-9:
                        continue

                    X2 = X | {s}
                    cov = set()
                    for i in pY:
                        if ps[i] in X2 and pt[i] in X2:
                            cov.add(pk[i])

                    pot = 0
                    for kk in cov:
                        pot += P[kk]

                    options.append((pot, deg[s], -cost_s[s], rng.random(), s))

                if not options:
                    break

                options.sort(reverse=True)

                best_s = None
                best_key = None
                topn = min(len(options), 6 if rr == 0 else 10)

                for j in range(topn):
                    pot, dd, negc, rn, ss = options[j]
                    cnt, _ = greedy_flow(X | {ss}, Yset, trials=1, rng=rng)
                    key = (cnt, pot, dd, negc, rng.random())
                    if best_key is None or key > best_key:
                        best_key = key
                        best_s = ss

                if best_s is None:
                    break

                X.add(best_s)
                rem -= cost_s[best_s]

            cnt, fl = greedy_flow(X, Yset, trials=8, rng=rng)
            if cnt > 0:
                consider_flow(fl)

    reserve = min(30.0, max(2.0, SEC_LEFT * 0.03))
    DEADLINE = START + max(1.0, SEC_LEFT - reserve)
    hlimit = min(START + max(1.0, min(25.0, SEC_LEFT * 0.03)), DEADLINE - 1.0)

    rng = random.Random(20250713)
    lines_with_paths = [l for l in range(nL) if by_line[l]]

    if nU > 0 and max_l > 0 and max_f > 0 and max_s >= 2:
        for r in range(1, min(max_l, len(lines_with_paths)) + 1):
            if time.time() > hlimit:
                break
            for Yt in combinations(lines_with_paths, r):
                if time.time() > hlimit:
                    break

                fleetsY = set(fleet_of[l] for l in Yt)
                if len(fleetsY) > max_f:
                    continue

                base = (
                    sum(line_cost[l] for l in Yt)
                    + sum(fleet_cost[f] for f in fleetsY)
                )
                if base > budget + 1e-9:
                    continue

                pY = []
                for l in Yt:
                    pY.extend(by_line[l])
                if not pY:
                    continue

                cand = sorted({ps[i] for i in pY} | {pt[i] for i in pY})
                deg = [0] * nS
                for i in pY:
                    deg[ps[i]] += 1
                    deg[pt[i]] += 1

                restarts = 2 if r <= 2 else 1
                heuristic_for_lines(Yt, pY, deg, cand, base, restarts, rng, hlimit)

    def milp_solve(tlim):
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
        from scipy.sparse import coo_matrix

        ow = nS + nL + nF
        nv = ow + nU

        c = np.zeros(nv, dtype=float)
        if nU:
            c[ow:] = -1.0

        lb = np.zeros(nv, dtype=float)
        ub = np.ones(nv, dtype=float)

        station_in_paths = [False] * nS
        for i in range(nU):
            station_in_paths[ps[i]] = True
            station_in_paths[pt[i]] = True

        for s in range(nS):
            if not station_in_paths[s] or not serving[s]:
                ub[s] = 0.0

        for l in range(nL):
            if not by_line[l]:
                ub[nS + l] = 0.0

        for f in range(nF):
            has_line = False
            for l in range(nL):
                if by_line[l] and fleet_of[l] == f:
                    has_line = True
                    break
            if not has_line:
                ub[nS + nL + f] = 0.0

        for i in range(nU):
            ub[ow + i] = float(pcap[i])

        R = []
        Cc = []
        Vv = []
        LO = []
        HI = []
        row = 0

        def add(entries, lo=-np.inf, hi=0.0):
            nonlocal row
            for col, val in entries:
                val = float(val)
                if val != 0.0:
                    R.append(row)
                    Cc.append(int(col))
                    Vv.append(val)
            LO.append(float(lo))
            HI.append(float(hi))
            row += 1

        # Budget and count limits.
        ent = [(s, cost_s[s]) for s in range(nS)]
        ent += [(nS + l, line_cost[l]) for l in range(nL)]
        ent += [(nS + nL + f, fleet_cost[f]) for f in range(nF)]
        add(ent, hi=budget)

        add([(s, 1.0) for s in range(nS)], hi=float(max_s))
        add([(nS + l, 1.0) for l in range(nL)], hi=float(max_l))
        add([(nS + nL + f, 1.0) for f in range(nF)], hi=float(max_f))

        # Line requires its fleet.
        for l in range(nL):
            f = fleet_of[l]
            if 0 <= f < nF:
                add([(nS + l, 1.0), (nS + nL + f, -1.0)])

        # Every selected fleet requires at least one selected line of that fleet.
        for f in range(nF):
            ent = [(nS + nL + f, 1.0)]
            ent += [(nS + l, -1.0) for l in range(nL) if fleet_of[l] == f]
            add(ent)

        # Every selected stop must be served by at least one selected line.
        for s in range(nS):
            if serving[s]:
                ent = [(s, 1.0)] + [(nS + l, -1.0) for l in serving[s]]
                add(ent)

        # Every selected line needs a selected loading stop and unloading stop.
        for l in range(nL):
            ent = [(nS + l, 1.0)] + [(s, -1.0) for s in load[l]]
            add(ent)
            ent = [(nS + l, 1.0)] + [(s, -1.0) for s in unl[l]]
            add(ent)

        # Category demand limits.
        for k in range(nK):
            if by_order[k]:
                add([(ow + i, 1.0) for i in by_order[k]], hi=float(P[k]))

        # Line capacity limits.
        for l in range(nL):
            if by_line[l]:
                ent = [(ow + i, 1.0) for i in by_line[l]]
                ent += [(nS + l, -cap_l[l])]
                add(ent)

        # Combined stop loading+unloading capacity limits.
        for s in range(nS):
            if stop_inc[s]:
                agg = {}
                for i in stop_inc[s]:
                    bidx = ow + i
                    agg[bidx] = agg.get(bidx, 0.0) + 1.0
                ent = list(agg.items()) + [(s, -cap_s[s])]
                add(ent)

        # Path-to-selection linking constraints.
        for i in range(nU):
            u = float(pcap[i])
            if ps[i] == pt[i]:
                add([(ow + i, 1.0), (ps[i], -u)])
            else:
                add([(ow + i, 1.0), (ps[i], -u)])
                add([(ow + i, 1.0), (pt[i], -u)])
            add([(ow + i, 1.0), (nS + pl[i], -u)])

        # Implied total stop-capacity cut.
        if nU:
            ent = [(ow + i, 1.0) for i in range(nU)]
            ent += [(s, -0.5 * cap_s[s]) for s in range(nS)]
            add(ent)

        A = coo_matrix(
            (np.array(Vv, dtype=float), (np.array(R, dtype=int), np.array(Cc, dtype=int))),
            shape=(row, nv),
        ).tocsr()

        integrality = np.ones(nv, dtype=int)
        constraints = LinearConstraint(
            A, np.array(LO, dtype=float), np.array(HI, dtype=float)
        )

        sumP = float(sum(max(0, p) for p in P))
        gap = min(1e-4, 0.25 / max(1.0, sumP))
        if gap < 1e-9:
            gap = 1e-9

        opts = {
            "time_limit": float(max(1.0, tlim)),
            "mip_rel_gap": float(gap),
            "disp": False,
        }

        res = milp(
            c=c,
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=constraints,
            options=opts,
        )

        if res is None or res.x is None:
            return None

        rawfl = {}
        for i in range(nU):
            val = float(res.x[ow + i])
            q = int(round(val))
            if q < 0:
                q = 0
            if q > pcap[i]:
                q = pcap[i]
            if q > 0:
                rawfl[i] = q
        return rawfl

    if nU > 0:
        tlim = DEADLINE - time.time()
        if tlim > 0.5:
            try:
                fl = milp_solve(tlim)
                if fl is not None:
                    consider_flow(fl)
            except Exception:
                pass

    X, Y, Z, flow = build_decisions(best_flow)
    if not validate_decisions(X, Y, Z, flow):
        X, Y, Z, flow = [], [], [], []

    SHA = "32a2b662624118a33ef2136cdc10b363e3b094efb83c1eadc8f148daf21af0ab"

    out = {
        "decisions": {
            "stations": [int(v) for v in X],
            "lines": [int(v) for v in Y],
            "fleets": [int(v) for v in Z],
            "flow": [[int(a), int(b)] for a, b in flow],
        },
        "instance_sha256": SHA,
        "instructions": {
            "en": "stations/lines/fleets are index sets; flow lists [paths index, parcel count]; unlisted paths carry zero."
        },
        "problem_id": "P0279",
        "schema_version": "benchmark.template.v1",
    }

    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, ensure_ascii=False)


if __name__ == "__main__":
    main()
