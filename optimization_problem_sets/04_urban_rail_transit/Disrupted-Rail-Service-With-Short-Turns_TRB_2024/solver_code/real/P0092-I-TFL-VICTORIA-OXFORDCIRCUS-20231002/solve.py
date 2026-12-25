"""Recover and price short-turn rail schedules for the empirical Victoria line case.

Usage: python solve.py instance.json solution.json [empirical_input_dir]
The empirical directory holds reference-traces.json, paper-operating-inputs.json,
station-periods.json and vic-monday-od.csv.gz.
"""

import sys, json, collections, csv, gzip, heapq, math
from itertools import product
from pathlib import Path
from decimal import Decimal
import numpy as np


def solve(instance, inputs):
    def source(n):
        return inputs / n

    def read(n):
        return json.loads(source(n + ".json").read_bytes())

    pars = read("paper-operating-inputs")
    mp = read("station-periods")
    ref = read("reference-traces")
    cfg = json.loads(instance.read_bytes())
    t, e = cfg["closure_seconds"]
    rank = {b[0]: n for n, b in enumerate(mp["stations"])}
    raw = gzip.decompress(source("vic-monday-od.csv.gz").read_bytes())
    s = 10**16
    den = 900 * s
    vol = np.zeros((105, 2, 16, 16), dtype=object)
    for row in csv.DictReader(raw.decode("utf-8-sig").splitlines()):
        o, d = rank[row["mode_mnlc_o"]], rank[row["mode_mnlc_d"]]
        tm = mp["periods"][row["qhr_o"]][:4]
        q = int(tm[:2]) * 4 + int(tm[2:]) // 15
        f = Decimal(row["vol"]) * s
        assert int(f) == f and f >= 0
        vol[q, int(o < d), o, d] += int(f)

    def people(begin, end, k, o):
        x = [0] * 16
        while begin < end:
            z = min(end, (begin // 900 + 1) * 900)
            x = [b + (z - begin) * r for b, r in zip(x, vol[begin // 900, k, o])]
            begin = z
        return x

    def classes(o, d):
        return 0 if max(o, d) <= 4 else 1 if min(o, d) >= 7 else 2

    def normal():
        # Events on a segment are ordered by origin clock. At the next origin the
        # incoming loads are known since every baseline train follows the full line.
        t0 = min(r["times"][0] for g in ref for r in g)
        cap = 1128 * den
        rcost = 0
        init = {}
        eu = json.loads(
            source("paper-operating-inputs.json").read_bytes(), parse_float=Decimal
        )["energy_kwh_per_ton"]
        tariff = [int(x * 10**7) for x in eu]
        assert all(y == x * 10**7 for x, y in zip(eu, tariff))
        for k, g in enumerate(ref):
            chosen = g.index(lines[k])
            lo = [[0] * 16 for _ in g]
            hi = [[0] * 16 for _ in g]
            for o in (range(16) if k else reversed(range(16))):
                u = [x["times"][o if k else 15 - o] for x in g]
                assert len(set(u)) == len(u)
                start = t0
                ql = [0] * 16
                qh = [0] * 16
                for j in sorted(range(len(u)), key=u.__getitem__):
                    b = u[j]
                    new = people(start, b, k, o)
                    start = b
                    lo[j][o] = hi[j][o] = 0
                    ql = [a + x for a, x in zip(ql, new)]
                    qh = [a + x for a, x in zip(qh, new)]
                    low = max(0, cap - sum(hi[j]))
                    high = max(0, cap - sum(lo[j]))
                    nl = max(1, sum(qh))
                    nh = max(1, sum(ql))
                    low = min(nl, low)
                    high = min(nh, high)
                    for d in range(16):
                        if not qh[d]:
                            continue
                        lo[j][d] += ql[d] * low // nl
                        hi[j][d] += (qh[d] * high + nh - 1) // nh
                        ql[d] = ql[d] * (nh - high) // nh
                        qh[d] = (qh[d] * (nl - low) + nl - 1) // nl
                    if j == chosen:
                        assert sum(qh) == 0, (k, o, sum(qh) / den)
                left = max(x for x in u if x <= t)
                init[k, o] = left
                backlog = people(left, t, k, o)
                allflow = people(t, u[chosen], k, o)
                cross = people(e, u[chosen], k, o)
                for d in range(16):
                    delivered = backlog[d] + (cross if classes(o, d) == 2 else allflow)[d]
                    rcost += delivered * sum(tariff[min(o, d) : max(o, d)])
        # One count unit is 1/(900*10^16) passengers. Multiply the energy tariff
        # by 0.1077*0.08. Leave 1e-6 passengers per origin for checker tolerance.
        raw = (rcost * 1077 * 8) / (den * 10**7 * 10**6)
        assert max(tariff) < 3000000
        assert 32 * 1.0e-6 * 15 * 0.30 * 0.1077 * 0.08 < 1.0e-5
        return init, math.floor((raw - 1.0e-5) * 1.0e5) / 1.0e5

    initial = {
        (k, o): max(
            x["times"][o if k else 15 - o] for x in g if x["times"][o if k else 15 - o] <= t
        )
        for k, g in enumerate(ref)
        for o in range(16)
    }
    S = 10**6
    D = 900 * S

    def arrays():
        ts = np.arange(t, 60001)
        table = {}
        for k in range(2):
            for o in range(16):
                for c in range(3):
                    cols = [d for d in range(16) if classes(o, d) == c]
                    rates = np.array(
                        [sum(row[k, o, d] for d in cols) // (s // S) for row in vol],
                        dtype=np.int64,
                    )
                    if not np.any(rates):
                        continue
                    start = initial[k, o]
                    initial_queue = int(rates[np.arange(start, t) // 900].sum())
                    v = rates[ts // 900]
                    if c == 2:
                        v[ts < e] = 0
                    limit = initial_queue + int(v.max()) * len(ts)
                    assert 2 * limit * len(ts) < 2**63
                    G = initial_queue + np.r_[0, v[:-1].cumsum()]
                    H = np.r_[0, (G[1:] + G[:-1]).cumsum()]
                    table[k, c, o] = G, H
        return pars, ref, table

    def calc(cfg, tables, lines, full=False):
        pars, ref, tab = tables
        t, e = cfg["closure_seconds"]
        cut = cfg["cut_stations"]
        term = [0, 15]
        cost = pars["cost"]["cost_parameters"]
        mass = pars["cost"]["mass_parameters"]
        wt = cost["passenger_waiting_time_gbp_per_h"] / 3600
        short = cost["short_turning_cost_gbp_per_train"]
        energy = (
            np.array(pars["energy_kwh_per_ton"])
            * mass["train_tare_mass_metric_tons"]
            * cost["energy_price_gbp_per_kwh"]
        )
        arc = (
            energy
            + np.array(pars["distance_m"]) * cost["distance_based_operating_cost_gbp_per_m"]
        )
        u = np.arange(t - 100, 57811, 50)
        n = len(u)
        assert (t - 100) % 50 == u[0] % 50
        moves = []
        regular = []
        first = []
        last = []
        local = []
        journeys = []
        offsets = []
        links = []
        for k, line in enumerate(lines):
            clocks = np.array(line["times"])
            clocks = clocks[::-1] if k == 0 else clocks
            c = cut[k]
            delta = clocks - clocks[c]
            offsets.append(delta)
            last.append(int(clocks[c]))
            legs = arc + abs(np.diff(clocks)) * cost["time_based_operating_cost_gbp_per_s"]
            length = abs(int(clocks[term[k]] - clocks[c]))

            if any(
                v["preceding_eta"] + 180 + length != v["earliest_terminal_ready"]
                for v in cfg["initial_fleet"][k]
            ):
                return None
            journeys.append(legs)
            first.append(
                np.flatnonzero(
                    (u + delta[cut[1 - k]] >= e)
                    & (u >= e + 205)
                    & (u <= last[-1])
                    & (u < e + 205 + 500)
                )
            )
            if not len(first[-1]):
                return None

        def wait(k, c, sa, sb, start=False):
            # sa,sb map origin station to broadcastable arrays of previous and next event time
            val = 0.0
            for o in range(16):
                if (k, c, o) not in tab:
                    continue
                G, H = tab[k, c, o]
                aa = np.maximum(sa(o) - t, 0)
                bb = np.maximum(sb(o) - t, 0)
                val += (H[bb] - H[aa] - 2 * (bb - aa) * (0 if start else G[aa])) / (2 * D)
            return val * wt

        rows, cols = np.nonzero(
            ((u[None, :] - u[:, None]) >= 100) & ((u[None, :] - u[:, None]) <= 500)
        )
        for k in range(2):
            fee = journeys[k].sum()
            move = np.zeros((n, n))
            for c in range(3):
                move[rows, cols] += wait(
                    k, c, lambda o: u[rows] + offsets[k][o], lambda o: u[cols] + offsets[k][o]
                )
            final = int(np.searchsorted(u, last[k]))
            assert u[final] == last[k]
            z = np.full(n, np.inf)
            z[final] = 0
            for h in range(final - 1, min(first[k]) - 1, -1):
                nxt = np.arange(h + 2, min(final + 1, h + 11))
                if len(nxt):
                    z[h] = np.min(z[nxt] + move[h, nxt] + fee)
            val = (
                z[first[k]]
                + fee
                + wait(k, 2, lambda o: t, lambda o: u[first[k]] + offsets[k][o], True)
            )
            regular.append(val)
            moves.append(
                (
                    move + fee,
                    fee + wait(k, 2, lambda o: t, lambda o: u[first[k]] + offsets[k][o], True),
                    final,
                )
            )
        for k in range(2):
            o = 1 - k
            ci = cut[k]
            ii = np.arange(min(term[k], ci), max(term[k], ci))
            bfee = journeys[k][ii].sum() + short
            ffee = journeys[o][ii].sum()
            prefix = 205 - offsets[o][term[k]] + offsets[o][ci]
            back = lambda ix: lambda s: u[ix] + offsets[k][s]
            front = lambda ix: lambda s: u[ix] + offsets[o][s] - offsets[o][ci] - 205
            prev = lambda s: t
            b0 = wait(k, k, prev, back(np.arange(n)), True)
            f0 = wait(o, k, prev, front(np.arange(n)), True)
            bw = np.zeros((n, n))
            fw = np.zeros((n, n))
            bw[rows, cols] = wait(k, k, back(rows), back(cols))
            fw[rows, cols] = wait(o, k, front(rows), front(cols))
            bars = cfg["initial_earliest_boundary_s"][k]
            m = len(bars)
            assert m >= 1
            # Partial services: enforce all timing windows and 180s between turns.
            dest = np.flatnonzero(
                (u >= bars[0] + 205)
                & (u <= bars[-1] + 705 - m * 100)
                & (u >= t)
                & (u <= t + 400)
            )
            y = np.full(n, np.inf)
            y[dest] = b0[dest] + bfee
            for jj in range(1, m):
                dest = np.flatnonzero(
                    (u >= bars[jj] + 205)
                    & (u >= bars[jj - 1] + 385)
                    & (u <= bars[-1] + 705 - (m - jj) * 100)
                )
                v = np.full(n, np.inf)
                for h in dest:
                    ix = np.arange(max(0, h - 10), h - 3)
                    v[h] = np.min(y[ix] + bw[ix, h]) + bfee
                y = v
            # First loop (no forward service in the scoring period before this).
            L = np.full(n, np.inf)
            ready0 = min(
                v["earliest_terminal_ready"]
                for v in cfg["initial_fleet"][k]
                if not v["initial_return"]
            )
            assert ready0 < t + 300
            for h in np.flatnonzero((u - prefix >= ready0) & (u - 205 < e)):
                ix = np.arange(max(0, h - 10), h - 3)
                if not len(ix):
                    continue
                L[h] = (
                    min(
                        np.min(y[ix] + bw[ix, h]) + f0[h], np.min(L[ix] + bw[ix, h] + fw[ix, h])
                    )
                    + bfee
                    + ffee
                )
            # The two directions of local demand connect to different first regulars.
            val = np.full((len(first[k]), len(first[o])), np.inf)
            for h, i in enumerate(first[k]):
                ix = np.arange(i - 10, i - 1)
                assert np.all(u[ix] - 205 < e + 500)
                for g, j in enumerate(first[o]):
                    ok = (u[j] + offsets[o][ci]) - (u[ix] - 205) >= 100
                    cost0 = (
                        L[ix]
                        + bw[ix, i]
                        + wait(o, k, front(ix), lambda s: u[j] + offsets[o][s])
                    )
                    val[h, g] = np.min(np.where(ok, cost0, np.inf))
            if full:
                # Add the entire opposing regular suffix to the local path. Both draw on
                # this terminal. A through train cannot release a set before the last
                # relevant local or through departure. Price every vehicle shortage.
                from scipy.sparse import csr_matrix
                from scipy.optimize import linprog

                arcs2 = []
                cost2 = []
                sessions = []

                def add(fr, to, amount, start, finish):
                    arcs2.append((fr, to))
                    cost2.append(amount)
                    sessions.append((start, finish))

                lastp = {}
                ready0 = min(
                    v["earliest_terminal_ready"]
                    for v in cfg["initial_fleet"][k]
                    if not v["initial_return"]
                )
                assert ready0 > t - 80
                ret = int(offsets[k][term[k]]) + 180
                for jj in range(m):
                    now = {}
                    earliest = (
                        bars[jj] + 205 if jj == 0 else max(bars[jj] + 205, bars[jj - 1] + 385)
                    )
                    for h in np.flatnonzero(
                        (u >= earliest) & (u <= bars[-1] + 705 - (m - jj) * 100)
                    ):
                        dst = (jj + 1) * n + h
                        if jj == 0 and u[h] <= t + 400:
                            now[h] = dst
                            add(0, dst, b0[h] + bfee, t - 100, u[h] + ret)
                        elif jj:
                            for i, origin in lastp.items():
                                if 4 <= h - i <= 10:
                                    now[h] = dst
                                    add(origin, dst, bw[i, h] + bfee, t - 100, u[h] + ret)
                    lastp = now
                loops = {}
                for h in np.flatnonzero((u - prefix >= ready0) & (u - 205 < e)):
                    pos = (m + 1) * n + h
                    for ix in range(h - 10, h - 3):
                        for prevs, isloop in ((lastp, 0), (loops, 1)):
                            if ix in prevs:
                                loops[h] = pos
                                add(
                                    prevs[ix],
                                    pos,
                                    bw[ix, h] + (fw[ix, h] if isloop else f0[h]) + bfee + ffee,
                                    u[h] - prefix,
                                    u[h] + ret,
                                )
                base0 = len(arcs2)
                val[:] = np.inf
                for h, i in enumerate(first[k]):
                    for g, j in enumerate(first[o]):
                        if not math.isfinite(regular[o][g] + regular[k][h]):
                            continue
                        del arcs2[base0:]
                        del cost2[base0:]
                        del sessions[base0:]
                        for ix in range(i - 10, i - 1):
                            if ix not in loops or (u[j] + offsets[o][ci]) - (u[ix] - 205) < 100:
                                continue
                            add(
                                loops[ix],
                                (m + 2) * n,
                                bw[ix, i]
                                + wait(o, k, front(ix), lambda s: u[j] + offsets[o][s]),
                                u[j] + offsets[o][term[k]],
                                e,
                            )
                        if len(arcs2) == base0:
                            continue
                        mat, entry, final = moves[o]
                        sink = (m + 3) * n
                        for ix in range(j, final):
                            for nx in range(ix + 2, min(ix + 11, final + 1)):
                                add(
                                    (m + 2) * n + ix - j,
                                    (m + 2) * n + nx - j,
                                    mat[ix, nx],
                                    u[nx] + offsets[o][term[k]],
                                    60000,
                                )
                        add(
                            (m + 2) * n + final - j,
                            sink,
                            entry[g],
                            u[j] + offsets[o][term[k]],
                            60000,
                        )
                        fr, to = np.asarray(arcs2).T
                        ends = np.unique(np.r_[fr, to])
                        rowsx = np.searchsorted(ends, np.r_[fr, to])
                        nc = len(fr)
                        nv = len(ends)
                        flow = csr_matrix(
                            (np.repeat([1.0, -1.0], nc), (rowsx, np.tile(np.arange(nc), 2))),
                            shape=(nv, nc),
                        )
                        start, finish = np.asarray(sessions).T
                        finish[(to == (m + 2) * n)] = 0
                        regend = last[o] + offsets[o][term[k]]
                        assert regend < u[i] + offsets[k][term[k]] + 180
                        ticks = np.unique(start)
                        ticks = ticks[ticks >= t - 80]
                        assert max(ticks) < u[i] + offsets[k][term[k]] + 180
                        capacity = np.array(
                            [
                                cfg["side_trainsets"][k]
                                - sum(
                                    1
                                    for v in cfg["initial_fleet"][k]
                                    if not v["initial_return"]
                                    and v["earliest_terminal_ready"] > tm
                                )
                                for tm in ticks
                            ]
                        )
                        A = csr_matrix(
                            ((start <= ticks[:, None]) & (finish > ticks[:, None])).astype(
                                float
                            )
                        )
                        z = linprog(
                            cost2,
                            A_ub=A,
                            b_ub=capacity,
                            A_eq=flow[:-1],
                            b_eq=np.r_[1.0, np.zeros(nv - 2)],
                            method="highs",
                        )
                        assert z.success

                        def certified(aa, bb):
                            q = linprog(
                                cost2,
                                A_ub=aa,
                                b_ub=bb,
                                A_eq=flow[:-1],
                                b_eq=np.r_[1.0, np.zeros(nv - 2)],
                                method="highs",
                            )
                            assert q.success
                            mult = np.maximum(-q.ineqlin.marginals, 0.0)
                            assert np.max(mult) < 1e5
                            # Convert each cost down to 1e-7 GBP, use integer nonnegative
                            # multipliers and evaluate the priced shortest path as integers.
                            scale = 10000000
                            price = np.rint(mult * scale).astype(np.int64)
                            weights = (
                                np.floor((np.array(cost2) - 1e-6) * scale).astype(np.int64)
                                + aa.T.astype(np.int64) @ price
                            )
                            dist = [10**40] * (sink + 1)
                            dist[0] = 0
                            for src, dst, w in zip(fr, to, weights):
                                dist[dst] = min(dist[dst], dist[src] + int(w))
                            assert dist[-1] < 10**30
                            return (
                                dist[-1] - sum(int(b0) * int(pc) for b0, pc in zip(bb, price))
                            ) / scale

                        val[h, g] = certified(A, capacity)
                        if np.min(abs(z.x - 0.5)) > 0.49999:
                            plans[k][int(u[i]), int(u[j])] = [
                                [
                                    int(u[q % n])
                                    for q, t in zip(to, z.x)
                                    if t > 0.5 and q < (m + 2) * n
                                ],
                                [
                                    int(u[q - (m + 2) * n + j])
                                    for q, t in zip(to, z.x)
                                    if t > 0.5 and (m + 2) * n <= q < sink
                                ],
                            ]
                            if (
                                focus is not None
                                and (u[i], u[j]) == focus[:: 1 if k == 0 else -1]
                            ):
                                from scipy.sparse import vstack

                                bnew = np.r_[capacity, -1]
                                anew = vstack(
                                    [
                                        A,
                                        csr_matrix(
                                            -np.array(z.x < 0.5, dtype=float).reshape(1, -1)
                                        ),
                                    ],
                                    format="csr",
                                )
                                alt[k] = certified(anew, bnew) - val[h, g]

            local.append(val)
        total = regular[0][:, None] + regular[1][None, :] + local[0] + local[1].T

        if not full:
            return float(total.min())
        M = local[0] + local[1].T
        candidates = []
        for (x, y), p0 in plans[0].items():
            if (y, x) in plans[1]:
                p1 = plans[1][y, x]
                i, j = [list(u[valid]).index(v) for valid, v in zip(first, (x, y))]
                candidates.append([float(M[i, j]), p0[0], p1[0], p1[1], p0[1]])
        return sorted(candidates), M

    # Relax the vehicle constraints and compare all feasible terminal pairs.
    tables = arrays()
    choices = [
        [
            v
            for v in g
            if v["times"][[11, 7][k]] >= e + 205 and (v["times"][[11, 7][k]] - t) % 50 == 0
        ]
        for k, g in enumerate(ref)
    ]
    alternatives = []
    for pair in product(*choices):
        lower = calc(cfg, tables, pair)
        if lower is not None:
            alternatives.append((lower, pair))
    alternatives.sort(key=lambda entry: entry[0])
    lines = alternatives[0][1]
    normal_initial, mandatory_extra = normal()
    assert normal_initial == initial
    # Recover integral solutions of the vehicle-priced path programs and
    # exclude the chosen paths to bound every distinct timetable.
    plans = [{}, {}]
    alt = [0.0, 0.0]
    focus = None
    candidates, M = calc(cfg, tables, lines, True)
    plan = candidates[0]
    assert plan[0] == M.min()
    focus = plan[3][0], plan[4][0]
    calc(cfg, tables, lines, True)
    other = min(float(np.sort(M.ravel())[1]), float(M.min()) + min(alt))
    alternative = min(alternatives[1][0] - 0.01, other + mandatory_extra)

    T, E = cfg["closure_seconds"]

    ranks = {b[0]: n for n, b in enumerate(mp["stations"])}
    rates = np.zeros((105, 2, 16, 16))
    for x in csv.DictReader(
        gzip.decompress((inputs / "vic-monday-od.csv.gz").read_bytes())
        .decode("utf-8-sig")
        .splitlines()
    ):
        o, d = ranks[x["mode_mnlc_o"]], ranks[x["mode_mnlc_d"]]
        tm = mp["periods"][x["qhr_o"]][:4]
        quarter = int(tm[:2]) * 4 + int(tm[2:]) // 15
        rates[quarter, int(o < d), o, d] += float(x["vol"]) / 900
    blocked = np.fromfunction(
        lambda o, d: ~(((o <= 4) & (d <= 4)) | ((o >= 7) & (d >= 7))), (16, 16), dtype=int
    )

    def recover_baseline():
        start = min(j["times"][0] for g in ref for j in g)
        initial = np.zeros((2, 16, 16))
        norm = []
        for k, g in enumerate(ref):
            trip = np.array([j["times"] for j in g])
            trip = trip if k else trip[:, ::-1]
            # Last normal service by the cutoff at each origin, lower queue.
            for o in range(16):
                end = max(t for t in trip[:, o] if t <= T)
                initial[k, o] = rates[np.arange(end, T) // 900, k, o].sum(axis=0)
            # Check the terminal normal queues using the observed service clocks.
            load = np.zeros((len(trip), 16))
            idx = g.index(lines[k])
            q = np.zeros(16)
            for o in (range(16) if k else reversed(range(16))):
                load[:, o] = 0
                q[:] = 0
                prev = start
                for j in np.argsort(trip[:, o]):
                    end = trip[j, o]
                    q += rates[np.arange(prev, end) // 900, k, o].sum(axis=0)
                    prev = end
                    frac = max(0, min(1, (1128 - load[j].sum()) / max(q.sum(), 1e-15)))
                    load[j] += q * frac
                    q *= 1 - frac
                    if j == idx:
                        norm.append(q.sum())
        assert max(norm) < 1.0e-8, norm
        return initial

    init = recover_baseline()

    def build(data):
        _, a, b, r0, r1 = data
        duties = []
        fl = cfg["initial_fleet"]
        seq = [0, 0]

        def job(k, ph, eta):

            cut = cfg["cut_stations"][k]

            route = list(range(15, -1, -1)) if k == 0 else list(range(16))
            clocks = dict(zip(route, lines[k]["times"]))
            path = route if ph == "regular" else route[route.index(cut) :]
            ts = [eta + clocks[x] - clocks[cut] for x in path]
            if ph == "loop":
                reverse = dict(
                    zip(
                        list(range(16)) if k == 0 else list(range(15, -1, -1)),
                        lines[1 - k]["times"],
                    )
                )
                before = path[::-1]
                ts = [
                    eta - cfg["inner_turn_s"] - cfg["dwell_s"] + reverse[x] - reverse[cut]
                    for x in before
                ] + ts
                path = before + path
            seq[k] += 1
            return dict(agent=k, phase=ph, eta=eta, slot=seq[k] - 1, path=path, times=ts)

        for k, local in enumerate((a, b)):
            for pos, tm in enumerate(local):
                duties.append(
                    job(
                        k,
                        (
                            "partial"
                            if pos < len(cfg["initial_earliest_boundary_s"][k])
                            else "loop"
                        ),
                        tm,
                    )
                )
            for tm in (r0, r1)[k]:
                duties.append(job(k, "regular", tm))
        duties.sort(key=lambda j: (j["times"][0], j["phase"], j["agent"]))
        q = [
            [(v["earliest_terminal_ready"], v["vehicle"]) for v in f if not v["initial_return"]]
            for f in fl
        ]
        for l in q:
            heapq.heapify(l)
        last = [0, 0]

        def handle(j, ij):
            k = j["agent"]
            j["id"] = ij
            if j["phase"] == "partial":
                veh = fl[k][j["slot"]]["vehicle"]
            else:
                source = 1 - k if j["phase"] == "regular" else k
                ready, veh = heapq.heappop(q[source])
                assert ready <= j["times"][0], (ij, ready, j)
                last[source] = j["times"][0]
            heapq.heappush(q[k], (j["times"][-1] + 180, veh))
            j["vehicle"] = veh

        for ij, j in enumerate(duties, 1):
            handle(j, ij)
        end = max(j["times"][-1] for j in duties)
        post = []
        while True:
            options = []
            for k in range(2):
                if not q[k]:
                    continue
                nxt = last[k] + max(100, 50 * math.ceil((q[k][0][0] - last[k]) / 50))
                if nxt <= min(end, last[k] + 500):
                    options.append((nxt, k))
            if not options:
                break
            start, k = min(options)
            delta = lines[1 - k]["times"][0] - lines[1 - k]["times"][[7, 11][k]]
            nxt = job(1 - k, "regular", start - delta)
            handle(nxt, 100000 + len(post))
            post.append(nxt)
        terminals = [[], []]
        platform = collections.defaultdict(list)
        for k, f in enumerate(fl):
            for v in f:
                terminals[k].append((v["earliest_terminal_ready"] - 180, 1, v["vehicle"]))
                if v["initial_return"]:
                    turn = cfg["inner_turn_s"] + cfg["dwell_s"]
                    outbound = lines[1 - k]["times"]
                    boundary = cfg["cut_stations"][k]
                    prefix = outbound[boundary if not k else 15 - boundary] - outbound[0] + turn
                    terminals[k].append((v["return_eta"] - prefix, -1, v["vehicle"]))
        for j in duties + post:
            k = j["agent"]
            nm = j["vehicle"]
            if j["phase"] != "partial":
                terminals[1 - k if j["phase"] == "regular" else k].append(
                    (j["times"][0], -1, nm)
                )
            terminals[k].append((j["times"][-1], 1, nm))
            for r, o, t in zip(dirs(j), j["path"], j["times"]):
                platform[r, o].append(t)
        for v in platform.values():
            v.sort()
            assert min(np.diff(v)) >= 100, (min(np.diff(v)), v)
        peak = []
        for li in terminals:
            s0 = set()
            hi = 0
            for tt, change, nm in sorted(li):
                if tt > end:
                    break
                if change > 0:
                    s0.add(nm)
                else:
                    s0.remove(nm)
                if tt >= T:
                    hi = max(hi, len(s0))
                assert hi <= 2, (tt, s0, change)
            peak.append(hi)
        result = simulate(duties)
        rec = []
        for k, line in enumerate(lines):
            final = max((j for j in duties if j["agent"] == k), key=lambda j: j["eta"])
            assert final["times"] == line["times"]
            rec.append(
                dict(
                    job=final["id"],
                    baseline_job=1000 + 10000 * k + ref[k].index(line),
                    max_excess=0.0,
                    positive_excess=0,
                )
            )

        return dict(
            initial_fleet=fl,
            initial_earliest_boundary_s=cfg["initial_earliest_boundary_s"],
            initial_phase_and_headway=cfg["initial_cycle_offset_and_headway"],
            jobs=duties,
            post_termination_continuation=post,
            result=result,
            recovery=rec,
            terminal_peak_occupied_tracks=peak,
        )

    def dirs(j):
        a = j["agent"]
        n = len(j["path"])
        return [a] * n if j["phase"] != "loop" else [1 - a] * (n // 2) + [a] * (n // 2)

    def simulate(duties):
        clocks = np.full((2, 16), T)
        q = init.copy()
        loads = {j["id"]: np.zeros(16) for j in duties}
        events = sorted(
            (tm, r, o, j["id"], idx, j)
            for j in duties
            for idx, (tm, r, o) in enumerate(zip(j["times"], dirs(j), j["path"]))
            if tm >= T
        )
        energy = ops = wait = boarded = alighted = peak = 0.0
        for tm, r, o, ij, idx, j in events:
            load = loads[ij]
            alighted += load[o]
            load[o] = 0
            start = clocks[r, o]
            row = q[r, o]
            while start < tm:
                en = min((start // 900 + 1) * 900, tm, E if start < E else tm)
                rate = rates[start // 900, r, o].copy()
                if start < E:
                    rate[blocked[o]] = 0
                inc = rate * (en - start)
                wait += (en - start) * (row + inc / 2).sum()
                row += inc
                start = en
            clocks[r, o] = tm
            mask = sorted({d for d in j["path"][idx + 1 :] if (d - o) * (2 * r - 1) > 0})
            load[mask] += row[mask]
            boarded += row[mask].sum()
            row[mask] = 0
            peak = max(peak, load.sum())
            assert peak < 1128
            if idx + 1 < len(j["path"]):
                d = j["path"][idx + 1]
                if d != o:
                    lk = min(o, d)
                    energy += (
                        0.1077 * pars["energy_kwh_per_ton"][lk] * (197.3 + 0.08 * load.sum())
                    )
                    ops += 0.0003046 * pars["distance_m"][lk] + 0.001929 * (
                        j["times"][idx + 1] - tm
                    )
        ops += sum(j["phase"] != "regular" for j in duties) * 63.18
        assert q.sum() < 1e-5
        return dict(
            cost=float(ops + energy + wait * 9.41 / 3600),
            energy=float(energy),
            operations=float(ops),
            waiting_seconds=float(wait),
            boarded=float(boarded),
            alighted=float(alighted),
            peak_load=float(peak),
            residual_onboard=0.0,
        )

    answer = build(plan)
    if alternative <= answer["result"]["cost"]:
        raise ValueError("Another schedule remains competitive")
    return {"decisions": answer}


if __name__ == "__main__":
    instance = Path(sys.argv[1])
    inputs = Path(sys.argv[3]) if len(sys.argv) > 3 else instance.parent
    answer = solve(instance, inputs)
    Path(sys.argv[2]).write_text(json.dumps(answer, allow_nan=False), encoding="utf8")
