"""Improve H001 duties with depot-aware assignments, chain removal and exchanges.

Usage: python compact.py instance.json output.json [seed.json]
The optional warm start is any feasible native H001 solution. Without one,
the sibling solver.py first constructs the initial duties.
"""

import base64
import bisect
import io
import json
import random
import subprocess
import sys
import tempfile
from functools import lru_cache
from pathlib import Path

import numpy as np
from numba import njit
from scipy.optimize import linear_sum_assignment

instance = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(instance.parents[3] / "feasibility_checker"))
import bus274

d = json.loads(instance.read_bytes())
a = dict(np.load(instance.with_name("data.npz"), allow_pickle=False))
U, V, kind, ref, tick, drive, pay = bus274.network(d, a)
if len(sys.argv) == 4:
    seed = Path(sys.argv[3])
    raw = seed.read_bytes()
else:
    with tempfile.TemporaryDirectory() as tmp:
        seed = Path(tmp) / "seed.json"
        subprocess.run(
            [
                sys.executable,
                "-X",
                "utf8",
                str(Path(__file__).with_name("solver.py")),
                str(instance),
                str(seed),
            ],
            check=True,
        )
        raw = seed.read_bytes()
if raw.startswith(b"PK"):
    S = dict(np.load(io.BytesIO(raw), allow_pickle=False))
else:
    S = dict(
        np.load(
            io.BytesIO(base64.b64decode(json.loads(raw)["npz_base64"])),
            allow_pickle=False,
        )
    )
if not bus274.verify(d, a, S)["passed"]:
    raise ValueError("The initial solution is infeasible")
K = d["buses"]
g = d["deadhead_cost"]
T = d["horizon"]
n = d["stops"]
routes = []
for i in range(K):
    arcs = S["arc"][S["bus"] == i]
    succ = dict(zip(U[arcs], arcs))
    j = n * (T + 1)
    seq = []
    while j in succ:
        p = int(succ[j])
        seq.append(p)
        j = V[p]
    routes.append(seq)
act = a["activation"]
se = a["service_rate"]
em = a["empty_rate"]
cap = a["battery"]
approach = a["approach"]
D = len(approach)


N = len(U)
Fst = (U % n).tolist()
Lst = (V % n).tolist()
beg = tick.tolist()
fin = (V // n).tolist()
travel = drive.tolist()
depots = (approach[:, None, :] + approach[:, :, None]).min(axis=0).tolist()
dep_num = (approach[:, None, :] + approach[:, :, None]).argmin(axis=0).tolist()
# Empty drives on a line may be chained. Compute shortest paths once.
dist = np.full((n, n), 100000, dtype=int)
np.fill_diagonal(dist, 0)
lookup = {
    (
        int(kind[p]),
        int(ref[p]),
        int(tick[p]),
        int(U[p]) if kind[p] == 2 else int(V[p]) if kind[p] == 1 else 0,
    ): p
    for p in range(N)
}
paths = [[[] for _ in range(n)] for _ in range(n)]
for i, (f, l) in enumerate(zip(a["origin"], a["destination"])):
    dist[f, l] = a["empty"][i]
    paths[f][l] = [i]
for m0 in range(n):
    for f in range(n):
        for l in range(n):
            if dist[f, l] > dist[f, m0] + dist[m0, l]:
                dist[f, l] = dist[f, m0] + dist[m0, l]
                paths[f][l] = paths[f][m0] + paths[m0][l]
dist = dist.tolist()


def emit(seq):
    if not seq:
        return [0]
    f = Fst[seq[0]]
    l = Lst[seq[-1]]
    g0 = dep_num[f][l]
    arcs = [lookup[1, g0, 0, f]]
    t = 0
    i = f
    for p in seq:
        for link in paths[i][Fst[p]]:
            j = lookup[5, link, t, 0]
            arcs.append(j)
            t = fin[j]
            i = Lst[j]
        assert t <= beg[p] and i == Fst[p]
        arcs.extend(lookup[3, i, t1, 0] for t1 in range(t, beg[p]))
        arcs.append(p)
        t = fin[p]
        i = Lst[p]
    arcs.extend(lookup[3, i, t1, 0] for t1 in range(t, T))
    arcs.append(lookup[2, g0, T, T * n + l])
    return arcs


@lru_cache(180000)
def amounts(seq):
    return sum(travel[p] for p in seq), depots[Fst[seq[0]]][Lst[seq[-1]]] + sum(
        dist[Lst[p]][Fst[q]] for p, q in zip(seq, seq[1:])
    )


def score(rows):
    # Match each chain to one physical bus, using its own battery and activation costs.
    z = np.array([amounts(row) for row in rows])
    a0 = np.where(z[:, 0, None] * se + z[:, 1, None] * em <= cap, act, 10000)
    ii, j = linear_sum_assignment(a0)
    return int(a0[ii, j].sum() + z[:, 1].sum() * g), j


def produce(rows):
    cost, ix = score(rows)
    arcs = []
    bus = []
    for i, j in enumerate(ix):
        new = emit(rows[i])
        arcs.extend(new)
        bus.extend([j] * len(new))
    for j in set(range(K)) - set(ix):
        arcs.append(0)
        bus.append(j)
    packet = dict(arc=np.asarray(arcs), bus=np.asarray(bus))
    result = bus274.verify(d, a, packet)
    assert result["passed"]
    profit = sum(int(pay[p]) for row in rows for p in row)
    assert profit - cost == result["objective"]
    buf = io.BytesIO()
    np.savez_compressed(buf, **packet)
    out = dict(
        npz_base64=base64.b64encode(buf.getvalue()).decode("ascii"),
        objective=int(result["objective"]),
    )
    Path(sys.argv[2]).write_text(
        json.dumps(out, separators=(",", ":")), encoding="utf-8"
    )


def choices(rows, index, spaces):
    seq = rows[index]
    m = len(seq)
    opts = [[] for _ in range(m)]
    for i, p in enumerate(seq):
        f = Fst[p]
        b = beg[p]
        for j, (r, s, e, left, right, clock) in enumerate(spaces):
            if index == j:
                continue
            h = bisect.bisect_left(clock, b)
            if h:
                prev = r[h - 1]
                if fin[prev] + dist[Lst[prev]][f] > b:
                    continue
            if h < len(r) and fin[p] + dist[Lst[p]][Fst[r[h]]] > beg[r[h]]:
                continue
            for e0 in range(i + 1, m + 1):
                t = seq[e0 - 1]
                if h < len(r) and fin[t] + dist[Lst[t]][Fst[r[h]]] > beg[r[h]]:
                    break
                repl = r[:h] + seq[i:e0] + r[h:]
                rs, re = amounts(repl)
                if rs > 95:
                    break
                if rs + re * 0.75 > 96:
                    continue
                if not besthas[rs, min(re, 49)]:
                    continue
                opts[i].append((j, e0, re - e, s, e, rs, re, repl))
    return opts


besthas = np.array(
    [[np.any(s * se + e * em <= cap) for e in range(50)] for s in range(96)]
)


def propose(rows, idx, opts, lam, noise, beam, rng):
    # Split a duty into blocks, using a receiving bus at most once.
    # Lower penalties for idle energy, rising penalties near the capacity frontier.
    seq = rows[idx]
    states = [[] for _ in range(len(seq) + 1)]
    states[0] = [(0, ())]
    for i, arcs in enumerate(opts):
        if not states[i]:
            continue
        if not arcs:
            continue
        states[i].sort()
        for j, end, delta, s, e, rs, re, r in arcs:
            score0 = (
                delta * g
                + lam
                * (
                    (max(0, rs + re * 0.8 - 68) / 10) ** 2
                    - (max(0, s + e * 0.8 - 68) / 10) ** 2
                )
                + noise * rng.random()
            )
            for v, z in states[i][:beam]:
                if all(q[0] != j for q in z):
                    states[end].append((v + score0, z + ((j, r),)))
    return sorted(states[-1])[:beam]


def improve(rows, seed):
    rng = random.Random(seed)
    cost = score(rows)[0]
    it = 0
    fail = 0
    while True:
        spaces = [
            (r, *amounts(r), Fst[r[0]], Lst[r[-1]], [beg[p] for p in r]) for r in rows
        ]
        order = list(range(len(rows)))
        rng.shuffle(order)
        best = (cost, None)
        for idx in order:
            opts = choices(rows, idx, spaces)
            if not opts[0] or not any(y[1] == len(rows[idx]) for z in opts for y in z):
                continue
            seen = set()
            for lam, noise in [(0, 0.1), (0.8, 1), (3, 1), (6, 2), (1, 4)][
                : min(2 + fail, 5)
            ]:
                for v, z in propose(rows, idx, opts, lam, noise, 4, rng):
                    if z in seen:
                        continue
                    seen.add(z)
                    r = rows.copy()
                    for j, p in z:
                        r[j] = p
                    del r[idx]
                    alt = score(r)[0]
                    if alt < best[0]:
                        best = (alt, r)
            if best[0] <= cost - 16:
                break
        it += 1
        if best[1] is None:
            fail += 1
            if fail >= 3:
                break
        else:
            cost, rows = best
            fail = 0
    return rows


@njit
def swaps(idx, sz, src, dst, bt, et, dr, dep, dd, weight, exposure):
    count = len(sz)
    ret = np.zeros((count * count // 2, 8))
    q = 0
    for i in range(count):
        ni = sz[i]
        for j in range(i + 1, count):
            nj = sz[j]
            best = 1e9
            arg = np.zeros(8)
            for h in range(ni + 1):
                for v in range(nj + 1):
                    if (
                        h + nj - v == 0
                        or v + ni - h == 0
                        or (h == 0 and v == 0)
                        or (h == ni and v == nj)
                    ):
                        continue
                    if (
                        h > 0
                        and v < nj
                        and et[idx[i, h - 1]] + dd[dst[idx[i, h - 1]], src[idx[j, v]]]
                        > bt[idx[j, v]]
                    ):
                        continue
                    if (
                        v > 0
                        and h < ni
                        and et[idx[j, v - 1]] + dd[dst[idx[j, v - 1]], src[idx[i, h]]]
                        > bt[idx[i, h]]
                    ):
                        continue
                    a = src[idx[i, 0] if h else idx[j, v]]
                    b = dst[idx[j, nj - 1] if v < nj else idx[i, h - 1]]
                    c = src[idx[j, 0] if v else idx[i, h]]
                    d = dst[idx[i, ni - 1] if h < ni else idx[j, v - 1]]
                    ea = dep[a, b]
                    eb = dep[c, d]
                    sa = 0
                    sb = 0
                    if h and v < nj:
                        ea += dd[dst[idx[i, h - 1]], src[idx[j, v]]]
                    if v and h < ni:
                        eb += dd[dst[idx[j, v - 1]], src[idx[i, h]]]
                    for x in range(ni):
                        if x < h:
                            sa += dr[idx[i, x]]
                            if x:
                                ea += dd[dst[idx[i, x - 1]], src[idx[i, x]]]
                        else:
                            sb += dr[idx[i, x]]
                            if x > h:
                                eb += dd[dst[idx[i, x - 1]], src[idx[i, x]]]
                    for x in range(nj):
                        if x < v:
                            sb += dr[idx[j, x]]
                            if x:
                                eb += dd[dst[idx[j, x - 1]], src[idx[j, x]]]
                        else:
                            sa += dr[idx[j, x]]
                            if x > v:
                                ea += dd[dst[idx[j, x - 1]], src[idx[j, x]]]
                    if sa + ea * 0.70 > 95 or sb + eb * 0.70 > 95:
                        continue
                    eq = 3 * (ea + eb - exposure[i, 1] - exposure[j, 1])
                    val = eq + weight * (
                        (max(0.0, sa + ea * 0.80 - 75) / 10) ** 2
                        + (max(0.0, sb + eb * 0.80 - 75) / 10) ** 2
                        - (max(0.0, exposure[i, 0] + exposure[i, 1] * 0.8 - 75) / 10)
                        ** 2
                        - (max(0.0, exposure[j, 0] + exposure[j, 1] * 0.8 - 75) / 10)
                        ** 2
                    )
                    if val < best:
                        best = val
                        arg[0] = val
                        arg[1] = i
                        arg[2] = j
                        arg[3] = h
                        arg[4] = v
                        arg[5] = eq
                        arg[6] = sa
                        arg[7] = ea
            if best <= 0.00001:
                ret[q] = arg
                q += 1
    return ret[:q]


arg = tuple(
    np.asarray(v, dtype=np.int64) for v in (Fst, Lst, beg, fin, travel, depots, dist)
)


def swapopt(rows, steps=15):
    # Rank time-compatible suffix exchanges. Recheck the full assignment after each swap.
    cost = score(rows)[0]
    best = cost
    bestrows = rows.copy()
    for it in range(steps):
        sz = np.array(list(map(len, rows)))
        idx = np.zeros((len(sz), max(sz)), dtype=np.int64)
        for i, r in enumerate(rows):
            idx[i, : len(r)] = r
        z = np.array([amounts(r) for r in rows])
        a = swaps(idx, sz, *arg, rng.choice([2.0, 3.0, 4.0, 6.0]), z)
        if not len(a):
            break
        order = np.argsort(a[:, 0] + rng.random(len(a)) * 0.4)
        touched = set()
        actual = 0
        for p0 in order:
            v, i, j, h, r, eq, s, e = a[p0]
            i, j, h, r = map(int, (i, j, h, r))
            if i in touched or j in touched:
                continue
            if v >= -1e-7 and (it % 4 != 3 or rng.random() > 0.06):
                continue
            u, w = rows[i], rows[j]
            rows[i], rows[j] = u[:h] + w[r:], w[:r] + u[h:]
            assert amounts(rows[i]) == (s, e)
            sc = score(rows)[0]
            if sc <= cost or (
                sc <= cost + 1 and it < steps - 2 and rng.random() < 0.15
            ):
                actual += 1
                cost = sc
                touched.update((i, j))
                if sc < best:
                    best = sc
                    bestrows = rows.copy()
            else:
                rows[i], rows[j] = u, w

    return bestrows


if __name__ == "__main__":
    rng = np.random.default_rng(234)
    rows = [tuple(p for p in r if kind[p] == 4) for r in routes if len(r) > 1]
    rows = improve(rows, 140)
    rows = swapopt(rows, 12)
    rows = improve(rows, 551)
    produce(rows)
