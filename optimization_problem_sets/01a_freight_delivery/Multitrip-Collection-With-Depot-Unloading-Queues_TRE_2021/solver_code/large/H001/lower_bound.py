"""Integer lower bounds for P0094 large/H001.

Usage: python lower_bound.py instance.json [prices.json]

Without prices, optimize capacity-based customer prices by a two-sided
dynamic program. Optional integer master prices add time-window and rank cuts.
The second mode certifies all elementary trips by exact reduced-cost separation.
Only the prices, intervals, fees and constraints are read; no bound is trusted.
Prices use units of 2**-31 and the original distance matrix is rounded down.
"""

from collections import Counter
from pathlib import Path
import hashlib
import json
import sys

import numpy as np
from numba import njit

FILES = ["instance.json", "data.npz"]
SHA = [
    "5de6ba5c0f5de615a9011b0005f4660d6acc8cc6e8afdcf497e75a5edd71e800",
    "5dde72febf413c1cfe32a738cb1a33eaf279b126d86867c83adc2e5474d0d819",
]
S = 1 << 31
INF = 1 << 52


def load(source=None):
    path = Path(source).resolve().parent
    for f, h in zip(FILES, SHA):
        if hashlib.sha256((path / f).read_bytes()).hexdigest() != h:
            raise ValueError(f + " hash mismatch")
    data = json.loads((path / "instance.json").read_bytes())
    a = dict(np.load(path / "data.npz", allow_pickle=False))
    assert (
        data["capacity"] == 13
        and data["slot_length"] == 6
        and data["unload_per_unit"] == 1
        and data["slots"] == 506
    )
    assert np.array_equal(a["distance"], a["distance"].T)
    assert (
        np.max(a["distance"]) < 10
        and np.min(a["distance"]) >= 0
        and np.min(a["demand"]) >= 1
        and np.max(a["demand"]) <= 3
    )
    return a


def dp(a, b, eta):
    # F[h,i] starts at i (already paid for), visits h more demand, returns to depot.
    # Keep best and second best values with different immediate successors.
    d = (a["distance"] * S).astype("int64")
    q = a["demand"]
    n = q.size
    assert (
        b.dtype == np.int64
        and b.shape == (n,)
        and -32 * S <= min(b) <= max(b) <= 32 * S
        and 0 <= eta <= 32 * S
    )
    F = np.full((13, n), INF, dtype=np.int64)
    G = F.copy()
    nxt = np.full((13, n), -1, dtype=np.int64)
    F[0] = d[n, :n]
    nxt[0] = n
    C = d[:n, :n].copy() - b
    np.fill_diagonal(C, INF)
    rows = np.arange(n)
    for h in range(1, 13):
        h0 = h - q
        v = F[h0, rows]
        mat = C + v
        z = nxt[h0, rows]
        ids = rows[(z >= 0) & (z < n)]
        mat[z[ids], ids] = C[z[ids], ids] + G[h0[ids], ids]
        mat[:, q > h] = INF
        j = mat.argmin(axis=1)
        nxt[h] = j
        F[h] = np.minimum(INF, mat[rows, j])
        mat[rows, j] = INF
        G[h] = np.minimum(INF, mat.min(axis=1))
    # For each pivot i, left & right cannot have identical first neighbors unless one is empty.
    # Price correction is rounded toward -infinity even for negative values.
    correction = np.full(n, INF, dtype=np.int64)
    for x in range(13):
        for y in range(x, 13 - x):
            Q = q + x + y
            best = np.where(
                (nxt[x] == nxt[y]) & (x > 0),
                np.minimum(F[x] + G[y], G[x] + F[y]),
                F[x] + F[y],
            )
            delta = ((best - b + eta * ((Q + 5) // 6)) * q) // Q
            correction = np.where(Q <= 13, np.minimum(correction, delta), correction)
    return correction


def prepare(a, b, fee=0):
    D = (a["distance"] * S).astype(np.int64)
    n = len(b)
    q = a["demand"]
    assert (
        b.dtype == np.int64
        and q.shape == b.shape
        and -32 * S <= min(b) <= max(b) <= 32 * S
    )
    assert type(fee) == int and 0 <= fee <= 32 * S
    cap = 13
    F = np.full((13, n), INF, dtype=np.int64)
    G = F.copy()
    nxt = np.full((13, n), -1, dtype=np.int64)
    F[0] = D[n, :n]
    nxt[0] = n
    C = D[:n, :n].copy() - b
    np.fill_diagonal(C, INF)
    rows = np.arange(n)
    # Exact-load DP bound on every possible suffix, remembering the forbidden predecessor.
    for h in range(1, 13):
        h0 = h - q
        mat = C + F[h0, rows]
        z = nxt[h0, rows]
        ids = rows[(z >= 0) & (z < n)]
        mat[z[ids], ids] = C[z[ids], ids] + G[h0[ids], ids]
        mat[:, q > h] = INF
        j = mat.argmin(axis=1)
        nxt[h] = j
        F[h] = np.minimum(INF, mat[rows, j])
        mat[rows, j] = INF
        G[h] = np.minimum(INF, mat.min(axis=1))
    # A negative route using i->j and carrying h further demand after i
    # has a feasible reversed prefix of demand <=13-h-q[i].
    # We retain all arcs for which such a route could have strictly negative residual.
    A = np.minimum.accumulate(F, axis=0)
    edges = [[[] for _ in range(n)] for h in range(13)]
    for h in range(1, 13):
        prefix = 13 - h - q
        z = nxt[h - q, rows]
        mat = C + F[h - q, rows]
        ids = rows[(z >= 0) & (z < n)]
        mat[z[ids], ids] = C[z[ids], ids] + G[h - q[ids], ids]
        mat[:, q > h] = INF
        if fee == 0:
            lim = b - A[prefix, rows]
        else:
            need = np.arange(13)[:, None] + q + h
            lim = b - np.min(
                np.where(need <= 13, F + fee * ((need + 5) // 6), INF), axis=0
            )
        lim[prefix < 0] = -INF
        ix, iy = np.where(mat < lim[:, None])
        for i, j in zip(ix.tolist(), iy.tolist()):
            edges[h][i].append((int(mat[i, j]), j, int(C[i, j]), int(h - q[j])))
        for e in edges[h]:
            e.sort()
    starts = []
    for i in range(n):
        for h in range(14 - q[i]):
            if (p := int(D[n, i] - b[i] + fee * ((h + q[i] + 5) // 6))) + F[h, i] < 0:
                starts.append((i, h, p))
    return edges, starts, D[n, :n].tolist()


def tables(a, p):
    # Compact sorted outgoing lists for each current (remaining load, last vertex).
    edges, starts, home = prepare(a, p, 0)
    n = len(home)
    offsets = [0]
    rows = []
    for e in edges:
        for block in e:
            rows.extend(block)
            offsets.append(len(rows))
    return (
        np.array(offsets, "int64"),
        np.array(rows, "int64").reshape((-1, 4)),
        np.array(starts, "int64").reshape((-1, 3)),
        np.array(home, "int64"),
    )


def original_rhs(group, q):
    if group[0] >= 0:
        return len(group) // 2
    return len(group) - 1 - (sum(int(q[i]) for i in group[1:]) + 12) // 13


def members(group):
    return group[1:] if group[0] < 0 else group


def rhs(g, q):
    return (len(g) - 1) // (-g[0] + 1) if g[0] <= -2 else original_rhs(g, q)


@njit
def enumerate_ranked(
    rank_ptr,
    rank_set,
    offsets,
    rows,
    starts,
    home,
    q,
    drive,
    service,
    early,
    late,
    fee,
    mask,
    maxout,
    limit,
):
    # Every load corresponds to an exact number of mandatory unloading slots.
    n = len(home)
    used = np.zeros(n, np.int8)
    path = np.zeros(14, np.int64)
    remaining = np.zeros(14, np.int64)
    cur = np.zeros(14, np.int64)
    end = np.zeros(14, np.int64)
    cost = np.zeros(14, np.int64)
    arrival = np.zeros(14, np.int64)
    duration = np.zeros(14, np.int64)
    lastdep = np.zeros(14, np.int64)
    owed = np.zeros(14, np.int64)
    paid = np.zeros(14, np.int64)
    found = 0
    visited = 0
    out = np.full((maxout, 16), -1, np.int64)
    for start in range(len(starts)):
        j, h, c = starts[start]
        depth = 0
        w = (q[j] + h + 5) // 6
        path[0] = j
        cost[0] = c
        duration[0] = drive[n, j] + service[j]
        lastdep[0] = late[j] - drive[n, j]
        arrival[0] = max(drive[n, j], early[j]) + service[j]
        if arrival[0] - service[j] > late[j]:
            continue
        remaining[0] = h
        while depth >= 0:
            j = path[depth]
            h = remaining[depth]
            u = (arrival[depth] + drive[j, n] + (h + 2) // 3 + 5) // 6
            d = lastdep[depth] // 6
            visited += 1
            if visited > limit:
                return out, found, visited, 1
            if u + w <= 506 and d >= 0:
                delta = 0
                for k in range(w):
                    delta += fee[u + k, min(506, d)]
                if h == 0:
                    v = cost[depth] + home[j] + delta
                    if v + paid[depth] < 0:
                        if found == maxout:
                            return out, found, visited, 2
                        out[found, 0] = v
                        out[found, 1] = 507 * u + min(506, d)
                        out[found, 2] = w
                        for l in range(depth + 1):
                            out[found, l + 3] = path[l]
                        found += 1
                else:
                    k = h * n + j
                    cur[depth] = offsets[k]
                    end[depth] = offsets[k + 1]
                    owed[depth] = delta + paid[depth]
                    used[j] = 1
                    depth += 1
            depth -= 1
            while depth >= 0:
                j = path[depth]
                ok = False
                while cur[depth] < end[depth]:
                    pos = cur[depth]
                    cur[depth] += 1
                    if cost[depth] + rows[pos, 0] + owed[depth] >= 0:
                        break
                    v = rows[pos, 1]
                    if used[v]:
                        continue
                    da = drive[j, v]
                    nextarr = max(early[v], arrival[depth] + da)
                    if nextarr > late[v]:
                        continue
                    extra = paid[depth]
                    for g in range(rank_ptr[v], rank_ptr[v + 1]):
                        hits = 0
                        third = rank_set[g, 1] <= -3
                        startcol = 2 if third else 1
                        for col in range(startcol, rank_set.shape[1]):
                            other = rank_set[g, col]
                            if other < 0:
                                break
                            hits += used[other]
                        if third:
                            field = rank_set[g, 1]
                            if field <= -10:
                                div = (-field) // 10
                                wght = -field - 10 * div
                            else:
                                div = 3
                                wght = -2 - field
                            if hits % div + wght >= div:
                                extra += rank_set[g, 0]
                        elif rank_set[g, 0] < 0:
                            if hits:
                                extra -= rank_set[g, 0]
                        elif hits & 1:
                            extra += rank_set[g, 0]
                    if (
                        cost[depth] + rows[pos, 0] + owed[depth] + extra - paid[depth]
                        >= 0
                    ):
                        continue
                    paid[depth + 1] = extra
                    path[depth + 1] = v
                    remaining[depth + 1] = rows[pos, 3]
                    cost[depth + 1] = cost[depth] + rows[pos, 2]
                    lastdep[depth + 1] = min(
                        lastdep[depth], late[v] - duration[depth] - da
                    )
                    duration[depth + 1] = duration[depth] + da + service[v]
                    arrival[depth + 1] = nextarr + service[v]
                    depth += 1
                    ok = True
                    break
                if ok:
                    break
                used[j] = 0
                depth -= 1
    return out, found, visited, 0


def matrices(cuts, prices):
    assert len(cuts) == len(prices) and len(cuts) <= 1024
    fee = np.zeros((507, 507), np.int64)
    for (l, r), v in zip(cuts, prices):
        assert 0 <= l < r <= 506 and 0 <= int(v) <= 16 * S
        fee[l:, :r] += v
    return fee, np.empty((0, 0), np.int64)


def ranked(a, p, cuts, prices, sets, limit=40000000, nout=300000):
    q = a["demand"].astype("int64")
    assert q.min() >= 1 and q.max() <= 3
    n = len(q)
    drive = a["drive"].astype("int64")
    assert np.array_equal(drive, a["drive"]) and np.all(drive >= 0)
    assert (drive[:, -1, None] <= drive + drive[None, :, -1]).all()
    assert (a["service"] >= 1).all()
    arr = [a[k].astype("int64") for k in ("service", "early", "late")]
    for v, k in zip(arr, ("service", "early", "late")):
        assert np.array_equal(v, a[k])
    raw, num, vis, err = enumerate_ranked(
        *pack(n, sets),
        *tables(a, p),
        q,
        drive,
        *arr,
        *matrices(cuts, prices),
        nout,
        limit,
    )
    if err:
        raise RuntimeError(("No certificate: enumeration limit", num, vis, err))
    bad = {}
    for row in raw[:num].tolist():
        v, h, w = row[:3]
        route = tuple(i for i in row[3:] if i >= 0)
        key = (tuple(sorted(route)), h)
        if key not in bad or v < bad[key][0]:
            bad[key] = (v, w, route)
    return bad, vis, num


def pack(n, sets):
    bins = [[] for _ in range(n)]
    assert sum(x for _, x in sets) <= 10**14
    for group, x in sets:
        assert type(x) == int and 0 <= x <= 32 * S
        if group[0] <= -2:
            counts = Counter(group[1:])
            div = -group[0] + 1
            assert 3 <= len(group) <= 31 and max(counts.values()) <= div - 1
            assert all(type(i) == int and 0 <= i < n for i in counts)
            for i in counts:
                marker = (-2 - counts[i]) if div == 3 else (-10 * div - counts[i])
                bins[i].append([x, marker] + [j for j in group[1:] if j != i])
            continue
        assert group[0] >= -1
        cap = group[0] == -1
        group = members(group)
        assert (2 <= len(group) <= 32 if cap else len(group) in (3, 5, 7, 9)) and len(
            set(group)
        ) == len(group)
        assert all(type(i) == int and 0 <= i < n for i in group)
        for i in group:
            bins[i].append([-x if cap else x] + [j for j in group if j != i])
    idx = np.zeros(n + 1, np.int64)
    idx[1:] = np.cumsum([len(g) for g in bins])
    weights = np.full((idx[-1], 32), -1, np.int64)
    for i, g in enumerate(bins):
        for j, z in enumerate(g):
            weights[idx[i] + j, : len(z)] = z
    return idx, weights


def bound_combined(p, cuts, fees, sets, q):
    return (
        sum(map(int, p))
        - sum(
            int(z) * (r - l + (14 if r < 506 else 0)) for (l, r), z in zip(cuts, fees)
        )
        - sum(rhs(g, q) * v for g, v in sets)
    )


def capacity_bound(a):
    # For any route, allocate the reduced cost to its customers according to
    # demand. The DP computes a lower bound on each allocation; summing over
    # a route never exceeds the reduced cost, so each new price vector is safe.
    q = a["demand"].astype(np.int64)
    p = np.zeros(len(q), np.int64)
    best = 0
    for _ in range(10):
        trial = p + dp(a, p, 0)
        best = max(best, int(trial.sum()))
        p = trial
    return best


def price_bound(a, s):
    if s.get("scale", S) != S:
        raise ValueError("Incompatible price scale")
    if not all(type(x) == int for x in s["prices"] + s["fees"]):
        raise ValueError("Expected integer prices")
    cuts = s["intervals"]
    if not all(type(l) == int and type(r) == int for l, r in cuts):
        raise ValueError("Invalid interval")
    sets = s["constraints"]
    for group, fee in sets:
        if group[0] < -3 or fee <= 0:
            raise ValueError("Unsupported rank or nonpositive fee")
    p = np.asarray(s["prices"], dtype=np.int64)
    h = np.asarray(s["fees"], dtype=np.int64)
    bad, _, num = ranked(a, p, cuts, h, sets, limit=2**60, nout=1)
    if num or bad:
        raise ValueError("Negative adjusted cost on a feasible trip")
    return bound_combined(p, cuts, h, sets, a["demand"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required for exact separation")
    a = load(sys.argv[1])
    raw = (
        capacity_bound(a)
        if len(sys.argv) == 2
        else price_bound(a, json.loads(Path(sys.argv[2]).read_bytes()))
    )
    print(raw / S)
