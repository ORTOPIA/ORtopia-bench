"""Derive an integer lower bound for P0072 large from instance.json and data.npz.

Usage: python lower_bound.py INSTANCE_JSON [OUTPUT_JSON]
Requires NumPy, SciPy and Numba. Relax shipment deadlines, while retaining
the truck and drone limits and a necessary integer dwell time at each stop.
A fractional master covering customers is strengthened by three-customer
cliques: at most one vehicle can cover two or more members of any triple.
Only exact integer reverse pricing can authorize the returned lower bound.
"""

from pathlib import Path
import json
import hashlib
import sys
import numpy as np
from numba import njit
from scipy import optimize as opt, sparse as sp

INF = 1.0e11


@njit
def stop(lo, d, Q, S, O, T):
    n, m = O.shape
    C = 61 - 2 * d
    cost = np.full((n, C + 1), INF)
    ids = np.zeros((n, C + 1, 2), np.uint64)
    for i in range(n):
        qi = Q[i]
        s = S[i]
        cost[i, qi] = s - lo[i]
        if d == 0:
            continue
        # one and two only explicit, chains with more launches use aggregate lower relaxation
        F = np.full((4, C + 1), INF)
        G = np.zeros((4, C + 1, 2), np.uint64)
        F[0, qi] = -lo[i]
        for j in range(m):
            if not O[i, j]:
                continue
            t = T[i, j]
            q = Q[j]
            mask = np.uint64(1) << np.uint64(j % 64)
            part = j // 64
            z = max(t, s) - lo[i] - lo[j]
            if qi + q <= C and z < cost[i, qi + q]:
                cost[i, qi + q] = z
                ids[i, qi + q, :] = 0
                ids[i, qi + q, part] = mask
            for k in range(j):
                if not O[i, k]:
                    continue
                l = qi + q + Q[k]
                if l > C:
                    continue
                time = t + T[i, k] if d == 1 else max(t, T[i, k], s)
                z = time - lo[i] - lo[j] - lo[k]
                if z < cost[i, l]:
                    cost[i, l] = z
                    ids[i, l, :] = 0
                    ids[i, l, part] = mask
                    ids[i, l, k // 64] |= np.uint64(1) << np.uint64(k % 64)
            for j1 in range(3, -1, -1):
                j2 = min(3, j1 + 1)
                b = t / d - lo[j]
                for c in range(C - q, qi - 1, -1):
                    z = F[j1, c] + b
                    if z < F[j2, c + q]:
                        F[j2, c + q] = z
                        G[j2, c + q, 0] = G[j1, c, 0]
                        G[j2, c + q, 1] = G[j1, c, 1]
                        G[j2, c + q, part] |= mask
        best = INF
        for c in range(qi, C + 1):
            if F[3, c] < cost[i, c]:
                cost[i, c] = F[3, c]
                ids[i, c] = G[3, c]
            if cost[i, c] >= best:
                cost[i, c] = INF
            else:
                best = cost[i, c]
    return cost, ids


@njit
def dp(c, R):
    n = len(c)
    C = c.shape[1] - 1
    # after serving i, cheapest and next cheapest histories, from two different predecessors
    B = np.full((C + 1, n, 2), INF)
    before = np.full((C + 1, n, 2), -2, np.int32)
    q = np.zeros((C + 1, n, 2), np.int32)
    p = np.zeros((C + 1, n, 2), np.int32)
    for v in range(C):
        for j in range(n):
            i1 = -1
            i2 = -1
            k1 = 0
            k2 = 0
            f1 = R[0, j + 1] * 1.0 if v == 0 else INF
            f2 = INF
            if v > 0:
                for i in range(n):
                    if i == j:
                        continue
                    b = 1 if before[v, i, 0] == j else 0
                    cost = B[v, i, b] + R[i + 1, j + 1]
                    if cost < f2:
                        if cost < f1:
                            f2 = f1
                            i2 = i1
                            k2 = k1
                            i1 = i
                            f1 = cost
                            k1 = b
                        else:
                            i2 = i
                            f2 = cost
                            k2 = b
            if f1 >= INF / 2:
                continue
            for l in range(1, C - v + 1):
                if c[j, l] >= INF / 2:
                    continue
                w = v + l
                for kk in range(2):
                    value = c[j, l] + (f1 if kk == 0 else f2)
                    prev = i1 if kk == 0 else i2
                    pr = k1 if kk == 0 else k2
                    if value >= B[w, j, 1]:
                        continue
                    if value < B[w, j, 0]:
                        if before[w, j, 0] != prev:
                            B[w, j, 1] = B[w, j, 0]
                            before[w, j, 1] = before[w, j, 0]
                            q[w, j, 1] = q[w, j, 0]
                            p[w, j, 1] = p[w, j, 0]
                        B[w, j, 0] = value
                        before[w, j, 0] = prev
                        q[w, j, 0] = l
                        p[w, j, 0] = pr
                    elif before[w, j, 0] != prev:
                        B[w, j, 1] = value
                        before[w, j, 1] = prev
                        q[w, j, 1] = l
                        p[w, j, 1] = pr
    return B[:, :, 0] + R[1:, 0], before, q, p


def decode(j, w, bef, loads, p, ids):
    items = []
    r = 0
    while j >= 0:
        u = (w, j, r)
        l = loads[u]
        m0, m1 = ids[j, l]
        mask = int(m0) + (int(m1) << 64)
        locations = []
        while mask:
            tag = mask & -mask
            locations.append(tag.bit_length() - 1)
            mask ^= tag
        items.append((int(j), tuple(locations)))
        j = int(bef[u])
        w -= l
        r = p[u]
    return tuple(reversed(items))


def checkcost(route, d, relax=True):
    truck = 0
    price = 0.0
    loads = 0
    served = []
    for j, U in route:
        price += R[truck, j + 1]
        truck = j + 1
        price += S[j]
        loads += Q[j]
        served.append(j)
        if not U:
            continue
        assert d and all(O[j, i] for i in U)
        flown = [T[j, i] for i in U]
        served += list(U)
        loads += sum(Q[i] for i in U)
        if d == 1:
            tm = max(sum(flown), S[j])
        elif len(U) <= 2:
            tm = max(S[j], max(flown))
        elif relax:
            tm = sum(flown) / 2.0
        else:
            mask = 1
            for t in flown:
                mask |= mask << int(t)
            tm = max(
                S[j], next(i for i in range((sum(flown) + 1) // 2, sum(flown) + 1) if mask >> int(i) & 1)
            )
        price += tm - S[j]
    assert loads <= 61 - 2 * d
    return float(price + R[truck, 0]), served


def bound(l, vals):
    # max per-vehicle loss with drone coupling
    cut = [
        0.0,
        float(vals[0] - vals[1]),
        float(vals[1] - vals[2]),
        float((vals[0] - vals[2]) / 2),
        float(-vals[1]),
        float(-vals[2] / 2),
    ]
    obj, mu, dnu = max(
        (
            l.sum() - 26 * max(0.0, -v[0], -v[1] - b, -v[2] - 2 * b) - 25 * b,
            max(0.0, -v[0], -v[1] - b, -v[2] - 2 * b),
            b,
        )
        for b in cut
        if b >= 0
        for v in [vals]
    )
    return float(obj), float(mu), float(dnu)


def add(cols, l, mu, nu, amount=96):
    vals = []
    n0 = len(cols)
    for d in range(3):
        c, ids = stop(l, d, Q, S, O, T)
        B, bef, loads, p = dp(c, R)
        vals.append(B.min())
        avail = set()
        acks = 0
        for idx in np.argsort(B.ravel())[:1400]:
            w, j = np.unravel_index(idx, B.shape)
            if B[w, j] + mu + nu * d >= -1e-7:
                break
            if j in avail:
                continue
            route = decode(j, w, bef, loads, p, ids)
            price, vis = checkcost(route, d)
            assert abs(B[w, j] - price + l[vis].sum()) < 1e-7
            key = d, tuple(sorted(vis))
            if key not in cols or price < cols[key][0]:
                cols[key] = [price, route]
                acks += 1
                avail.add(j)
            if acks >= amount:
                break
    opt, bestmu, bestnu = bound(l, vals)
    return opt, bestmu, bestnu, vals, len(cols) - n0


def master(cols, leader, radius=3.5):
    costs = np.array([x[0] for x in cols.values()])
    c = np.array([*[-1.0] * N, 26.0, 25.0])
    mat = []
    ptr = [0]
    val = []
    for d, vis in cols:
        mat.extend(vis + (N, N + 1))
        ptr.append(len(mat))
        val.extend([1.0] * len(vis) + [-1.0, -float(d)])
    A = sp.csr_matrix((val, mat, ptr), shape=(len(cols), N + 2))
    bnd = list(zip(np.maximum(-10.0, leader - radius), leader + radius)) + [(0, None), (0, None)]
    res = opt.linprog(
        c,
        A_ub=A,
        b_ub=costs,
        bounds=bnd,
        method="highs-ds",
        options=dict(dual_feasibility_tolerance=1e-8),
    )
    if not res.success:
        raise ValueError(res.message)
    return -res.fun, res.x[:N], res.x[N], res.x[N + 1], -res.ineqlin.marginals


def relaxed_master():

    leader = S + Q * (R[0, 1:] + R[1:, 0]) / 58
    leader[:110] = np.minimum(
        leader[:110],
        (
            np.maximum(T * 0.5, 1.0) + Q[None, :110] * (R[1:, 0] + R[0, 1:])[:, None] / 57 + 100.0 * ~O
        ).min(0)
        + 1.0,
    )
    price = leader.copy()
    mu = nu = 0.0
    cols = {}
    best = -1.0e5
    radius = 5.0
    for it in range(120):
        b, mu0, nu0, val, sz = add(cols, price, mu, nu, 84)
        if b > best:
            best = b
            leader = price.copy()
            bm = mu0
            bn = nu0
        obj, L, mm, nn, xc = master(cols, leader, radius)

        if not sz or obj - best < 1.0e-6:
            break
        step = 0.66 if obj - best > 80.0 else 0.83 if obj - best > 1 else 1.0
        price = leader * (1 - step) + L * step
        mu = (1 - step) * bm + step * mm
        nu = (1 - step) * bn + step * nn
        if it % 13 == 12:
            # Only retain active and near-minimum prices when updating
            cols = {
                k0: v0
                for idx, (k0, v0) in enumerate(cols.items())
                if xc[idx] > 1e-8 or v0[0] + bm + k0[0] * bn <= leader[list(k0[1])].sum() + 0.35
            }

    return leader, bm, bn


@njit
def norev(c, R, fw):
    n = len(c)
    C = c.shape[1] - 1
    F = np.full((C + 1, n, 2), INF)
    ids = np.full((C + 1, n, 2), -1, np.int32)
    for v in range(C + 1):
        if v == 0:
            for j in range(n):
                F[0, j, 0] = R[0, j + 1] if fw else R[j + 1, 0]
            continue
        for j in range(n):
            for off in range(2):
                F[v, j, off] = F[v - 1, j, off]
                ids[v, j, off] = ids[v - 1, j, off]
        for i in range(n):
            t0 = t1 = INF
            pred = -2
            for l in range(1, v + 1):
                if c[i, l] >= INF / 2:
                    continue
                for r in range(2):
                    prev = ids[v - l, i, r]
                    z = F[v - l, i, r] + c[i, l]
                    if z < t0:
                        if prev != pred:
                            t1 = t0
                        t0 = z
                        pred = prev
                    elif z < t1 and prev != pred:
                        t1 = z
            if t0 >= INF / 2:
                continue
            for j in range(n):
                if j == i:
                    continue
                z = (t1 if pred == j else t0) + (R[i + 1, j + 1] if fw else R[j + 1, i + 1])
                if z < F[v, j, 0]:
                    if ids[v, j, 0] != i:
                        F[v, j, 1] = F[v, j, 0]
                        ids[v, j, 1] = ids[v, j, 0]
                    F[v, j, 0] = z
                    ids[v, j, 0] = i
                elif z < F[v, j, 1] and ids[v, j, 0] != i:
                    F[v, j, 1] = z
                    ids[v, j, 1] = i
    return F, ids


@njit
def limits(c, R, bar):
    n, width = c.shape
    C = width - 1
    f, fi = norev(c, R, True)
    g, gi = norev(c, R, False)
    A = np.zeros((n, C + 1))
    for i in range(n):
        for w in range(C + 1):
            best = INF
            for ix in range(C - w + 1):
                b0 = C - w - ix
                if fi[ix, i, 0] == gi[b0, i, 0] and fi[ix, i, 0] >= 0:
                    z = min(f[ix, i, 0] + g[b0, i, 1], f[ix, i, 1] + g[b0, i, 0])
                else:
                    z = f[ix, i, 0] + g[b0, i, 0]
                best = min(best, z)
            A[i, w] = bar - best
    return A, g, gi


@njit
def count(lo, d, i, Q, S, O, T, A, out):
    # dynamically enumerate distinct ordered item sets with total cost no more than local threshold.
    jobs = np.where(O[i])[0] if d else np.empty(0, np.int64)
    n = len(jobs)
    C = A.shape[1] - 1
    coeff = np.zeros(n)
    sat = np.zeros(n, np.int64)
    wgt = np.zeros(n, np.int64)
    den = max(1, d)
    for j in range(n):
        k = jobs[j]
        sat[j] = T[i, k]
        wgt[j] = Q[k]
        coeff[j] = lo[k] - sat[j] / den
    order = np.argsort(-coeff)
    # relaxation for remaining potential gain with exact total load
    future = np.full((n + 1, C + 1), -INF)
    for v in range(C + 1):
        future[n, v] = A[i, v]
    for j in range(n - 1, -1, -1):
        r = order[j]
        for c in range(C + 1):
            future[j, c] = future[j + 1, c]
            if c + wgt[r] <= C:
                future[j, c] = max(future[j, c], future[j + 1, c + wgt[r]] + coeff[r])
    # DFS using iterative skip/backtrack
    pick = np.zeros(C, np.int64)
    ptr = np.zeros(C, np.int64)
    lvl = 0
    net = np.zeros(C)
    load = np.zeros(C, np.int64)
    tot = np.zeros(C, np.int64)
    longest = np.zeros(C, np.int64)
    cnt = 0
    load[0] = Q[i]
    net[0] = lo[i]
    iter0 = 0
    while lvl >= 0:
        next1 = ptr[lvl]
        v = load[lvl]
        p = net[lvl]
        t = tot[lvl]
        if next1 == 0:
            optimistic = max(S[i], longest[lvl], (t + den - 1) // den) - t / den
            if optimistic <= p + A[i, v] + 1.0e-8:
                if cnt >= len(out):
                    return -1, 0
                out[cnt, 0] = lvl
                for k in range(lvl):
                    out[cnt, k + 1] = pick[k]
                cnt += 1
            if t == 0 and n == 0:
                break
            next1 = ptr[lvl + 1] if lvl > 0 else 0
        if next1 >= n or p + future[next1, v] < -1.0e-8:
            lvl -= 1
            continue
        ptr[lvl] = next1 + 1
        iter0 += 1
        r = order[next1]
        if v + wgt[r] > C:
            continue
        if p + coeff[r] + future[next1 + 1, v + wgt[r]] < -1.0e-8:
            continue
        pick[lvl] = jobs[r]
        load[lvl + 1] = v + wgt[r]
        net[lvl + 1] = p + coeff[r]
        tot[lvl + 1] = t + sat[r]
        longest[lvl + 1] = max(longest[lvl], sat[r])
        lvl += 1
        ptr[lvl] = 0
        ptr[lvl + 1] = next1 + 1
    return cnt, iter0


@njit
def reduce_stops(stops, i, d, price, limit, Q, S, T):
    # Convert all subsets at the stop to masks and costs before allocating
    # per-route objects. An exact subset sum balances the two drone chains.
    masks = np.zeros((len(stops), 4), np.uint64)
    weights = np.empty(len(stops), np.int32)
    reduced = np.empty(len(stops))
    feasible = np.zeros(1 + 32 * int(T[i].max()), np.bool_)
    k = 0
    for row in stops:
        ids = np.zeros(4, np.uint64)
        ids[i // 64] |= np.uint64(1) << np.uint64(i % 64)
        q = Q[i]
        reward = price[i]
        minutes = 0
        for t in range(1, 1 + row[0]):
            j = row[t]
            ids[j // 64] |= np.uint64(1) << np.uint64(j % 64)
            q += Q[j]
            reward += price[j]
            minutes += T[i, j]
        if d == 2 and minutes:
            mid = minutes // 2
            feasible[: mid + 1] = False
            feasible[0] = True
            for t in range(1, 1 + row[0]):
                fly = T[i, row[t]]
                for ell in range(mid, fly - 1, -1):
                    feasible[ell] |= feasible[ell - fly]
                if feasible[mid]:
                    break
            while not feasible[mid]:
                mid -= 1
            minutes -= mid
        rate = max(S[i], minutes) - reward
        if rate <= limit[q] + 1e-7:
            masks[k] = ids
            weights[k] = q
            reduced[k] = rate
            k += 1
    return masks[:k], weights[:k], reduced[:k]


def opts(lo, d, bar):
    c, _ = stop(lo, d, Q, S, O, T)
    A, _, _ = limits(c, R, bar)
    out = np.empty((200000, 33), np.int32)
    labels = []
    for i in range(N):
        z, _ = count(lo, d, i, Q, S, O, T, A, out)
        if z < 0:
            raise ArithmeticError("Local option capacity exceeded")
        if z:
            masks, weights, reduced = reduce_stops(out[:z], i, d, lo, A[i], Q, S, T)
            labels.append((np.full(len(weights), i, np.int32), masks, weights, reduced))
    if not labels:
        return np.empty(0, np.int32), np.empty((0, 4), np.uint64), np.empty(0, np.int32), np.empty(0)
    return tuple(np.concatenate(z) for z in zip(*labels))


@njit
def hlow(costs, g, gi, R):
    n, W = costs.shape
    LB = np.full((W, n + 1, n), INF)
    for v in range(1, W):
        for j in range(n):
            f0 = INF
            f1 = INF
            ip = -2
            for l in range(1, v + 1):
                if costs[j, l] >= INF / 2:
                    continue
                for kk in range(2):
                    u = gi[v - l, j, kk]
                    value = costs[j, l] + g[v - l, j, kk]
                    if value < f0:
                        if u != ip:
                            f1 = f0
                        f0 = value
                        ip = u
                    elif u != ip and value < f1:
                        f1 = value
            if f0 >= INF / 2:
                continue
            for i in range(n + 1):
                if i != j + 1:
                    LB[v, i, j] = (f0 if i - 1 != ip else f1) + R[i, j + 1]
    return LB


@njit
def enum(R, ptr, skip, mask, loc, wt, val, C, g, gi, LB, order, bar, limit, roads, rcs):
    # lexicographic tree of elementary assignments
    cols = 0
    n = len(ptr) - 1
    U = np.zeros((35, 4), np.uint64)
    curr = np.zeros(35, np.int32)
    loads = np.zeros(35, np.int32)
    loads[0] = C
    cost = np.zeros(35)
    at = np.zeros(35, np.int32)
    nextopt = np.full(35, -1, np.int32)
    taken = np.zeros(35, np.int32)
    steps = 0
    lev = 0
    worst = INF
    finished = True
    while lev >= 0:
        steps += 1
        if steps > limit:
            finished = False
            break
        a = at[lev]
        v = loads[lev]
        i = curr[lev]
        pr = cost[lev]
        if a >= n:
            lev -= 1
            continue
        u = order[v, i, a]
        if pr + LB[v, i, u] > bar + 1.0e-7:
            lev -= 1
            continue
        opt = nextopt[lev]
        if opt < 0:
            opt = ptr[u]
            nextopt[lev] = opt
        if opt >= ptr[u + 1] or (U[lev, u // 64] >> (u % 64)) & 1:
            at[lev] += 1
            nextopt[lev] = -1
            continue
        nextopt[lev] += 1
        rem = v - wt[opt]
        if rem < 0:
            nextopt[lev] = ptr[u + 1]
            continue
        z = pr + val[opt] + R[i, u + 1]
        if z + g[rem, u, 1 if gi[rem, u, 0] == i - 1 and i != 0 else 0] > bar + 1.0e-7:
            nextopt[lev] = skip[opt]
            continue
        clash = False
        for b in range(4):
            if mask[opt, b] & U[lev, b]:
                clash = True
                break
        if clash:
            continue
        target = z + R[u + 1, 0]
        taken[lev] = opt
        if target <= bar + 1.0e-7:
            if cols >= len(rcs):
                finished = False
                break
            rcs[cols] = target
            roads[cols, 0] = lev + 1
            worst = min(worst, target)
            for it in range(lev + 1):
                roads[cols, it + 1] = taken[it]
            cols += 1
        if rem >= 2:
            for b in range(4):
                U[lev + 1, b] = U[lev, b] | mask[opt, b]
            lev += 1
            cost[lev] = z
            curr[lev] = u + 1
            at[lev] = 0
            nextopt[lev] = -1
            loads[lev] = rem
    return cols, steps, worst, finished


def solveall(l, d, bar, maxcount=30000, steps=5000000):
    positions, mask, wt, val = opts(l, d, bar)
    C = 61 - 2 * d
    for _ in range(4):
        cc = np.full((N, C + 1), INF)
        np.minimum.at(cc, (positions, wt), val)
        A0, _, _ = limits(cc, R, bar)
        keep = val <= A0[positions, wt] + 1e-7
        if np.all(keep):
            break
        positions, mask, wt, val = (a[keep] for a in (positions, mask, wt, val))
    order = np.lexsort((val, wt, positions))
    positions, mask, wt, val = (a[order] for a in (positions, mask, wt, val))
    size = len(positions)
    skip = np.arange(1, size + 1, dtype=np.int32)
    if size:
        same = (positions[1:] == positions[:-1]) & (wt[1:] == wt[:-1])
        skip[:-1][same] = size
        skip = np.minimum.accumulate(skip[::-1])[::-1].copy()
    cost = np.full((N, C + 1), INF)
    np.minimum.at(cost, (positions, wt), val)
    g, gi = norev(cost, R, False)
    ptr = np.r_[0, np.bincount(positions, minlength=N).cumsum()]
    LB = hlow(cost, g, gi, R)
    order = np.argsort(LB, axis=-1).astype(np.int32)
    roads = np.empty((maxcount, 34), np.int32)
    rcs = np.empty(maxcount)
    cnt, steps0, worst, done = enum(
        R, ptr, skip, mask, positions, wt, val, C, g, gi, LB, order, bar, steps, roads, rcs
    )
    return (mask, l), roads[:cnt], rcs[:cnt], steps0, worst, done


def candidates(cols, d, ans, limit):
    (mask, l), roads, rcs, steps, worst, done = ans
    num = 0
    for k in np.argsort(rcs):
        row = roads[k]
        bits = np.bitwise_or.reduce(mask[row[1 : 1 + row[0]]])
        vis = np.flatnonzero(np.unpackbits(bits.astype("<u8").view(np.uint8), bitorder="little"))
        price = round(rcs[k] + l[vis].sum())
        key = d, tuple(vis.tolist())
        if key not in cols or cols[key][0] > price:
            cols[key] = [price, None]
            num += 1
            if num >= limit:
                break
    return num


def cutsmat(cols, cuts):
    D = np.zeros(len(cols), np.int32)
    H = np.zeros((len(cols), N), np.int8)
    P = np.empty(len(cols))
    for r, (d, vis) in enumerate(cols):
        H[r, list(vis)] = 1
        D[r] = d
        P[r] = cols[d, vis][0]
    U = np.array([H[:, c].sum(axis=1) // 2 for c in cuts]) if cuts else np.empty((0, len(cols)))
    return D, H, P, U


def mcut(cols, cuts, leader, radius):
    D, H, P, U = cutsmat(cols, cuts)
    obj = np.r_[-np.ones(N), 26.0, 25.0, np.array([len(c) // 2 for c in cuts])]
    cost = sp.csr_matrix(np.column_stack((H, -np.ones(len(cols)), -D, -U.T)))
    bnd = list(zip(leader - radius, leader + radius)) + [(0, None)] * (2 + len(cuts))
    res = opt.linprog(
        obj,
        A_ub=cost,
        b_ub=P,
        bounds=bnd,
        method="highs-ds",
        options={"dual_feasibility_tolerance": 1.0e-8, "primal_feasibility_tolerance": 1.0e-8},
    )
    assert res.success, res.message
    return -res.fun, res.x[:N], res.x[N], res.x[N + 1], res.x[N + 2 :], -res.ineqlin.marginals


def separate(cols, xc):
    # Triple rows, any two covered jointly. Total = pair cooccurrence sum minus twice triple.
    sel = np.flatnonzero(xc > 1.0e-8)
    D, H, P, U = cutsmat(cols, [])
    B = H[sel].astype(float)
    x = xc[sel]
    W = B.T @ (x[:, None] * B)
    V = np.zeros((N, N, N))
    for k, row in enumerate(sel):
        c = np.flatnonzero(B[k])
        V[np.ix_(c, c, c)] += x[k]
    out = []
    for i in range(N - 2):
        M = np.triu(W[i, :, None] + W[i, None, :] + W - 2.0 * V[i], k=1)
        M[: i + 1] = 0
        for j, k in zip(*np.where(M > 1.0 + 1.0e-6)):
            out.append((float(M[j, k] - 1.0), (i, int(j), int(k))))
    return sorted(out, reverse=True)


def penal(cols, cuts, b):
    D, H, P, U = cutsmat(cols, cuts)
    return b @ U


def generate():
    # Warm start from a relaxed stop knapsack and capacity-only paths.
    p, m, n = relaxed_master()
    cols = {}
    for eps in [0, 1.0, 2.0]:
        for d in range(3):
            ans = solveall(p, d, eps - m - d * n)
            candidates(cols, d, ans, 10000)
    # Stabilize the dual master, restoring elementary routes and exact local
    # drone partitions. Limited pricing is used to collect columns only.
    best = p.sum() - m * 26 - n * 25
    near = p
    for it in range(40):
        radius = 0.43 if it < 6 else 0.82 if it < 16 else 1.5
        obj, L, mm, nn, xc = master(cols, p, radius)
        alpha = 0.44 if it < 8 else 0.61 if it < 16 else 0.8 if it < 33 else 1.0
        if obj - best < 1.5:
            alpha = 0.86 if obj - best > 0.02 else 1.0
        l = p * (1 - alpha) + L * alpha
        mu = m * (1 - alpha) + mm * alpha
        nu = n * (1 - alpha) + nn * alpha
        vals = []
        done = True
        added = 0
        for d in range(3):
            bar = -mu - d * nu + (0.16 if it < 16 else 0.04)
            try:
                ans = solveall(l, d, bar, maxcount=60000, steps=110000000)
            except RuntimeError:
                done = False
                break
            added += candidates(cols, d, ans, 1000)
            vals.append(min(bar, ans[4]))
            done = done and ans[5]
        if done:
            val, mu0, nu0 = bound(l, vals)
            if val > best:
                best = val
                near = l
            p = l
            m = mu
            n = nu
        if obj - best < 2e-5 or not added:
            break
    val, *_, xc = mcut(cols, [], near, 1.0)
    cuts = [t for e, t in separate(cols, xc)[:24]]
    best = -np.inf
    proposal = None
    for it in range(12):
        val, L, m, n, b, xc = mcut(cols, cuts, near, 0.09 if it < 6 else 0.137)
        vals = []
        new = 0
        done = True
        for d in range(3):
            bar = -m - n * d + 0.01
            ans = solveall(L, d, bar, maxcount=150000, steps=140000000)
            part = {}
            candidates(part, d, ans, 150000)
            scores = penal(part, cuts, b)
            pmin = bar
            for j, (key, (price, route)) in enumerate(part.items()):
                pmin = min(pmin, price - L[list(key[1])].sum() + scores[j])
                if key not in cols or cols[key][0] > price:
                    cols[key] = [price, route]
                    new += 1
            vals.append(pmin)
            done = done and ans[5]
        if done:
            lb, mu, nu = bound(L, vals)
            if lb - b.sum() > best:
                best = lb - b.sum()
                proposal = (L, mu, nu, cuts, b)
        if not new:
            break
    if proposal is None:
        raise ArithmeticError("Route pricing did not converge.")
    return proposal


# Independent integer verification in the opposite travel direction. Relax
# nonlocal conflicts to prune stops, then branch over all remaining routes.
INT_INF = 1 << 52


@njit
def relaxed(cap, d, prices, weights, truck, time, eligible, scalar):
    n, m = eligible.shape
    C = np.full((n + 1, cap + 1), INT_INF, np.int64)
    for x in range(n):
        q = weights[x]
        C[x + 1, q] = truck[x] * scalar - prices[x]
        if not d:
            continue
        D = np.full((cap + 1, 4), INT_INF, np.int64)
        D[q, 0] = -prices[x]
        for j in range(m):
            if not eligible[x, j]:
                continue
            wj = weights[j]
            for v in range(cap, q + wj - 1, -1):
                for r in range(4):
                    rr = min(3, r + 1)
                    alt = D[v - wj, r] + time[x, j] * scalar // d - prices[j]
                    D[v, rr] = min(D[v, rr], alt)
            single = max(time[x, j], truck[x]) * scalar - prices[x] - prices[j]
            if q + wj <= cap:
                C[x + 1, q + wj] = min(C[x + 1, q + wj], single)
            for u in range(j):
                if not eligible[x, u]:
                    continue
                v = q + wj + weights[u]
                if v > cap:
                    continue
                longest = time[x, j] + time[x, u] if d == 1 else max(time[x, j], time[x, u])
                C[x + 1, v] = min(
                    C[x + 1, v], max(longest, truck[x]) * scalar - prices[x] - prices[j] - prices[u]
                )
        for v in range(cap + 1):
            C[x + 1, v] = min(C[x + 1, v], D[v, 3])
    return C


@njit
def onward(R, C):
    # Matrices [v,i,j] for one direction, including choice of first station j or j=0 to terminate.
    n, w = C.shape
    G = np.full((w, n, n), INT_INF, np.int64)
    lo = np.empty((w, n), np.int64)
    alt = lo.copy()
    tag = lo.copy()
    for v in range(w):
        for i in range(n):
            G[v, i, 0] = R[i, 0]
        for j in range(1, n):
            for q in range(1, v + 1):
                if C[j, q] >= INT_INF // 2:
                    continue
                b = v - q
                base = C[j, q] + lo[b, j]
                other = C[j, q] + alt[b, j]
                r = tag[b, j]
                for i in range(n):
                    if i != j:
                        x = R[i, j] + (other if r == i and i != 0 else base)
                        if G[v, i, j] > x:
                            G[v, i, j] = x
        for i in range(n):
            # First and second option are distinct, including depot termination.
            a = G[v, i, 0]
            b = INT_INF
            r = 0
            for j in range(1, n):
                z = G[v, i, j]
                if z < a:
                    a, b, r = z, a, j
                elif z < b:
                    b = z
            lo[v, i] = a
            alt[v, i] = b
            tag[v, i] = r
    return G, lo, alt, tag


@njit
def threshold(R, C, allow):
    _, F, F2, fi = onward(R.T, C)
    _, G, G2, gi = onward(R, C)
    n, w = C.shape
    M = np.full(C.shape, -INT_INF, np.int64)
    for i in range(1, n):
        for a in range(w):
            for b in range(w - a):
                wt = w - 1 - a - b
                best = F[a, i] + G[b, i]
                if fi[a, i] == gi[b, i] and fi[a, i] > 0:
                    best = min(F2[a, i] + G[b, i], F[a, i] + G2[b, i])
                M[i, wt] = max(M[i, wt], allow - best)
    return M


@njit
def combinations(
    base,
    jobs,
    times,
    net,
    weights,
    tail,
    limit,
    dwell,
    den,
    current,
    q,
    extra,
    busy,
    longest,
    L,
    mode,
    tmp,
    chosen,
):
    # extra = -price(stop) + sum(time/den - price) of satellites.
    if extra + max(den * dwell - busy, den * longest - busy, 0) * (mode // den) < limit[q]:
        if current >= len(tmp):
            raise OverflowError("increase local storage")
        tmp[current, 0] = L
        for h in range(L):
            tmp[current, h + 1] = chosen[h]
        current += 1
    for u in range(base, len(jobs)):
        if extra >= tail[u, q]:
            break
        j = jobs[u]
        r = q + weights[j]
        if r < len(limit):
            add = extra + net[u]
            if add < tail[u + 1, r]:
                chosen[L] = j
                current = combinations(
                    u + 1,
                    jobs,
                    times,
                    net,
                    weights,
                    tail,
                    limit,
                    dwell,
                    den,
                    current,
                    r,
                    add,
                    busy + times[j],
                    max(longest, times[j]),
                    L + 1,
                    mode,
                    tmp,
                    chosen,
                )
    return current


def local(d, prices, weights, truck, time, eligible, scale, limit):
    n, m = eligible.shape
    den = max(d, 1)
    cap = limit.shape[1] - 1
    tmp = np.empty((600000, 32), np.int16)
    chosen = np.empty(32, np.int16)
    items = []
    nraw = 0
    for i in range(n):
        C = limit[i + 1]
        pool = np.nonzero(eligible[i])[0] if d else np.empty(0, np.int64)
        net = time[i, pool] * (scale // den) - prices[pool]
        order = np.argsort(net, kind="stable")
        jobs = pool[order]
        net = net[order]
        # tail[k,q] largest available slack (allowed local price minus spent rate), accounting for any future subset
        tail = np.tile(C, (len(jobs) + 1, 1))
        for pos in reversed(range(len(jobs))):
            add = weights[jobs[pos]]
            tail[pos] = tail[pos + 1]
            tail[pos, :-add] = np.maximum(tail[pos, :-add], tail[pos + 1, add:] - net[pos])
        num = combinations(
            0,
            jobs,
            time[i],
            net,
            weights,
            tail,
            C,
            truck[i],
            den,
            0,
            weights[i],
            -prices[i],
            0,
            0,
            0,
            scale,
            tmp,
            chosen,
        )
        nraw += num
        for r in range(num):
            jobs0 = tmp[r, 1 : int(tmp[r, 0]) + 1].tolist()
            cost = int(truck[i])
            charge = int(prices[i])
            q = int(weights[i])
            bits = 1
            tt = 0
            ids = 1 << i
            for j in jobs0:
                t = int(time[i, j])
                tt += t
                bits |= bits << t
                q += int(weights[j])
                charge += int(prices[j])
                ids |= 1 << j
            if d == 2:
                h = (tt + 1) // 2
                z = bits >> h
                tt = h + (z & -z).bit_length() - 1
            rc = max(tt, cost) * scale - charge
            if rc < int(C[q]):
                items.append((i + 1, q, rc, *[(ids >> (h * 51)) % 2**51 for h in range(4)]))
    return np.array(sorted(items), np.int64).reshape(-1, 7), nraw


@njit
def tour(i, v, reserve, seen, R, items, first, last, G, lo, alt, tag, order, cuts, tallies):
    # reserve is the remaining strict cost threshold, before any clique penalties.
    tallies[0] += 1
    if i > 0 and reserve > R[i, 0]:
        tallies[1] += 1
        gap = R[i, 0] - reserve
        for row in cuts:
            n = 0
            for k in range(3):
                x = row[k]
                n += (seen[x // 51] >> (x % 51)) & 1
            if n >= 2:
                gap += row[3]
        tallies[2] = min(tallies[2], gap)
        if gap < 0:
            tallies[3] += 1
    for jj in range(order.shape[2]):
        j = order[v, i, jj]
        if G[v, i, j] >= reserve:
            break
        if j == 0:
            continue
        base = j - 1
        if (seen[base // 51] >> (base % 51)) & 1:
            continue
        avail = reserve - R[i, j]
        for q in range(2, v + 1):
            l = first[j, q]
            r = last[j, q]
            if l >= r:
                continue
            w = v - q
            cutoff = avail - (alt[w, j] if i and tag[w, j] == i else lo[w, j])
            for at in range(l, r):
                item = items[at]
                if item[2] >= cutoff:
                    break
                if (
                    (item[3] & seen[0])
                    or (item[4] & seen[1])
                    or (item[5] & seen[2])
                    or (item[6] & seen[3])
                ):
                    continue
                for t in range(4):
                    seen[t] |= item[t + 3]
                tour(
                    j,
                    w,
                    avail - item[2],
                    seen,
                    R,
                    items,
                    first,
                    last,
                    G,
                    lo,
                    alt,
                    tag,
                    order,
                    cuts,
                    tallies,
                )
                for t in range(4):
                    seen[t] ^= item[t + 3]


@njit
def compress(rows, C):
    costs = np.full(C.shape, INT_INF, np.int64)
    first = np.full(C.shape, len(rows), np.int64)
    last = np.zeros(C.shape, np.int64)
    for k in range(len(rows)):
        i, q, z = rows[k, 0], rows[k, 1], rows[k, 2]
        if first[i, q] > k:
            first[i, q] = k
        last[i, q] = k + 1
        costs[i, q] = min(z, costs[i, q])
    return costs, first, last


def price(d, R, weights, truck, time, eligible, L, truck_price, drone_price, scale, cuts, flip=True):
    if flip:
        R = R.T.copy()
    cap = 61 - 2 * d
    reserve = -truck_price - d * drone_price
    C = relaxed(cap, d, L, weights, truck, time, eligible, scale)
    limit = threshold(R, C, reserve)
    opts, raw = local(d, L, weights, truck, time, eligible, scale, limit)
    C, first, last = compress(opts, C)
    G, lo, alt, tag = onward(R, C)
    order = np.argsort(G, axis=-1).astype(np.int64)
    tallies = np.array([0, 0, INT_INF, 0], np.int64)
    tour(
        0,
        cap,
        reserve,
        np.zeros(4, np.int64),
        R,
        opts,
        first,
        last,
        G,
        lo,
        alt,
        tag,
        order,
        cuts,
        tallies,
    )
    return dict(
        drones=d,
        coarse=int(raw),
        option_count=len(opts),
        expanded=int(tallies[0]),
        before_cuts_negative=int(tallies[1]),
        minimal_penalized_rate_among_them=int(tallies[2]) if tallies[1] else None,
        violations=int(tallies[3]),
    )


def solve(source):
    global N, M, R, Q, O, T, S
    if not __debug__:
        raise RuntimeError("Integer checks require assertions to be enabled.")
    meta = json.loads(source.read_bytes())
    assert [
        meta[k]
        for k in (
            "customers",
            "eligible",
            "trucks",
            "drones",
            "capacity",
            "drone_weight",
            "rack",
            "launch_time",
        )
    ] == [201, 110, 26, 25, 61, 2, 2, 2]
    data = source.with_name("data.npz")
    if hashlib.sha256(data.read_bytes()).hexdigest() != meta["array_sha256"]:
        raise ValueError("Mismatched instance arrays")
    N = meta["customers"]
    M = meta["eligible"]
    a = dict(np.load(data, allow_pickle=False))
    for ar in (a["road"], a["air"], a["q"], a["service"], a["drone_service"]):
        assert (ar == ar.astype("i8")).all() and ar.min() >= 0 and ar.max() < 128
    R = a["road"].astype("i8")
    A = a["air"].astype("i8")
    Q = a["q"]
    S = a["service"]
    O = a["energy_ok"]
    T = A[1:, 1 : M + 1] + A[1 : M + 1, 1:].T + meta["launch_time"] + a["drone_service"][:M]
    assert (
        Q.min() >= 2
        and S.min() > 0
        and not np.trace(O)
        and (a["drone_service"] > 0).all()
        and (T[O] > 0).all()
    )
    prices, u, v, cliques, b = generate()
    scale = 1_000_000
    dual = np.floor(prices * scale).astype(np.int64) - 1
    truck = int(np.ceil(u * scale))
    drone = int(np.ceil(v * scale))
    costs = np.ceil(b * scale).astype(np.int64)
    assert 0 <= truck < 100 * scale and 0 <= drone < 100 * scale
    assert np.max(np.abs(dual)) < 100 * scale and np.all((costs >= 0) & (costs < 100 * scale))
    cuts = np.array([(*c, int(w)) for c, w in zip(cliques, costs) if w > 0], np.int64).reshape(-1, 4)
    assert all(len(set(c)) == 3 and min(c) >= 0 and max(c) < N for c in cliques)
    for d in range(3):
        checked = price(d, R * scale, Q, S, T, O, dual, truck, drone, scale, cuts)
        if checked["violations"]:
            raise ArithmeticError("Dual prices failed complete integer route verification.")
    # Every route has integral travel plus integral necessary dwell. Sum the
    # verified inequalities and round upward only after paying the fleet and
    # clique prices once.
    lower = int(dual.sum()) - meta["trucks"] * truck - meta["drones"] * drone - int(costs.sum())
    return -(-lower // scale)


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    source = Path(sys.argv[1])
    result = json.dumps({"lower_bound": solve(source)})
    if len(sys.argv) == 3:
        target = Path(sys.argv[2])
        if target.resolve() in (source.resolve(), source.with_name("data.npz").resolve()):
            raise ValueError("Use a separate output file.")
        target.write_text(result + "\n", encoding="utf8")
    else:
        print(result)
