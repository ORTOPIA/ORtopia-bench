"""Rank candidate routes by a two-stop lookahead with a cap on bypasses."""

import numpy as np
from numba import njit, prange
from math import sqrt
from tagged527 import cycle


@njit
def backlog_values(ids, locations, exponent, terminal, radial):
    """Bellman recursion for the frozen waiting set. No future marks enter."""
    n = len(ids)
    m = 1 << n
    values = np.empty((m, n))
    dist = np.empty((n, n))
    r = np.empty(n)
    for i in range(n):
        x, y = locations[ids[i]]
        r[i] = sqrt(x * x + y * y)
        values[0, i] = terminal * r[i]
        for j in range(n):
            a, b = locations[ids[j]]
            dist[i, j] = sqrt((x - a) ** 2 + (y - b) ** 2)
    for mask in range(1, m - 1):
        count = 0
        for j in range(n):
            count += (mask >> j) & 1
        factor = count**exponent
        for i in range(n):
            if mask & (1 << i):
                continue
            v = np.inf
            for j in range(n):
                if mask & (1 << j):
                    v = min(v, dist[i, j] * factor + radial * r[j] + values[mask ^ (1 << j), j])
            values[mask, i] = v
    return values


@njit
def backlog_select(x, y, t, ids, locations, dates, bypass, w):
    n = len(ids)
    v = backlog_values(ids, locations, w[10], w[11], w[12])
    scale = n ** w[10]
    best = np.inf
    idx = 0
    for j in range(n):
        k = ids[j]
        a, b = locations[k]
        score = (
            sqrt((a - x) ** 2 + (b - y) ** 2)
            + (w[12] * sqrt(a * a + b * b) + v[((1 << n) - 1) ^ (1 << j), j]) / scale
        )
        score -= w[13] * (t - dates[k]) + w[14] * bypass[k]
        if score < best:
            best = score
            idx = j
    return idx


@njit
def select(x, y, t, ids, locations, dates, bypass, w):
    n = len(ids)
    if n == 1 or bypass[ids[0]] >= w[0]:
        return 0
    if len(w) > 9 and n <= w[9]:
        return backlog_select(x, y, t, ids, locations, dates, bypass, w)
    best = np.inf
    pick = 0
    for j in range(n):
        k = ids[j]
        dx, dy = locations[k]
        r = sqrt((dx - x) ** 2 + (dy - y) ** 2)
        radial = sqrt(dx**2 + dy**2)
        # Penalize a first visit that leaves an expensive next leg.
        second = np.inf
        average = 0.0
        for l in ids:
            if l == k:
                continue
            xx, yy = locations[l]
            dist = sqrt((dx - xx) ** 2 + (dy - yy) ** 2)
            second = min(second, dist + w[2] * sqrt(xx**2 + yy**2))
            average += dist
        score = (
            r
            + w[1] * (n - 1) / n * second
            + w[3] * average / (n - 1)
            + w[4] * radial / n
            - w[5] * (t - dates[k])
            - w[6] * bypass[k]
        )
        if score < best:
            best = score
            pick = j
    return pick


@njit
def dispatch(arrivals, points, tag, w):
    n = len(arrivals)
    loc = np.empty((n, 2))
    dates = np.empty(n)
    bypass = np.zeros(n, np.int64)
    ids = [-1]
    ids.pop()
    j = 0
    x = y = t = 0.0
    while j < n or ids:
        if not ids and j < n and t < arrivals[j][0]:
            r = sqrt(x * x + y * y)
            f = max(0.0, 1.0 - (arrivals[j][0] - t) / r) if r else 0.0
            x *= f
            y *= f
            t = arrivals[j][0]
        while j < n and arrivals[j][0] <= t:
            ids.append(j)
            loc[j, 0], loc[j, 1] = points[j][0], points[j][1]
            dates[j] = arrivals[j][0]
            j += 1
        sel = select(x, y, t, ids, loc, dates, bypass, w)
        # While travelling, consider inserting one newly arrived stop. Lock
        # the new trip until completion. No service already begun can be interrupted.
        q = ids[sel]
        xx, yy, _ = points[q]
        travel = sqrt((xx - x) ** 2 + (yy - y) ** 2)
        if w[7] > 0 and bypass[ids[0]] < w[0]:
            while j < n and arrivals[j][0] < t + travel:
                k = j
                j += 1
                ids.append(k)
                zx, zy, _ = points[k]
                loc[k, 0] = zx
                loc[k, 1] = zy
                dates[k] = arrivals[k][0]
                u = dates[k] - t
                dx = x + (xx - x) * u / travel
                dy = y + (yy - y) * u / travel
                new = u + sqrt((dx - zx) ** 2 + (dy - zy) ** 2)
                if new > sqrt(x * x + y * y) + sqrt(zx * zx + zy * zy) - 1.0e-12:
                    continue
                if new + w[8] < w[7] * travel:
                    sel = len(ids) - 1
                    travel = new
                    break
        for l in range(sel):
            bypass[ids[l]] += 1
        q = ids.pop(sel)
        xx, yy, s = points[q]
        t += travel + s
        x, y = xx, yy
        if q == tag:
            return t - dates[tag]
    return np.nan


@njit(parallel=True)
def trials(seed, blocks, pars, choices):
    out = np.empty((blocks * 512, len(choices)))
    for i in prange(blocks):
        np.random.seed(seed + i)
        for j in range(512):
            arr, points, tag = cycle(*pars)
            for l in range(len(choices)):
                out[i * 512 + j, l] = dispatch(arr, points, tag, choices[l])
    return out
