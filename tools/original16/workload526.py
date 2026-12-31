"""A pair of ordered multi-server workload processes indexed by admissions."""

from common import np
from fleet526 import block, stream
from numba import njit, prange
from math import sqrt, log


@njit
def insert(v, t, d):
    q = max(v[0], t) + d
    j = 0
    while j + 1 < len(v) and q > v[j + 1]:
        v[j] = v[j + 1]
        j += 1
    v[j] = q


@njit
def order(a, T, W, ranks, sc, hosp, trans, lo, hi, step, far, caps, H, cut):
    p, starts, rates, cells, cum, B, D, hprob, X, state = a[:10]
    t0, deadline, speed, disc, lag, scene, hospital, prob, hot = p[:9]
    c = len(X)
    m = int(p[9])
    n = len(T)
    first = np.sum(state == 3)
    v = np.zeros(c)
    V = np.zeros(c)
    due = np.zeros(n)
    start = np.zeros(n)
    cost = np.zeros(len(caps))
    head = head2 = 0
    latest = np.zeros(n)
    for j in range(n):
        t = T[j]
        if t > cut:
            break
        b = block(starts, t)
        mark = trans[j]
        service = scene * sc[j] + (hospital * hosp[j] if mark else 0.0)
        if j <= first:
            if j == first:
                x, y = p[10], p[11]
                dist = 1.0e30
                for r in range(c):
                    if state[r] == 0:
                        dist = min(
                            dist, sqrt((X[r, 0] - x) ** 2 + (X[r, 1] - y) ** 2) / speed + lag
                        )
            else:
                k = 0
                x = y = 0.0
                for r in range(c):
                    if state[r] == 3:
                        if k == j:
                            x, y = X[r, 0], X[r, 1]
                            break
                        k += 1
                dist = 0.0
            start[j] = t
            due[j] = t + dist + 1.0e-8 if j == first else -1.0
            if j == first and W[j] and dist > deadline + 1.0e-8:
                cost += disc ** due[j]
            if mark:
                h = mark - 1
                dist += sqrt((x - D[h, 0]) ** 2 + (y - D[h, 1]) ** 2) / speed
            lower_trip = max(0.0, dist + service - 1.0e-8)
            upper_trip = dist + service + 1.0e-8
            accept = True
        else:
            # Kiefer-Wolfowitz starts in the all-offers comparison give
            # simultaneous bounds on the number still waiting to dispatch.
            while head < j and start[head] < t - 1.0e-8:
                head += 1
            while head2 < j and due[head2] < t - 1.0e-8:
                head2 += 1
            accept = min(j - head + c, j - head2) < m
            free = max(1, np.searchsorted(v, t + 1.0e-8, side="right"))
            u = ranks[j]
            lower_trip = max(0, np.searchsorted(hi[b, free], u) - 1) * step
            index = np.searchsorted(lo, u)
            upper_trip = (
                index * step + 1.0e-8
                if index < len(lo)
                else 2 * far - 2 * max(scene, hospital) * log(max(1.0e-300, (1 - u) / 2))
            )
            assert lower_trip <= upper_trip + 1.0e-7
            start[j] = max(t, V[0])
            due[j] = start[j] + far
            if W[j]:
                if accept and due[j] + 1.0e-8 < H:
                    # If there is a queue the first possible release is
                    # a single point fixed before the new urgent mark.
                    mode = 0 if V[0] < t - 1.0e-8 else 1
                    if v[0] > t + 1.0e-8:
                        mode = 2
                    if head > 0 and latest[head - 1] > t + deadline + 1.0e-8:
                        mode = 3
                    factor = disc ** (due[j] + 1.0e-8)
                    for q in range(len(caps)):
                        cost[q] += factor * caps[q, b, mode, free]
        if accept:
            insert(v, t, lower_trip)
        insert(V, t, upper_trip)
        latest[j] = v[0]
    return cost


@njit(parallel=True)
def sample(a, lo, hi, step, far, caps, H, cut, seed, n):
    p = a[0]
    busy = np.sum(a[9] == 3)
    ans = np.empty((n, len(caps)))
    for i in prange(n):
        np.random.seed(seed + i)
        size = int(np.max(a[2]) * H * 1.25) + 128
        while True:
            arr = stream(a, np.random.exponential(1.0, size), np.random.random((size, 4)), H)
            if len(arr):
                break
            size *= 2
        count = busy + len(arr)
        times = np.full(count, p[0])
        times[busy + 1 :] = arr[:-1, 0]
        W = np.zeros(count, np.int64)
        W[busy] = int(p[12])
        W[busy + 1 :] = arr[:-1, 3]
        trans = np.zeros(count, np.int64)
        for j in range(count):
            if np.random.random() < p[7]:
                trans[j] = 1 + np.searchsorted(a[7], np.random.random(), side="right")
        ans[i] = order(
            a,
            times,
            W,
            np.random.random(count),
            np.random.exponential(1.0, count),
            np.random.exponential(1.0, count),
            trans,
            lo,
            hi,
            step,
            far,
            caps,
            H,
            cut,
        )
    return ans
