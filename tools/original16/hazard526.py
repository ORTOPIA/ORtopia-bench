"""Lower-bound waiting with a hazard for all possible ambulance releases."""

from common import np
from fleet526 import block, stream
from workload526 import insert
from response526 import present
from numba import njit, prange
from math import sqrt, log


def waiting(a, A, far, cut):
    p, starts, rates = a[:3]
    t0, deadline, speed, disc, lag, scene, hosp, trans, hot = p[:9]
    hz = len(a[8]) * max((1.0 - trans) / scene, 1.0 / hosp)
    bins = 192
    g = present(a, far, A, bins=bins)
    decay = -np.log(disc)
    # Before a busy fleet can dispatch to a new urgent call, a scene
    # must release without transport, or a hospital transfer must finish.
    cdf = -np.expm1(-hz * deadline * np.arange(bins + 1) / bins)
    probs = np.diff(cdf, append=1.0)
    assert (np.diff(g[:, :, 2:, 1:], axis=2) >= -1.0e-10).all()
    assert np.allclose(g[:, :, 2:, 1:], g[:, :, 2:, 1:2])
    averaged = g[:, :, 2:, 1] @ probs - 2.0e-8
    assert np.all((averaged > 0.0) & (averaged < 1.0))
    # Add the same deterministic per-offer amount to both branches
    # to obtain nonnegative observations even with an unbounded wait.
    total = np.zeros(len(rates))
    t = t0
    while t < cut - 1.0e-10:
        k = block(starts, t)
        end = min(cut, 24 * (t // 24) + starts[k + 1])
        total[k] += hot * rates[k] * (disc**t - disc**end) / decay
        t = end
    return g[:, :, 0], 1.0 - averaged, (1.0 - averaged) @ total + 1.0e-6


@njit
def order(a, T, W, ranks, sc, hosp, trans, lo, hi, step, far, caps, shift, H, cut):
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
                # First condition on the true pre-arrival state. The
                # actual queued charge after compensation is at least
                # beta^start on the auxiliary path in expectation.
                phi = disc**t
                endcredit = disc ** (start[j] + 1.0e-8) if due[j] + 1.0e-8 < H else 0.0
                for q in range(len(caps)):
                    offset = phi * shift[q, b]
                    base = offset + phi * caps[q, b, free]
                    if V[0] < t - 1.0e-8:
                        value = base
                    elif v[0] > t + 1.0e-8:
                        value = endcredit
                    else:
                        value = min(base, endcredit)
                    cost[q] += value if accept else min(value, offset)
        if accept:
            insert(v, t, lower_trip)
        insert(V, t, upper_trip)
    return cost


@njit(parallel=True)
def sample(a, lo, hi, step, far, caps, shift, H, cut, seed, n):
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
            shift,
            H,
            cut,
        )
    return ans
