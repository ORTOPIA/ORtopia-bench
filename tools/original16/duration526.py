"""Soft coverage dual for the entire service duration, in continuous geography."""

from common import np
from numba import njit, prange
from math import sqrt, exp, ceil


@njit
def accumulate(hist, mass, prob, flag, b, idx, sign):
    for k in range(len(mass)):
        hist[b, k, flag, idx] += sign * prob * mass[k]


@njit(parallel=True)
def distributions(nodes, origins, mass, hosp, probs, offset, lag, anchors, step, n, scene, hand):
    # Histograms of the travel time before independent exponential phases.
    # Column 0 is a pessimistic single server, column 1 the fastest.
    # Columns 2+ are differences vs a common delay for each service site.
    M = len(origins)
    K = len(mass[0])
    A = len(anchors)
    out = np.zeros((M, A + 2, K, n))
    ref = np.zeros((A, K, 2, n))
    e1 = exp(-step / scene)
    e2 = exp(-step / hand)
    for j in prange(M):
        hist = np.zeros((A + 2, K, 2, n))
        for i in range(len(nodes)):
            x, y, err = nodes[i]
            d = sqrt((origins[j, 0] - x) ** 2 + (origins[j, 1] - y) ** 2)
            early = max(0.0, d - offset - err - 1.0e-9)
            late = d + offset + err + lag + 1.0e-9
            for h in range(len(hosp)):
                flag = int(h > 0)
                a = b = 0.0
                if flag:
                    r = sqrt((hosp[h, 0] - x) ** 2 + (hosp[h, 1] - y) ** 2)
                    a = max(0.0, r - err - 1.0e-9)
                    b = r + err + 1.0e-9
                lo = int((early + a) / step)
                hi = int((late + b) / step) + 1
                w = probs[h]
                accumulate(hist, mass[i], w, flag, 0, hi, 1.0)
                accumulate(hist, mass[i], w, flag, 1, lo, 1.0)
                for l in range(A):
                    q = int((anchors[l] + a) / step)
                    if j == 0:
                        accumulate(ref, mass[i], w, flag, l, q, 1.0)
                    if lo < q:
                        accumulate(hist, mass[i], w, flag, l + 2, lo, 1.0)
                        accumulate(hist, mass[i], w, flag, l + 2, q, -1.0)
        for l in range(A + 2):
            for k in range(K):
                total = fast = slow = extra = 0.0
                for b in range(n):
                    u = hist[l, k, 0, b]
                    v = hist[l, k, 1, b]
                    total += u + v
                    fast = fast * e1 + u
                    slow = slow * e1 + v
                    extra = extra * e2 + v
                    out[j, l, k, b] = total - fast - (hand * extra - scene * slow) / (hand - scene)
    return out, ref


def boxes(c, m, speed):
    r = (np.arange(m) + 0.5) / m
    i, j = np.meshgrid(r, r)
    y = c[:, None, :2] + np.column_stack([i.ravel(), j.ravel()]) * (c[:, None, 2:] - c[:, None, :2])
    err = np.linalg.norm(c[:, 2:] - c[:, :2], axis=1) / 2 / m
    return np.column_stack([y.reshape(-1, 2), np.repeat(err, m * m)]) / speed


def law(a, p, resolution):
    t, deadline, speed, disc, lag, scene, hand, transport = a[0][:8]
    _, _, w, h = p["arrival"]["region"]["rectangles"][0]
    assert scene > 0 and abs(hand - scene) > 0.01
    m = int(ceil(resolution / np.sqrt(len(a[3]))))
    nodes = boxes(a[3], m, speed)
    weight = np.diff(a[4], axis=1, prepend=0.0).repeat(m * m, axis=1) / m**2
    mass = np.ascontiguousarray(weight.T)
    origins = boxes(np.array([[0.0, 0.0, w, h]]), resolution, speed)
    far = np.hypot(w, h) / speed
    assert all(np.min(x) >= 0 and np.max(x - [w, h]) <= 1.0e-9 for x in [a[5], a[6], a[8]])
    step = 0.005
    n = 1024
    anchors = np.array([0.05, 0.075, 0.1, 0.125, 0.16, 0.20, 0.26, 0.33])
    assert 2 * far + lag + 0.25 < n * step
    prob = np.r_[1 - transport, transport * np.diff(a[7], prepend=0.0)]
    assert np.all(prob >= 0) and abs(prob.sum() - 1.0) < 1.0e-10
    low = np.ones(n)
    gain = np.zeros((1 + len(anchors), mass.shape[1], n))
    for start in range(0, len(origins), 160):
        out, ref = distributions(
            nodes,
            origins[start : start + 160, :2],
            mass,
            np.vstack([[0.0, 0.0], a[6] / speed]),
            prob,
            origins[0, 2],
            lag,
            anchors,
            step,
            n,
            scene,
            hand,
        )
        low = np.minimum(low, out[:, 0].min(axis=(0, 1)))
        gain = np.maximum(gain, out[:, 1:].max(axis=0))
    times = np.arange(n) * step
    u = np.exp(-times / scene)
    v = np.exp(-times / hand)
    base = np.zeros_like(gain)
    for l in range(len(anchors)):
        for k in range(mass.shape[1]):
            base[l + 1, k] = (
                np.convolve(ref[l, k, 0], 1 - u)[:n]
                + np.convolve(ref[l, k, 1], 1 - (hand * v - scene * u) / (hand - scene))[:n]
            )
    c = len(a[8])
    high = np.ones((mass.shape[1], c + 1, n))
    for k in range(1, c + 1):
        # A high CDF gives a short trip. Include one queued ambulance
        # with any arrival block in the upper CDF for each free count.
        bound = (base + k * gain).min(axis=0)
        high[:, k] = np.clip(
            np.maximum(bound, (base + gain).min(axis=0).max(axis=0)) + 1.0e-7, 0.0, 1.0
        )
    low = np.maximum.accumulate(np.maximum(0.0, low - 1.0e-7))
    high = np.minimum.accumulate(high[:, :, ::-1], axis=2)[:, :, ::-1].copy()
    assert np.all(low <= high + 1.0e-9)
    return low, high, step, far + lag + 1.0e-8
