"""Spatially varying response credits and randomized origin interpolation."""

from common import np
from duration526 import boxes
from numba import njit, prange
from math import exp, sqrt, ceil


@njit
def deposit(hist, flag, r, w):
    # Prior left shift pays the exponential moment of unbiased rounding.
    b = int(r)
    f = r - b
    hist[flag, b] += w * (1 - f)
    hist[flag, b + 1] += w * f


@njit(parallel=True)
def profiles(nodes, origins, mass, hosp, prob, var, span, radii, step, n, scene, hand):
    # Delay shifted left for origin interpolation and within-bin rounding.
    M = len(origins)
    K = len(mass[0])
    A = radii.shape[1]
    out = np.zeros((M, A + 1, K, n))
    e1 = exp(-step / scene)
    e2 = exp(-step / hand)
    for j in prange(M):
        hist = np.zeros((A + 1, K, 2, n))
        for i in range(len(nodes)):
            x, y, err = nodes[i]
            d = sqrt((origins[j, 0] - x) ** 2 + (origins[j, 1] - y) ** 2)
            # Any true origin is within span of this vertex. If the
            # denominator is small, use the finite square-root bound.
            q = max(0.0, d - span - err)
            move = sqrt(q * q + var) - q + var / (2 * scene)
            # If a raw shift is negative for one vertex of a cell, use
            # zero for every vertex there to keep the exponential bound.
            cutoff = err + span + sqrt(var) + var / (2 * scene) + 2.0e-9
            early = 0.0 if d <= cutoff else d - err - move - 1.0e-9
            for h in range(len(hosp)):
                flag = int(h > 0)
                r = 0.0
                if flag:
                    r = max(0.0, sqrt((hosp[h, 0] - x) ** 2 + (hosp[h, 1] - y) ** 2) - err - 1.0e-9)
                # Negative shifted delays are allowed. The histogram
                # origin is -step, so column 1 evaluates the true time 0.
                s = 1.0 + (early + r - step * step / (8 * scene)) / step
                for k in range(K):
                    w = prob[h] * mass[i, k]
                    deposit(hist[0, k], flag, s, w)
                    for l in range(A):
                        if early < radii[i, l, k]:
                            u = 1.0 + (radii[i, l, k] + r - step * step / (8 * scene)) / step
                            deposit(hist[l + 1, k], flag, s, w)
                            deposit(hist[l + 1, k], flag, u, -w)
        for l in range(A + 1):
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
    return out


@njit
def reference(nodes, mass, hosp, prob, radii, step, n, scene, hand):
    K = len(mass[0])
    A = radii.shape[1]
    hist = np.zeros((A + 1, K, 2, n))
    for i in range(len(nodes)):
        x, y, err = nodes[i]
        for h in range(len(hosp)):
            r = 0.0
            if h > 0:
                r = max(0.0, sqrt((hosp[h, 0] - x) ** 2 + (hosp[h, 1] - y) ** 2) - err - 1.0e-9)
            for k in range(K):
                for l in range(A):
                    u = 1.0 + (radii[i, l, k] + r - step * step / (8 * scene)) / step
                    deposit(hist[l + 1, k], int(h > 0), u, prob[h] * mass[i, k])
    return hist


def candidates(a, nodes, mass, width, height):
    from scipy.ndimage import gaussian_filter
    from scipy.interpolate import RegularGridInterpolator

    c = len(a[8])
    speed = a[0][2]
    spec = [
        (0.44, 0.0),
        (0.54, 0.0),
        (0.65, 0.0),
        (0.80, 0.0),
        (1.0, 0.0),
        (1.25, 0.0),
        (0.52, 0.30),
        (0.68, 0.30),
        (0.85, 0.30),
        (1.09, 0.30),
    ]
    scales = []
    for k in range(mass.shape[1]):
        W = np.histogram2d(
            *nodes[:, :2].T, bins=(40, 40), range=((0, width), (0, height)), weights=mass[:, k]
        )[0]
        s = gaussian_filter(W, (3.1, 4.0), mode="constant") * 1600
        xx = (np.arange(40) + 0.5) / 40.0
        field = RegularGridInterpolator((xx, xx), s, bounds_error=False, fill_value=None)(
            nodes[:, :2] / [width, height]
        )
        scales.append(np.clip(field, 0.24, 4.0))
    density = np.array(scales).T
    scale = sqrt(width * height / np.pi) * sqrt(3.0 / c)
    return np.ascontiguousarray(
        np.stack([np.minimum(0.42, scale * z * density ** (-q)) for z, q in spec], axis=1)
    )


def law(a, p, grid, resolution, old):
    speed = a[0][2]
    scene, hand, transport = a[0][5:8]
    _, _, w, h = p["arrival"]["region"]["rectangles"][0]
    width, height = w / speed, h / speed
    m = int(ceil(resolution / np.sqrt(len(a[3]))))
    nodes = boxes(a[3], m, speed)
    weight = np.diff(a[4], axis=1, prepend=0.0).repeat(m * m, axis=1) / m**2
    mass = np.ascontiguousarray(weight.T)
    x, y = np.meshgrid(np.linspace(0.0, width, grid + 1), np.linspace(0.0, height, grid + 1))
    origins = np.column_stack([x.ravel(), y.ravel()])
    span = np.hypot(width, height) / grid
    step = float(old["step"])
    n = old["hi"].shape[-1] + 1
    assert 2 * max(np.hypot(width, height), 0.42) + 0.1 < n * step
    radii = candidates(a, nodes, mass, width, height)
    prob = np.r_[1 - transport, transport * np.diff(a[7], prepend=0.0)]
    H = np.vstack([[0.0, 0.0], a[6] / speed])
    gain = np.zeros((1 + radii.shape[1], mass.shape[1], n))
    for start in range(0, len(origins), 96):
        out = profiles(
            nodes,
            origins[start : start + 96],
            mass,
            H,
            prob,
            span**2 / 4,
            span,
            radii,
            step,
            n,
            scene,
            hand,
        )
        gain = np.maximum(gain, out.max(axis=0))
    hist = reference(nodes, mass, H, prob, radii, step, n, scene, hand)
    times = np.arange(n) * step
    u = np.exp(-times / scene)
    v = np.exp(-times / hand)
    base = np.zeros_like(gain)
    for l in range(1, len(base)):
        for k in range(mass.shape[1]):
            base[l, k] = (
                np.convolve(hist[l, k, 0], 1 - u)[:n]
                + np.convolve(hist[l, k, 1], 1 - (hand * v - scene * u) / (hand - scene))[:n]
            )
    hi = old["hi"].copy()
    for k in range(1, len(a[8]) + 1):
        bound = np.minimum.accumulate((base + k * gain).min(0)[:, 1:][:, ::-1], axis=1)[:, ::-1]
        hi[:, k] = np.minimum(
            hi[:, k], np.maximum(bound, hi[:, 1].max(0) if k > 1 else bound.max(0)) + 2.0e-7
        )
    hi = np.maximum.accumulate(hi[:, 1:], axis=1)
    return np.concatenate([old["hi"][:, :1], hi], axis=1)
