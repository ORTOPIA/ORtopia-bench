"""Fractional maximum coverage with separate turnout and mobile budgets."""

from common import np
from fleet526 import inputs
from scipy.optimize import linprog
from numba import njit, prange
from math import sqrt, ceil


@njit(parallel=True)
def disks(xy, cells, radius, slices):
    M = np.zeros((len(xy), len(cells)))
    for j in prange(len(xy)):
        x, y = xy[j]
        for i in range(len(cells)):
            a, b, c, d = cells[i]
            dx = max(a - x, x - c, 0.0)
            dy = max(b - y, y - d, 0.0)
            if dx**2 + dy**2 >= radius**2:
                continue
            if max(abs(a - x), abs(c - x)) ** 2 + max(abs(b - y), abs(d - y)) ** 2 <= radius**2:
                M[j, i] = 1.0
                continue
            bottom = max(b, y - radius)
            step = (min(d, y + radius) - bottom) / slices
            val = 0.0
            for r in range(slices):
                lo = bottom + step * r
                h = max(lo - y, y - lo - step, 0.0)
                span = sqrt(max(0.0, radius * radius - h * h))
                val += max(0.0, min(x + span, c) - max(x - span, a))
            M[j, i] = min(1.0, step * val / ((c - a) * (d - b)))
    return M


def refine_cells(a):
    m = max(1, int(ceil(sqrt(144 / len(a[3])))))
    rect = np.array(
        [
            [
                x + (xx - x) * i / m,
                y + (yy - y) * j / m,
                x + (xx - x) * (i + 1) / m,
                y + (yy - y) * (j + 1) / m,
            ]
            for x, y, xx, yy in a[3]
            for i in range(m)
            for j in range(m)
        ]
    )
    weights = np.diff(a[4], prepend=0.0, axis=1).repeat(m * m, axis=1) / m**2
    return rect, weights


def solve_dual(mobile, base, w, k, free):
    # At most free of the k disks can move. Every base disk is also
    # contained in a mobile disk centered at that base.
    use = np.arange(0, len(mobile), max(1, len(mobile) // 96))
    for step in range(18):
        A = np.vstack(
            (
                np.column_stack((mobile[use], -np.ones(len(use)), np.zeros(len(use)))),
                np.column_stack((base, np.zeros(len(base)), -np.ones(len(base)))),
            )
        )
        res = linprog(
            np.r_[-np.ones(len(w)), free, k - free],
            A_ub=A,
            b_ub=np.zeros(len(A)),
            bounds=[(0.0, v) for v in w] + [(0.0, 1.0), (0.0, 1.0)],
            method="highs-ds",
        )
        if not res.success:
            return w.copy()
        v = np.clip(res.x[:-2], 0.0, w)
        if free == 0:
            break
        z = mobile @ v
        if max(z) < res.x[-2] + 2.0e-6:
            break
        idx = np.argpartition(z, -20)[-20:]
        use = np.union1d(use, idx)
    return v


def joint(d, old, n=152):
    a = inputs(d)
    p = d["parameters"]
    C = p["fleet_size"]
    _, _, mx, my = p["arrival"]["region"]["rectangles"][0]
    lag = a[0][4]
    dt = a[0][1]
    speed = a[0][2]
    m = ceil(n * my / mx)
    x, y = np.meshgrid(mx * (np.arange(n) + 0.5) / n, my * (np.arange(m) + 0.5) / m)
    centers = np.column_stack((x.ravel(), y.ravel()))
    cells, mass = refine_cells(a)
    assert np.allclose(mass.sum(1), 1.0)
    B = disks(a[5], cells, speed * (dt - lag) + 1.0e-7, 64)
    M = disks(centers, cells, speed * dt + 0.5 * np.hypot(mx / n, my / m) + 1.0e-7, 32)
    U = np.ones((len(mass), C + 1, C + 1))
    for b, w in enumerate(mass):
        # Reevaluate every dual candidate on the full cover. A solver
        # tolerance or early stop can only affect the quality.
        U[b] = old[b, :, None]
        for k in range(1, min(C, 7) + 1):
            for free in sorted({0, k, k // 2}, reverse=True):
                if k >= 5 and free < k and C > 8:
                    continue
                v = solve_dual(M, B, w, k, free)
                base = np.max(B @ v)
                mob = max(base, np.max(M @ v))
                i, j = np.indices((C + 1, C + 1))
                offered = (w - v).sum() + i * base + np.minimum(i, j) * (mob - base) + 2.0e-7
                U[b] = np.minimum(U[b], offered)
        U[b] = np.maximum.accumulate(U[b], axis=0)
    # columns 0..C retain old caps for compatibility
    return np.column_stack((old, U.reshape(len(mass), -1)))
