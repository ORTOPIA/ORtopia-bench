"""Conservative coverage of a caller with up to k reachable disks."""

from math import ceil
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack


def matrix(d, n=72):
    p = d["parameters"]
    arrival = p["arrival"]
    _, _, a, b = arrival["region"]["rectangles"][0]
    speed = p["travel"]["feature_time"]["speed"]
    radius = p["response_threshold"] * speed
    m = ceil(n * b / a)
    xx, yy = np.meshgrid((np.arange(n) + 0.5) * a / n, (np.arange(m) + 0.5) * b / m)
    x = xx.ravel()
    y = yy.ravel()
    radius += 0.5 * np.hypot(a / n, b / m) + 1.0e-9
    rows = []
    for cell in arrival["subregions"]:
        assert len(cell["rectangles"]) == 1
        x0, y0, x1, y1 = cell["rectangles"][0]
        assert 0 <= x0 < x1 <= a + 1.0e-11 and 0 <= y0 < y1 <= b + 1.0e-11
        area = np.zeros_like(x)
        # Sum horizontal slices with chord width at the nearest ordinate.
        for j in range(30):
            low = y0 + (y1 - y0) * j / 30
            high = y0 + (y1 - y0) * (j + 1) / 30
            dist = np.maximum(0.0, np.maximum(low - y, y - high))
            r = np.sqrt(np.maximum(0.0, radius**2 - dist**2))
            area += np.maximum(0.0, np.minimum(x + r, x1) - np.maximum(x - r, x0))
        rows.append(np.minimum(1.0, area / (30 * (x1 - x0))))
    return np.array(rows).T


def improve(d, old):
    p = d["parameters"]
    arr = p["arrival"]
    cells = np.array([q["rectangles"][0] for q in arr["subregions"]])
    mass = np.array(arr["intensity"]["densities"]) * np.prod(cells[:, 2:] - cells[:, :2], axis=1)
    mass /= mass.sum(axis=1, keepdims=True)
    cov = matrix(d)
    A = hstack((csr_matrix(cov), -np.ones((len(cov), 1)))).tocsr()
    new = old.copy()
    for i, w in enumerate(mass):
        for k in range(1, min(len(new[i]), 7)):
            sol = linprog(
                np.r_[-np.ones(len(w)), k],
                A_ub=A,
                b_ub=np.zeros(A.shape[0]),
                bounds=[(0.0, u) for u in w] + [(0.0, 1.0)],
                method="highs",
            )
            if not sol.success:
                continue
            # Reevaluate a clipped dual feasible vector with a fresh max.
            v = np.clip(sol.x[:-1], 0.0, w)
            new[i, k] = min(new[i, k], k * np.max(cov @ v) + np.sum(w - v) + 1.0e-7)
            if new[i, k] >= 1.0:
                break
    return np.maximum.accumulate(new[:, 1:], axis=1)
