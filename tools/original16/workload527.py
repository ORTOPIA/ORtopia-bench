"""Evaluate a fixed route policy with centered compulsory-return workload."""

from common import np
from tagged527 import cycle, inputs
from search527 import dispatch
from overlap527 import mean_box
from numba import njit, prange
from math import sqrt


@njit(parallel=True)
def draws(pars, w, seed, blocks):
    rows = np.empty((blocks * 512, 3))
    for i in prange(blocks):
        np.random.seed(seed + i)
        for j in range(512):
            arr, pts, tag = cycle(*pars)
            x, y, s = pts[tag]
            W = -arr[tag][0]
            for k in range(tag):
                u, v, d = pts[k]
                W += d + 2 * sqrt(u * u + v * v)
            value = dispatch(arr, pts, tag, w)
            rows[512 * i + j, 0] = value
            rows[512 * i + j, 1] = s + sqrt(x * x + y * y)
            rows[512 * i + j, 2] = max(W, 0.0)
    return rows


def means(d):
    a, b, lam, S, cdf, rho = inputs(d)
    p = np.array(d["service_probabilities"])
    r = 4 * mean_box(a / 2, b / 2) / (a * b)
    B2 = p @ (S * S) + 4 * (p @ S) * r + (a * a + b * b) / 3
    return p @ S + r, lam * B2 / (2 * (1.0 - rho))
