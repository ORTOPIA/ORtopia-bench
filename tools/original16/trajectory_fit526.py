"""Fit the return-trajectory policy and independently evaluate its admissible paths."""

from common import np
from fleet526 import stream, path
from numba import njit, prange


@njit(parallel=True)
def compare(a, choices, w, H, seed, n):
    out = np.empty((n, len(choices) + 1))
    for i in prange(n):
        np.random.seed(seed + i)
        size = int(np.max(a[2]) * H * 1.25) + 128
        while True:
            arr = stream(a, np.random.exponential(1.0, size), np.random.random((size, 4)), H)
            if len(arr):
                break
            size *= 2
        count = 2 * (len(arr) + len(a[8]) + 2)
        s = np.random.exponential(1.0, count)
        r = np.random.random(count)
        out[i, 0] = path(a, w, arr, s, r, H)[0]
        for j in range(len(choices)):
            out[i, j + 1] = path(a, choices[j], arr, s, r, H)[0]
    return out
