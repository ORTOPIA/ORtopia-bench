"""Stationary one-customer simulation in a size-biased dominating busy period."""

import numpy as np
from numba import njit
from math import sqrt


@njit
def cycle(a, b, lam, S, cdf, rho):
    # Spinal depth -1 denotes an ordinary customer. Zero marks the tagged arrival.
    depth = 0
    while np.random.random() < rho:
        depth += 1
    arrivals = [(0.0, depth)]
    points = [(0.0, 0.0, 0.0)]
    points.pop()
    clock = 0.0
    tag = -1
    j = 0
    bmax = S[-1] + sqrt(a * a + b * b)
    while j < len(arrivals):
        moment, k = arrivals[j]
        if k == 0:
            tag = j
        while True:
            x, y = a * (np.random.random() - 0.5), b * (np.random.random() - 0.5)
            v = np.random.random()
            s = S[0]
            for l in range(1, len(S)):
                if v >= cdf[l - 1]:
                    s = S[l]
            service = s + 2 * sqrt(x * x + y * y)
            if k <= 0 or np.random.random() * bmax <= service:
                break
        points.append((x, y, s))
        next_time = clock + np.random.exponential(1 / lam)
        spine = clock + service * np.random.random() if k > 0 else np.inf
        while next_time < clock + service:
            if spine <= next_time:
                arrivals.append((spine, k - 1))
                spine = np.inf
            arrivals.append((next_time, -1))
            next_time += np.random.exponential(1 / lam)
        if spine < np.inf:
            arrivals.append((spine, k - 1))
        clock += service
        j += 1
    return arrivals, points, tag


def inputs(d):
    a, b = d["sides"]
    lam = d["arrival_rate"]
    S = np.array(d["service_times"])
    p = np.array(d["service_probabilities"])
    assert np.all(np.diff(S) > 0) and d["speed"] == 1
    radius = sqrt(a * a + b * b)
    mean = (
        a * b * radius + 0.5 * a**3 * np.arcsinh(b / a) + 0.5 * b**3 * np.arcsinh(a / b)
    ) / (3 * a * b)
    rho = lam * (p @ S + mean)
    assert rho < 1.0
    return a, b, lam, S, np.cumsum(p), rho
