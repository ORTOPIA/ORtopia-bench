"""An order-sensitive travel lower bound on adjacent arrivals."""

from math import sqrt, exp, expm1
import numpy as np
from numba import njit, prange
from common import sha
from overlap527 import prices, mean_box
from occupation527 import moment


@njit
def ramp(rate, h, start, decay, limit):
    # Integral against rate exp(-rate t) of min(limit,(start-decay*t)+).
    stop = min(h, start / decay)
    if stop <= 0 or limit <= 0:
        return 0.0
    cut = max(0.0, min(stop, (start - limit) / decay))
    dt = stop - cut
    return -limit * expm1(-rate * cut) + exp(-rate * cut) * (
        -(start - decay * stop) * expm1(-rate * dt) + decay * (dt + expm1(-rate * dt) / rate)
    )


@njit
def loss(d, e, D, R, h, lam, si, sj, wi, wj):
    # If g<R+d both jobs must wait at the second arrival. Integrate
    # the smaller excess cost over g, including both possible orders.
    x = max(0.0, d + D - e)
    y = max(0.0, e + D - d)
    a = wj * si
    b = wi * sj
    m = min(a, b)
    cap = b - m + wi * y
    floor = min(cap, a - m)
    extra = min(cap - floor, wj * x)
    stop = min(d, max(h - R, 0.0))
    value = -(floor + extra) * expm1(-lam * min(R, h))
    if stop > 0:
        value += exp(-lam * R) * (
            -floor * expm1(-lam * stop) + ramp(lam, stop, wj * x, 2 * wj, cap - floor)
        )
    return max(0.0, value)


@njit(parallel=True)
def moments(xs, ys, nodes, h, lam, s, w):
    # Index 0 is the size-biased service stratum. Other rows are
    # arbitrary non-service positions, evaluated with common draws.
    out = np.zeros((len(xs) + 1, 2))
    for k in prange(len(xs) + 1):
        val = sq = 0.0
        for l in range(len(nodes)):
            a, b, c, d, D, u, v, r, i1, i2 = nodes[l]
            if k:
                u = xs[k - 1]
                v = ys[k - 1]
                r = 0.0
            i = int(i1)
            j = int(i2)
            z = loss(
                sqrt((a - u) ** 2 + (b - v) ** 2),
                sqrt((c - u) ** 2 + (d - v) ** 2),
                D,
                r,
                h,
                lam,
                s[i],
                s[j],
                w[i],
                w[j],
            )
            val += z
            sq += z * z
        out[k, 0] = val / len(nodes)
        out[k, 1] = sq / len(nodes)
    return out


def draw(d, n, seed):
    a, b = d["sides"]
    u = np.random.default_rng(seed).random((n, 10))
    x, y, z, t, h, k = (u[:, :6] - 0.5).T * np.array([a, b, a, b, a, b])[:, None]
    s = np.asarray(d["service_times"])
    p = np.asarray(d["service_probabilities"])
    levels = np.cumsum(p * s) / (p @ s)
    r = s[np.searchsorted(levels, u[:, 6])] * u[:, 7]
    marks = np.searchsorted(p.cumsum(), u[:, 8:])
    return np.ascontiguousarray(
        np.column_stack((x, y, z, t, np.hypot(x - z, y - t), h, k, r, marks))
    )


def endpoints(stats, n, alpha):
    # Markov on prod(1+eta X)/(1+eta E[X]) and log(1+z)>=z-z^2/2.
    eta = np.array([0.0125, 0.025, 0.05, 0.1, 0.2, 0.4])[:, None]
    logtest = (
        eta * stats[:, 0] - 0.5 * eta**2 * stats[:, 1] + np.log(alpha / (len(stats) * len(eta))) / n
    )
    return np.maximum(0.0, (np.expm1(logtest) / eta).max(axis=0) - 1.0e-8)


def bound(d, old, h, n, grid, seed, retain, alpha, extra, save):
    pair = old["travel_bound"]["mean_pair"]
    a, b = d["sides"]
    lam = d["arrival_rate"]
    p, s = map(np.asarray, (d["service_probabilities"], d["service_times"]))
    w = prices(p, s, lam)
    rho = lam * (p @ s)
    center = 4 * mean_box(a / 2, b / 2) / (a * b)
    c = lam * (p @ (s * s)) / 2 + rho * pair + (1.0 - rho) * center
    base = p @ s + (p @ w) * c
    nodes = draw(d, n, seed)
    x, y = np.meshgrid(np.linspace(0.0, a / 2, grid + 1), np.linspace(0.0, b / 2, grid + 1))
    x = x.ravel()
    y = y.ravel()
    premium = (
        sum(moment(a / 2 + i * x, b / 2 + j * y) for i in [-1, 1] for j in [-1, 1]) / (a * b)
        - center
    )
    # Select from the right of each run of short gaps.
    prob = 1 / (2.0 - exp(-lam * h))
    diff = np.abs(w[:, None] * s - w * s[:, None])
    lip = 2 * (p @ np.maximum(w[:, None], w) @ p) * (-np.expm1(-lam * h)) + lam * 0.5 * (
        p @ diff @ p
    )
    factor = retain * (p @ w)
    # The derivative of the expected loss shifts with two rectangular
    # uniforms. Their joint L1 variation along a side of length a is <=4 dx/a.
    pad = (4 * lip * prob + 2 * factor) * (a + b) / (32 * grid**2)

    stats = moments(x, y, nodes, h, lam, s, w)
    np.save(save, stats, allow_pickle=False)
    ep = endpoints(stats, n, alpha)
    lb = max(0.0, np.min(factor * premium + prob * ep[1:]) - pad)
    rest = (1 - rho) * lb + rho * prob * ep[0]
    L = base + (1 - retain) * (p @ w) * extra + rest - 2.0e-6
    assert L < old["score"][1]
    return dict(
        lower=L,
        unavoidable=rest,
        service=ep[0],
        base=base,
        free=lb,
        grid=grid,
        n=n,
        h=h,
        seed=seed,
        retain=retain,
        alpha=alpha,
        selection=prob,
        premium=extra,
        interpolation_pad=pad,
        stats_sha256=sha(save.read_bytes()),
    )
