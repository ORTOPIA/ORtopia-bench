"""More informative observations in the lower relaxation, exact stock clipping in the upper comparison."""

import numpy as np
from math import pi
from scipy.special import comb
from scipy.optimize import minimize_scalar, minimize
from comparisons import distribution


def unweighted(x):
    T = x["periods"]
    W = x["warehouse_units"]
    w = x["disposal"]
    b, h, c, I = [np.array(x[key]) for key in ("shortage", "holding", "shipping", "opening_stock")]
    c -= w
    L, U = x["support"]
    H = U - L
    assert (L, U) == (0.75, 8.5) and min(c) > 0 and min(b - c) > 0
    raw, weights = np.polynomial.legendre.leggauss(T // 2 + 2)
    g = 0.74 * raw
    weights = weights / 2
    prices = []
    signals = []
    # Expose the latent mixture labels of past shocks. These suffice to
    # simulate even the uncensored history with independent randomization.
    for t in range(T):
        q = (1 + g) / 2
        j = np.arange(t + 1)[:, None]
        z = comb(t, j) * q**j * (1 - q) ** (t - j) * weights
        prices.append(z.sum(axis=1))
        signals.append(z @ g / prices[-1])
    P = np.concatenate(prices)
    G = np.concatenate(signals)[:, None]
    final = np.arange(len(P))[:, None] >= len(P) - T
    assert abs(P.sum() - T) < 1.0e-10

    def lb(mult):
        v = c + mult
        prob = np.maximum(0.0, (b - v) / np.where(final, b + h, h + np.maximum(b - v, 0.0)))
        t = 2 * prob / (1 - G + np.sqrt((1 - G) ** 2 + 4 * G * prob))
        y = np.where(v < b, L + H * t, 0)
        y[0] = np.maximum(I, y[0])
        t = np.maximum(0.0, (y - L) / H)
        left = H * ((1 - G) * t * t / 2 + G * t**3 / 3)
        demand = L + H * (0.5 + G / 6)
        costs = b * (demand - y + left) + h * left + v * np.where(final, y, y - left)
        return P @ costs.sum(axis=1) - v @ I + (w - mult) * W

    opt = minimize_scalar(lambda m: -lb(m), bounds=(0.0, max(b)), method="bounded")
    m = max([0.0, opt.x], key=lb)
    lo = lb(m)
    ref = distribution(x)
    y = ref["targets"]

    # Drop the target at the final date by at most L to keep every fill nonnegative.
    def cost(y, z, over):
        loss = lambda q: b @ ((L + U) / 2 - q) + (b + h) @ ((q - L) ** 2 / (2 * H))
        mean = y - (y - L) ** 2 / (2 * H)
        return (
            (T - 1) * loss(y) + loss(z) + w * W + c @ (z - I + (T - 1) * mean) + max(b - c) * over
        )

    def search(arg):
        y = arg[: len(c)]
        z = np.maximum(L, y - arg[len(c) :])
        t = (y - L) / H
        mean = y - H * t * t / 2
        second = L**2 + 2 * L * H * (t - t * t / 2) + H**2 * (t * t - 2 * t**3 / 3)
        var = (T - 1) * np.sum(
            second - mean**2 + (T - 2) * (H * (0.5 * t * t - t**3 / 3)) ** 2 * 0.74**2 / 3
        )
        o = np.sum(z - I + (T - 1) * mean) - W
        return cost(y, z, 0.5 * (o + np.sqrt(o * o + var)))

    opt = minimize(
        search,
        np.r_[y, np.zeros(len(y))],
        method="L-BFGS-B",
        bounds=[(max(t, L), U) for t in I] + [(0.0, L)] * len(I),
        options=dict(maxiter=70),
    )
    y = opt.x[: len(I)]
    z = np.maximum(L, y - opt.x[len(I) :])
    # Fourier series of |Z| on [-B,B], with a uniform tail bound.
    B = max(abs(np.sum(z - I) + (T - 1) * len(I) * L - W), abs(np.sum(z - I + (T - 1) * y) - W)) + 1
    count = 8192
    o = np.sum(z - I + (T - 1) * (y - (y - L) ** 2 / (2 * H))) - W

    def block(n):
        a = 1j * (pi * n / B)[:, None]
        e = np.exp(a * y)
        e0 = np.exp(a * L)
        t = (y - L) / H
        mass = (e - e0) / (a * H)
        moment = (e * t - mass) / (a * H)
        base = mass + e * (1 - t)
        slope = 2 * moment - mass + e * (t - t * t)
        # Integrate the powers of the conditional characteristic function.
        F = np.zeros_like(base)
        for g0, weight in zip(g, weights):
            F += weight * (base + g0 * slope) ** (T - 1)
        cf = F.prod(axis=1) * np.exp(a[:, 0] * (np.sum(z - I) - W))
        return (cf.real / (n * n)).sum()

    terms = sum(block(np.arange(j, j + 512, 2)) for j in range(1, 2 * count, 512))
    absupper = B * (0.5 - 4 / pi**2 * (terms - 1 / (4 * count - 2)))
    over = 0.5 * (o + absupper)
    hi = cost(y, z, over)
    assert over >= max(0.0, o) - 1.0e-6 and min(y - I) >= 0 and min(z - y) >= -L - 1.0e-9
    assert lo < hi and hi < ref["score"][1]
    return dict(
        kind="mixture_clipping_numeric",
        score=[lo - 0.0001, hi + 0.0001],
        policy=dict(target=y, last=z, clip="store order"),
        multiplier=m,
        terms=count,
        overage=over,
    )
