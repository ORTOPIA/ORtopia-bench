"""Discounted reflected diffusion bounds with continuous bang-bang controls."""

import numpy as np
from scipy.optimize import brentq, minimize
from math import sqrt, cosh, sinh, exp


def one(x, h, c, v, r, U, start=0.0, length=None):
    H = h / r
    assert h > 0 and v > 0 and 0 < c < H and 0 <= start < H
    k = sqrt(2 * r / v)
    lam = 2 * r / (sqrt(U * U + 2 * r * v) + U)
    if start >= c:
        assert length is None
        level = 0.0
        slope = lam * (H - start)
        c0 = start
    else:
        c0 = c
        if length is None:
            slope = lam * (H - c)
        else:
            g = (sqrt(U * U + 2 * r * v) + U) / v

            def F(t):
                return (g * exp(lam * t) + lam * exp(-g * t)) / (lam + g)

            def D(t):
                return g * lam * (exp(lam * t) - exp(-g * t)) / (lam + g)

            cap = H - (H - c) / F(length)
            slope = (H - cap) * D(length)
        level = brentq(
            lambda t: H - (H - c) * cosh(k * t) - slope / k * sinh(k * t) - start,
            0,
            200 / k,
            xtol=1e-14,
        )
    t = x - level
    if t < 0:
        w = H + (c - H) * cosh(k * t) + slope / k * sinh(k * t)
        deriv = k * (c - H) * sinh(k * t) + slope * cosh(k * t)
    elif length is None:
        w = H + (c0 - H) * exp(-lam * t)
        deriv = lam * (H - c0) * exp(-lam * t)
    elif t <= length:
        w = H - (H - cap) * F(length - t)
        deriv = (H - cap) * D(length - t)
    else:
        b = level + length
        return (h * b + U * (c - cap)) / r + cap * (x - b), level, cap
    return (
        (h * x + v * deriv / 2 + U * min(0, c - w)) / r,
        level,
        (cap if length is not None else H),
    )


def solve530(x, i):
    p = x["parameters"]
    r = p["discount_rate"]
    R = p["derived"]["reflection_matrix"]
    assert not any(p["boundary_penalty_coefficients"]) and not any(x["lo"])
    probs = np.array([-row[0] for row in R[1:]])
    assert R[0][0] == 1 and all(probs >= 0) and min(x["hi"]) > 0
    assert all(R[a][b] == int(a == b) for a in range(x["d"]) for b in range(1, x["d"]))
    a = list(
        zip(
            p["initial_state"],
            p["holding_cost_coefficients"],
            p["action_cost_coefficients"],
            np.diag(p["derived"]["covariance_matrix"]),
            [r] * x["d"],
            x["hi"],
        )
    )
    singles = [one(*z) for z in a]
    upper = sum(v[0] for v in singles)

    def lower(t):
        subs = [one(*args, length=L) for args, L in zip(a[1:], t)]
        start = probs @ np.array([v[2] for v in subs])
        return sum(z[0] for z in subs) + one(*a[0], start=start)[0]

    if len(a) > 1:
        opt = minimize(
            lambda t: -lower(t),
            np.full(len(probs), 0.35),
            bounds=[(0.0, 2.0)] * len(probs),
            method="L-BFGS-B",
        )
        low = lower(opt.x)
    else:
        low = upper
    return dict(
        kind="reflected_diffusion_bounds",
        score=[float(low - 1.0e-7), float(upper + 1.0e-7)],
        policy=dict(thresholds=[float(z[1]) for z in singles]),
        dual_lengths=opt.x if len(a) > 1 else [],
    )
