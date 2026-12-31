"""Continuous-time policies. The numerical quadrature and policy classes belong to solvers."""

from math import exp, sqrt, pi
import numpy as np
from scipy.special import ndtr
from scipy.optimize import minimize
from scipy.integrate import quad


def solve531(x, i):
    p = x["parameters"]
    r = p["discount_rate"]
    lag = p["lead_time"]
    initial = p["initial_profile"]
    z = initial["initial_content"]
    arrivals = initial["receipts"]
    mu = p["brownian_drift"]
    sigma = sqrt(p["brownian_variance_rate"])
    neg = p["holding_cost"]["negative_slope"]
    pos = p["holding_cost"]["positive_slope"]
    # An order at any of these real times remains an admissible process for all t.
    dates = np.array([0.0, lag * 0.25, lag * 0.75, lag, 1.5 * lag, 2 * lag, 3 * lag, 5 * lag])
    apply = np.r_[dates + lag, dates]
    sign = np.r_[np.ones_like(dates), -np.ones_like(dates)]
    fee = np.r_[
        np.exp(-r * dates) * p["upward_unit_cost"], np.exp(-r * dates) * p["downward_unit_cost"]
    ]
    cuts = sorted(set([0.0, *apply, *[a["due_time"] for a in arrivals], np.inf]))
    intervals = list(zip(cuts[:-1], cuts[1:]))

    def level(t):
        return z + sum(a["amount"] for a in arrivals if a["due_time"] <= t)

    # Quadrature nodes for finding the best impulse sizes. Last integral maps [0,1) to infinity.
    nodes, weights = np.polynomial.legendre.leggauss(40)
    nodes = (nodes + 1) / 2
    weights = weights / 2
    t = []
    w = []
    for left, right in intervals:
        if np.isinf(right):
            t.extend(left + nodes / (1 - nodes))
            w.extend(weights / (1 - nodes) ** 2)
        else:
            t.extend(left + (right - left) * nodes)
            w.extend((right - left) * weights)
    t = np.array(t)
    w = np.array(w) * np.exp(-r * t)
    A = (t[:, None] >= apply) * sign
    base = np.array([level(u) for u in t]) + mu * t
    sd = sigma * np.sqrt(t)

    def fit(q):
        m = base + A @ q
        f = m / sd
        grad = pos * ndtr(f) - neg * ndtr(-f)
        cost = (pos + neg) * sd * np.exp(-f * f / 2) / sqrt(2 * pi) + m * grad
        return w @ cost + fee @ q, A.T @ (w * grad) + fee

    result = minimize(
        fit,
        np.zeros(len(fee)),
        method="L-BFGS-B",
        jac=True,
        bounds=[(0, None)] * len(fee),
        options={"gtol": 1e-10, "ftol": 1e-14},
    )
    if not result.success:
        raise RuntimeError(result.message)

    def independent(q):
        total = q @ fee
        error = 0.0
        for left, right in intervals:
            offset = level(left) + np.dot(q, (apply <= left) * sign)

            def cost(t):
                m = offset + mu * t
                sd = sigma * sqrt(t)
                y = m / sd
                return exp(-r * t) * (
                    (pos + neg) * sd * exp(-y * y / 2) / sqrt(2 * pi)
                    + m * (pos * ndtr(y) - neg * ndtr(-y))
                )

            value, err = quad(cost, left, right, epsabs=1e-10, epsrel=1e-10)
            total += value
            error += err
        return total, error

    score, err = independent(result.x)
    baseline, _ = independent(np.zeros(len(fee)))
    assert score <= baseline + 1e-7 and min(result.x) >= 0
    return dict(
        kind="continuous_policy_integral",
        score=score,
        policy=dict(
            order_times=dates,
            upward=result.x[: len(dates)],
            downward=result.x[len(dates) :],
            after_last_order="no further adjustments",
        ),
        no_action_cost=baseline,
        quad_error_estimate=err,
        fit_residual=abs(score - result.fun),
    )
