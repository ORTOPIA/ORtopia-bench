"""Replay the submitted policy independently of its optimality claim."""

from math import exp, sqrt, pi, erfc
from statistics import NormalDist
from fractions import Fraction
import numpy as np


def evaluate(x, p):
    n = x["cells"]
    D = x["loss_denominator"]
    a = Fraction(x["tail"])
    af = float(a)
    mu = x["loss_mean"]
    sd = x["loss_sd"]
    q = Fraction(p["witness"]["threshold_exact"])
    nd = NormalDist()
    grid = np.fromiter(
        (round(D * (mu + sd * nd.inv_cdf(1 - af + af * (j + 0.5) / n))) for j in range(n)),
        dtype=np.int64,
        count=n,
    )
    # Compare integer ticks against the exact rational cut without floating point classification.
    lim = (q * D).__floor__()
    mask = grid <= lim
    k = int(mask.sum())
    summed = int(np.sum(grid[mask]))
    cost = (k * q - Fraction(summed, D)) * a / n
    root = p["witness"]["gaussian_equation_41_numerical_root"]
    zn = nd.inv_cdf(1 - af)
    zr = (root - mu) / sd
    f = (root - mu) * (0.5 * erfc(zn / sqrt(2)) - 0.5 * erfc(zr / sqrt(2))) + sd * (
        exp(-zr * zr / 2) - exp(-zn * zn / 2)
    ) / sqrt(2 * pi)
    budget = Fraction(x["budget"])
    consistent = k == p["witness"]["active_atoms"] and abs(f - float(budget)) < 1e-10 * max(
        1.0, float(budget)
    )
    return decision(
        float(q),
        np.all(grid[1:] > grid[:-1]) and cost <= budget,
        cost == budget and k >= 1,
        consistent,
        n + 1,
        n + 1,
        "Transport budget exceeded",
    )


def decision(value, feasible, optimal, consistent, variables, constraints, violation, optimum=None):
    return dict(
        attained=value,
        feasible=bool(feasible),
        consistent=bool(consistent),
        optimal=None if optimal is None else bool(optimal),
        variables=variables,
        constraints=constraints,
        violation=violation,
        optimum=optimum,
    )
