"""Replay the submitted policy independently of its optimality claim."""

from fractions import Fraction
import numpy as np


def evaluate(x, p):
    n = x["sample_count"]
    unit = x["tick_denominator"]
    rng = np.random.Generator(np.random.PCG64(x["seed"]))
    cum = np.cumsum(x["mass_units"])
    draw = rng.integers(0, int(cum[-1]), n)
    sampled = np.asarray(x["atom_centers"])[
        np.searchsorted(cum, draw, side="right")
    ] * unit + rng.integers(-unit // 2, unit // 2, n)
    s, counts = np.unique(sampled, return_counts=True)
    q = p["witness"]["order_ticks"]
    b, h = x["underage"], x["overage"]
    if type(q) is not int:
        raise ValueError("Order ticks must be an integer")
    s = s.astype(object)
    less = int(sum(counts[s < q]))
    le = int(sum(counts[s <= q]))
    subgrad_right = (b + h) * le - b * n
    subgrad_left = (b + h) * less - b * n
    z = np.maximum(h * (q - s), b * (s - q))
    num = int(np.dot(counts, z))
    obj = Fraction(num, n * unit)
    # Sum the two arithmetic progressions of exact underage / overage costs by endpoints.
    test = Fraction()
    for center, w in zip(x["atom_centers"], x["mass_units"]):
        lo = center * unit - unit // 2
        hi = lo + unit - 1
        k = max(0, min(hi, q) - lo + 1)
        j = max(0, hi - max(lo, q + 1) + 1)
        twoloss = h * k * (2 * (q - lo) - k + 1) + b * j * (2 * (hi - q) - j + 1)
        test += Fraction(w * twoloss, 2 * int(cum[-1]) * unit**2)
    nv = len(s) + 1
    nr = 2 * len(s)
    return decision(
        float(obj),
        q >= 0,
        subgrad_right >= 0 and (q == 0 or subgrad_left <= 0),
        Fraction(p["witness"]["empirical_cost_exact"]) == obj
        and Fraction(p["witness"]["true_policy_cost_exact"]) == test,
        nv,
        nr,
        "Order must be nonnegative",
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
