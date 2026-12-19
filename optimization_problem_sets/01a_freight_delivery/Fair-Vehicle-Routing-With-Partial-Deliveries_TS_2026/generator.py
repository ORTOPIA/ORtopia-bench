#!/usr/bin/env python3
"""P0462 · 车辆路线选择与部分配送规划问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from fractions import Fraction
from functools import lru_cache
import numpy as np


def travel(dx, dy):
    # The support function of a triangle gives a directed metric on the plane.
    return np.maximum.reduce((2 * dx + dy, -dx + 2 * dy, -dx - 2 * dy))


def _draw(rng, smoke, medium=False):
    n = 8 if smoke else 114 if medium else 1031
    sites = rng.choice(16000**2, n + 1, replace=False)
    x, y = sites % 16000, sites // 16000
    x[0] = 8000
    y[0] = 8000
    if np.any((x[1:] == 8000) & (y[1:] == 8000)):
        x[0] = -1
    base = travel(x[None, :] - x[:, None], y[None, :] - y[:, None])
    surcharge = rng.integers(0, 450, size=base.shape, dtype="i4")
    cost = base.astype("i4") + surcharge
    np.fill_diagonal(cost, 0)
    k=5 if smoke else 6 if medium else 7
    start=int(rng.integers(2*k+1,2*k+5))
    quota=int(rng.integers(6,9))
    d = dict(
        customers=n,
        capacity=k*quota,
        demand_support=[start,start+1,start+2],
        probability_weights=rng.integers(1,9,3).tolist(),
        target_fill=str(Fraction(quota,start+2)),
        paper_model="CFR (1)-(6), complete directed graph and IID demand",
        reformulation="Exact arc and route-position formulation of the full ordered route set. "
        "The same length threshold is certified for integer or divisible delivery. "
        "Distance is a directed planar metric plus independently drawn nonnegative arc tolls.",
    )
    return d, dict(x=x.astype("i4"), y=y.astype("i4"), cost=cost)


@lru_cache(maxsize=64)
def fill_certificate(support, weights, capacity, target):
    """Bracket the paper's allocation recursion without assuming divisible units."""
    law = [(d, Fraction(w, sum(weights))) for d, w in zip(support, weights)]
    goal = Fraction(target)
    # Serving an integral amount gives a feasible policy for both allocation domains.
    prev = [sum(p * min(Fraction(q, d), 1) for d, p in law) for q in range(capacity + 1)]
    # Dropping the unit-fill cap and allowing fractional allocations upper-bounds
    # the whole value function by q*g. Equalizing x/d and g*(q-x) yields this
    # recursion even when the two upper-bound lines intersect outside the domain.
    g = sum(p / d for d, p in law)
    for k in range(1, capacity + 2):
        next_g = sum(p * g / (1 + d * g) for d, p in law)
        if prev[-1] >= goal and capacity * next_g < goal:
            return k, prev[-1], capacity * next_g
        if prev[-1] < goal:
            break
        prev = [
            sum(p * max(min(Fraction(x, d), prev[q - x]) for x in range(min(d, q) + 1)) for d, p in law)
            for q in range(capacity + 1)
        ]
        g = next_g
    raise ValueError("The fill-rate brackets did not classify the limiting route lengths")


def limit(d):
    return fill_certificate(
        tuple(d["demand_support"]), tuple(d["probability_weights"]), d["capacity"], d["target_fill"]
    )


def structure(d, a):
    n = d["customers"]
    k, lower, upper = limit(d)
    x, y, cost = a["x"], a["y"], a["cost"]
    # A complete feasible cover by routes with capacity for k stops. This cover
    # is only used to check structure; it is never passed to the optimizer.
    stripe = x[1:] // max(1, 16000 // max(1, int(np.sqrt(n / k))))
    order = np.lexsort((np.where(stripe % 2, y[1:], -y[1:]), stripe)) + 1
    boundary = np.arange(0, n, k)
    ends = np.minimum(boundary + k, n) - 1
    following = np.ones(n - 1, dtype=bool)
    following[ends[:-1]] = False
    value = int(
        cost[0, order[boundary]].sum()
        + cost[order[ends], 0].sum()
        + cost[order[:-1][following], order[1:][following]].sum()
    )
    dx = x[1:] - x[0]
    dy = y[1:] - y[0]
    two_stop_sum = int((travel(dx, dy) + travel(-dx, -dy)).sum())
    return dict(
        unique_locations=len(np.unique(np.column_stack((x, y)), axis=0)) == n + 1,
        complete_non_ring_graph=int(np.count_nonzero(cost)) == n * (n + 1),
        asymmetric_costs=bool(np.any(cost != cost.T)),
        uncertain_partial_fills=(
            d["capacity"] > max(d["demand_support"]) and len(d["demand_support"]) > 2
        ),
        capacity_classified=(k >= 3 and lower >= Fraction(d["target_fill"]) > upper),
        longer_routes_economically_relevant=bool(n < 100 or 2 * value < two_stop_sum),
    )


PROBLEM = "P0462"
EXTENSION = False
SCOPE = "含联合满足率条件的随机路径"
DIFFERENCE = "以弧位置重新表示路线；可行路线长度按原递推判定，过长路线由单调性排除。"
RETIRED_OPTIONS = {}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
