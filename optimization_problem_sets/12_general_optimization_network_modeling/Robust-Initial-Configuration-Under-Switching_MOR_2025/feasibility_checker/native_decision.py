"""Replay the submitted policy independently of its optimality claim."""

import numpy as np


def evaluate(x, p):
    n = x["n"]
    r = np.random.Generator(np.random.PCG64(x["seed"]))
    cap = r.integers(1, 6, n, dtype=np.int64)
    weights = r.integers(1, 301 + x["offset"], n, dtype=np.int64)
    budget = int(np.sum(cap)) * x["activity_fraction"] // 100
    cutoff = p["witness"]["cutoff"]
    ties = p["witness"]["tie_units"]
    if (
        type(cutoff) is not int
        or type(ties) is not int
        or ties < 0
        or ties > int(cap[weights == cutoff].sum())
    ):
        raise ValueError("Invalid cutoff or tie units")
    if p["witness"].get("tie_order", "ascending index") != "ascending index":
        raise ValueError("Unsupported tie order")
    y = np.where(weights > cutoff, cap, 0)
    eq = weights == cutoff
    y[eq] = np.minimum(cap[eq], np.maximum(0, ties - np.cumsum(cap[eq]) + cap[eq]))
    # x_i=sum_{j<=i}(-1)^(i-j)y_j in the original initial-state coordinates.
    sign = np.ones(n, dtype=np.int64)
    sign[1::2] = -1
    state = sign * np.cumsum(sign * y)
    observed = state.copy()
    observed[1:] += state[:-1]
    c = -weights.copy()
    c[:-1] -= weights[1:]
    primal = int(np.dot(state, c))
    dual = -int(cutoff * budget + np.dot(np.maximum(0, weights - cutoff), cap))
    ok = (
        np.array_equal(observed, y)
        and np.all(y >= 0)
        and np.all(y <= cap)
        and int(y.sum()) == budget
        and np.all(np.roll(cap, 1) <= 5 * cap)
        and np.all(np.roll(cap, -2) <= 6 * cap)
    )
    nv = n
    nc = 2 * (n - 1) + 1
    return decision(
        primal,
        ok and cutoff >= 0,
        primal == dual,
        True,
        nv,
        nc,
        "Budget, reconstruction, or invariant set violation",
        dual if primal == dual else None,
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
