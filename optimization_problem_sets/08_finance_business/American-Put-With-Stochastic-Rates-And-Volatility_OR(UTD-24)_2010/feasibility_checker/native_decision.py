"""Replay the submitted policy independently of its optimality claim."""

import numpy as np
from fractions import Fraction as F
from math import lcm


def evaluate(x, p):
    T = x["T"]
    k = x["subdivisions"] ** 2
    C = 10000 * k * x["W"]
    weights = np.asarray(x["step_weights"], dtype=object)
    P = np.asarray(x["regime_products"], dtype=object)
    if (
        not np.all(np.sum(P, axis=1) == 10000)
        or min(weights.ravel()) <= 0
        or not np.all(weights.sum(axis=2) <= x["W"])
    ):
        return {"passed": False}
    U = F(x["up"])
    K = F(x["strike"])
    S = F(x["spot"])
    f = 1 - F(x["dividend"])
    stockpowers = [U**i for i in range(-T, T + 1)]
    cash = [
        [K - S * f ** sum(z <= t for z in x["dividends"]) * v for v in stockpowers[T - t : T + t + 1]]
        for t in range(T + 1)
    ]
    D = lcm(*(v.denominator for row in cash for v in row))
    reward = [np.array([int(z * D) for z in row], dtype=object) for row in cash]
    w = p["witness"]
    if type(w["exercise_at_root"]) is not bool or set(w["exercise_bits_by_date"]) != {
        str(t) for t in range(1, T)
    }:
        raise ValueError("Invalid exercise flags or dates")
    rule = w.get("at_maturity", "exercise if stock <= strike")
    if rule in ("exercise_if_in_the_money", "exercise_if_positive", "exercise if stock < strike"):
        # For a put, strictly positive intrinsic value means stock < strike.
        # A zero-payoff tie can change the actual exercise decision. Only
        # accept this spelling if the actions agree at every terminal node.
        if any(payoff == 0 for payoff in reward[T]):
            raise ValueError("Strict exercise differs at maturity where stock equals strike")
    elif rule != "exercise if stock <= strike":
        raise ValueError("Unsupported exercise rule")
    future = np.repeat(np.maximum(0, reward[T])[:, None], 9, axis=1) * k
    multiplier = 1
    good = True
    for t in range(T - 1, 0, -1):
        n = 2 * t + 1
        raw = np.unpackbits(
            np.frombuffer(bytes.fromhex(p["witness"]["exercise_bits_by_date"][str(t)]), dtype=np.uint8)
        )
        if len(raw) != (n * 9 * k + 7) // 8 * 8 or raw[n * 9 * k :].any():
            return {"passed": False}
        action = raw[: n * 9 * k].reshape(n, 9, k).astype(bool)
        out = np.zeros((n, 9), dtype=object)
        multiplier *= C
        ex = reward[t] * multiplier
        for j in range(9):
            mean = future @ P[j]
            Q = (
                mean[:n, None] * weights[j, :, 0]
                + mean[1 : n + 1, None] * weights[j, :, 1]
                + mean[2 : n + 2, None] * weights[j, :, 2]
            )
            val = np.where(action[:, j, :], ex[:, None], Q)
            good &= bool(np.all(val >= Q) and np.all(val >= ex[:, None]))
            out[:, j] = val.sum(axis=1)
        future = out
    wait = sum(a * b for a, b in zip(future @ P[x["root_regime"]], x["root_weights"]))
    take = reward[0][0] * multiplier * C
    actual = take if p["witness"]["exercise_at_root"] else wait
    obj = F(actual, D * multiplier * C)
    nv = 1 + sum((2 * t + 1) * 9 * k for t in range(1, T))
    nc = nv - (2 * T - 1) * 9 * k
    return decision(
        float(obj),
        True,
        True if good and actual == max(wait, take) else None,
        F(p["witness"]["expected_exact"]) == obj,
        nv,
        nc,
        "Exercise policy invalid",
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
