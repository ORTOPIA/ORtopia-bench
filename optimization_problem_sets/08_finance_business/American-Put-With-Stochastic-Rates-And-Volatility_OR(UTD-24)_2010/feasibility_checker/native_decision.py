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
    def decode(t, text):
        count = (2*t+1)*9*k
        if not isinstance(text, str) or len(text) != 2*((count+7)//8):
            raise ValueError("Wrong exercise bit length")
        bits = np.unpackbits(np.frombuffer(bytes.fromhex(text), dtype=np.uint8))
        if len(bits) != (count+7)//8*8 or bits[count:].any():
            raise ValueError("Invalid exercise bits or nonzero padding")
        return bits[:count].reshape(2*t+1,9,k).astype(bool)

    rule = w.get("at_maturity", "exercise if stock <= strike")
    if isinstance(rule, dict) and set(rule) == {"exercise_bits"}:
        action = decode(T, rule["exercise_bits"])
        terminal = np.where(action, reward[T][:,None,None], 0)
        future = terminal.sum(axis=2)
        good = bool(np.all(terminal == np.maximum(0, reward[T])[:,None,None]))
    elif rule in ("exercise_if_in_the_money", "exercise_if_positive", "exercise if stock < strike",
                  "exercise if stock <= strike"):
        # Exercising or declining at zero intrinsic value gives the same payoff.
        future = np.repeat(np.maximum(0, reward[T])[:,None], 9, axis=1)*k
        good = True
    elif rule in ("expire", "exercise"):
        future = np.repeat(reward[T][:,None], 9, axis=1)*k if rule == "exercise" else np.zeros((2*T+1,9),dtype=object)
        good = bool(np.all(future == np.maximum(0, reward[T])[:,None]*k))
    else:
        raise ValueError("Unsupported exercise rule")
    multiplier = 1
    for t in range(T - 1, 0, -1):
        n = 2*t + 1
        action = decode(t, w["exercise_bits_by_date"][str(t)])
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
        w.get("expected_exact") is None or F(w["expected_exact"]) == obj,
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
