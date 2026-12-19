"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    from booking_policy_certificate import transitions
    legal, child = transitions(a)
    prices, weights, attraction = a["fare"], a["class_weight"], a["class_attraction"]
    n, T = len(prices), d["periods"]
    policy = s["policy"]
    require(set(s) == {"policy"} and policy.dtype.kind in "iu" and policy.shape == (T,len(legal)) and
            n <= 63 and int(policy.min()) >= 0 and int(policy.max()) < 1<<n, "Invalid menu encoding")
    bits = np.uint64(1) << np.arange(n,dtype=np.uint64)
    value = np.zeros(len(legal))
    for row in policy[::-1]:
        mask = (row.astype("u8")[:,None] & bits) != 0
        require(not (mask & ~legal).any(), "Inventory cannot fill this menu")
        gain = prices+value[child]-value[:,None]
        increment = np.zeros_like(value)
        for probability, curve in zip(weights,attraction):
            offered = mask * curve
            increment += probability * (offered*gain).sum(axis=1) / (d["outside"]+offered.sum(axis=1))
        value += d["arrival"] * increment
    return result(value[-1],"class_weighted_policy_revenue")
