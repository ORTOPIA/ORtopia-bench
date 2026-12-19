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
    drivers, orders = d["D"], d["O"]
    offer = s["offers"]
    require(set(s) == {"offers"} and offer.ndim == 1 and offer.dtype.kind in "iu", "Expected flattened integer offer indices")
    require(len(np.unique(offer)) == len(offer) and (not offer.size or
            (offer.min() >= 0 and offer.max() < len(drivers)*len(orders))), "Invalid or repeated offer")
    rows = [[] for _ in drivers]
    for index in offer:
        i,j = divmod(int(index), len(orders))
        rows[i].append(orders[j])
    require(max(map(len,rows)) <= d["b"], "Oversized driver menu")
    require(max(np.bincount((offer % len(orders)).astype("i8")),default=0) <= d["a"], "Order exposure cap exceeded")
    uncovered = np.ones(len(orders))
    ix = {o:i for i,o in enumerate(orders)}
    for driver, row in zip(drivers,rows):
        utility = d["u_do"][driver]
        denom = d["u_decline"][driver] + sum(utility[o] for o in row)
        for o in row:
            uncovered[ix[o]] *= 1 - utility[o]/denom
    return result((1-uncovered).sum())
