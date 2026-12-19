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
    require(set(s) == {"prices"}, "Submit prices with the last price held thereafter")
    prices = s["prices"]
    require(prices.ndim == 1 and len(prices)>0 and np.all((prices >= 0) & (prices <= d["U"])), "Invalid price range")
    ref, weight, reward = d["r_0"], 1., 0.
    for price in prices:
        eta = d["eta_plus"] if ref >= price else d["eta_minus"]
        demand = d["b"] - d["a"]*price + eta*(ref-price)
        reward += weight*price*demand
        weight *= d["gamma"]
        ref = d["alpha"]*ref + (1-d["alpha"])*price
    base = (d["b"]-d["a"]*price)/(1-d["gamma"])
    memory = eta*(ref-price)/(1-d["alpha"]*d["gamma"])
    return result(reward + weight*price*(base+memory), "infinite_horizon_constant_tail")
