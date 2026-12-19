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
    require(set(s) == {"price","production","orders"}, "Submit product prices, production and retailer orders")
    p, q, x = (s[k].astype("f8") for k in ("price","production","orders"))
    n, m, count = d["retailers"], d["manufacturers"], d["products"]
    require(p.shape == (count,) and q.shape == (m,count) and x.shape == (n,count), "Invalid market dimensions")
    require(min(p.min(),q.min(),x.min()) >= 0, "Negative market decision")
    require(np.allclose(q.sum(axis=0),x.sum(axis=0),rtol=1e-9,atol=1e-7), "Wholesale supply does not clear")
    eta = a["eta_ticks"][:,None].astype("f8")/16
    residual = p - eta*a["intercept_ticks"]/16
    residual += 2*eta*np.einsum("nij,nj->ni",a["own_ticks"],x)/16
    indices = np.arange(n)
    for j, step in enumerate((1,-1,a["jump"][0],-a["jump"][1])):
        neighbor = (indices + step) % n
        residual += eta*np.einsum("nij,nj->ni",a["cross_ticks"][j],x[neighbor])/64
    require((residual >= -1e-7).all() and np.max(np.abs(residual*x)) <= 1e-7,
            "Retail complementarity violated")
    return dict(passed=None, feasibility_passed=True, category="feasibility_only",
                verification_scope="generated_market_clearing", objective=None,
                reason="The market clears at the submitted retail solution. Global manufacturer deviation bounds have not been certified.")
