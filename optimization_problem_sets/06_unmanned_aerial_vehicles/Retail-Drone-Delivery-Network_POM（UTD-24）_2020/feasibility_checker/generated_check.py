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
    require(set(s) == {"n","omega","beta"}, "Submit n, omega and beta")
    n, omega, beta = (finite(s[k].item()) for k in ("n","omega","beta"))
    require(min(n,omega,beta) >= 0 and n*beta <= math.pi+1e-7, "Invalid coverage")
    m = d["M"]
    h = sum(i**-0.5 for i in range(1,m+1))
    h1 = sum(i**0.5 for i in range(1,m+1))
    revenue = 2*n*d["lambda"]*d["m"]*h*math.sqrt(beta*omega/m)
    delivery = 2*n*d["lambda"]*d["alpha"]*math.sqrt(omega**5*beta**3/m**3)*(2*h1-h)
    return result(revenue-delivery-d["k"]*n*n)
