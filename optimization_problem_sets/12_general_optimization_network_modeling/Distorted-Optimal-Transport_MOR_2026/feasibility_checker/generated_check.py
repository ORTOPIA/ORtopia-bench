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
    from fractions import Fraction as F
    require(set(s) in ({"cut"}, {"cut_numerator","cut_denominator"}), "Expected a continuous coupling cut")
    if "cut" in s:
        cut = F(s["cut"].item())
    else:
        n, d0 = s["cut_numerator"].item(), s["cut_denominator"].item()
        require(type(n) is int and type(d0) is int and d0>0, "Expected a positive denominator and integer numerator")
        cut = F(n,d0)
    require(0 <= cut <= F(1,2), "Invalid coupling domain")
    # Identity on [0,t] and reflection on (t,1] preserve both uniform marginals.
    return result(1-cut+2*cut**2-F(2,3)*cut**3, "continuous_measure_preserving_map")
