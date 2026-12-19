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
    require(set(s) == {"dispatch_rule"}, "Submit dispatch_rule 0 for FIFO or 1 for nearest available")
    mode = s["dispatch_rule"].item()
    require(type(mode) is int and mode in (0,1), "Unsupported dispatch rule")
    service = sum(x*y for x,y in zip(d["service_times"],d["service_probabilities"]))
    worst = math.hypot(*d["sides"])/d["speed"]
    require(d["arrival_rate"]*(service+worst) < 1,"The worst travel bound does not certify stability")
    return dict(passed=None, feasibility_passed=True, objective=None, category="feasibility_only",
                verification_scope="nonanticipative_stable_policy",
                reason="The nonpreemptive policy is stable. A finite diagnostic path cannot verify its steady-state objective.")
