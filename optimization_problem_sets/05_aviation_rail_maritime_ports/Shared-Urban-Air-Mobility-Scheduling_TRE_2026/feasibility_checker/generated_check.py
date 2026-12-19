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
    import passenger_clock as clock
    point = s["decision_values"]
    names = list(clock.clock_names(d["completed_model_data"]))
    require(set(s) == {"decision_values"} and point.shape == (len(names),), "Wrong clock variable count")
    checked = clock.check_submission(d, {"decision_values":dict(zip(names,map(float,point)))})
    require(checked["passed"], "Invalid clock, battery or passenger decisions")
    return result(checked["objective_recomputed"])
