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
    # A positive weighted column dominance certificate proves that the minimal
    # oblique regulator is well-defined for every continuous Brownian trajectory.
    require(set(s) == {"reflection_weight"}, "Submit positive pool weights for the reflection map")
    w = s["reflection_weight"].astype("f8")
    n = d["pools"]
    require(w.shape == (n,) and w.min()>0 and np.isfinite(w).all(), "Invalid reflection weights")
    dest = a["destination"]
    require(dest.shape == (n,) and np.all((dest>=-1)&(dest<n)), "Invalid pool graph")
    c = a["row_scale4"].astype("f8")
    h = a["holding_scale4"].astype("f8")
    y = w*c/h
    require(np.isfinite(y).all() and y.min()>0, "Invalid scaled pool weights")
    # After division by the positive server weight and holding scale the
    # external column test reduces to y_i > eta_i y_destination.
    other = np.where(dest>=0, y[np.maximum(dest,0)]*a["external_eff16"]/16, 0.)
    require(np.all(y*(1-1e-12)>other), "No strict contraction in the submitted weighted norm")
    require(np.all(a["internal_eff16"] < 16), "Nonpositive internal reduced cost")
    require((d["case_section"]=="I" and np.all(dest>=0)) or
            (d["case_section"]=="II" and np.count_nonzero(dest<0)==1), "Invalid idle-column pattern")
    return dict(passed=None, feasibility_passed=True, objective=None, category="feasibility_only",
                verification_scope="minimal_causal_reflection",
                reason="The weighted reflection map is contractive. An expected discounted cost certificate is not included.")
