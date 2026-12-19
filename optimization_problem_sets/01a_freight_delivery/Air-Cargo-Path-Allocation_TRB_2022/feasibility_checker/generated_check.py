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
    from importlib.util import spec_from_file_location, module_from_spec
    from pathlib import Path
    spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
    generator = module_from_spec(spec)
    spec.loader.exec_module(generator)
    x, reject = s["route_flow"].astype("f8"), s["rejected"].astype("f8")
    offered, caps = a["offered"], a["capacity"]
    require(set(s) == {"route_flow","rejected"} and x.shape == offered.shape and reject.shape == a["demand"].shape, "Wrong route allocation dimensions")
    require(np.all(x >= 0) and np.all(reject >= 0) and np.all(x[~offered.astype(bool)] == 0), "Unavailable route or negative cargo")
    require(np.allclose(x.sum(axis=1)+reject,a["demand"],rtol=0,atol=1e-7), "Unbalanced cargo")
    usage = np.zeros(len(caps))
    for leg in generator.legs(d,a):
        available = leg >= 0
        usage += np.bincount(leg[available],weights=x[available],minlength=len(caps))
    require(np.all(usage <= caps+1e-7), "Leg capacity exceeded")
    return result(((a["yield_per_unit"][:,None]-a["cost"])*x).sum() - a["unserved_penalty"]@reject)
