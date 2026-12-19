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
    vehicles, customers = s["vehicle"], s["customer"]
    require(set(s) == {"vehicle","customer"} and vehicles.ndim == 1 and vehicles.shape == customers.shape and
            vehicles.dtype.kind in "iu" and customers.dtype.kind in "iu", "Invalid assignment vectors")
    require(len(np.unique(vehicles)) == len(vehicles) == len(np.unique(customers)), "A vehicle or customer is assigned twice")
    require(np.all((vehicles >= 0) & (vehicles < len(a["home"]))) and
            np.all((customers >= 0) & (customers < a["required"].size)), "Assignment index out of bounds")
    from importlib.util import spec_from_file_location, module_from_spec
    from pathlib import Path
    spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
    generator = module_from_spec(spec)
    spec.loader.exec_module(generator)
    costs = generator.price(d, a, vehicles.astype("i8"), customers.astype("i8")//2)
    return result(costs[np.arange(len(vehicles)),customers%2].sum())
