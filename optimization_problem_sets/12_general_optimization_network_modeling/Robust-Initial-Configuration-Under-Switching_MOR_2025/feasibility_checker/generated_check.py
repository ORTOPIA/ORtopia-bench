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
    require(set(s) == {"initial_config"}, "Expected the paired initial coordinates")
    x = s["initial_config"].astype("f8")
    require(x.shape in ((d["dimension"],),(d["dimension"]//2,2)), "Invalid paired coordinate dimensions")
    x = x.reshape(-1,2)
    z = x[:,0] + 1j*x[:,1]
    from importlib.util import spec_from_file_location, module_from_spec
    from pathlib import Path
    spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
    generator = module_from_spec(spec)
    spec.loader.exec_module(generator)
    require(generator.all_words_gauge(d, a, z) <= 1 + 1e-10, "A finite word violates safety")
    return result((x*a["cost1000"]).sum()/1000)
