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
    import constraint_validation as audit
    import json
    require(set(s) == {"witness_bytes"}, "Submit nested witness_bytes")
    payload = s["witness_bytes"]
    require(payload.ndim == 1 and payload.dtype.kind in "iu" and len(payload) > 0 and
            payload.min() >= 0 and payload.max() < 256, "Invalid witness encoding")
    def unique(pairs):
        out = dict(pairs)
        require(len(out) == len(pairs), "Duplicate witness index")
        return out
    witness = json.loads(payload.astype("u1").tobytes().decode("utf8"), object_pairs_hook=unique)
    require(type(witness) is dict, "Missing witness")
    def visit(node):
        if type(node) is dict:
            for val in node.values():
                visit(val)
        else:
            require(type(node) in (int, float) and math.isfinite(node), "Expected finite numeric coordinates")
    visit(witness)
    report = audit.check_nested(d, witness)
    require(report["passed"], "Stochastic state recurrence violated")
    return result(report["objective_original"])
