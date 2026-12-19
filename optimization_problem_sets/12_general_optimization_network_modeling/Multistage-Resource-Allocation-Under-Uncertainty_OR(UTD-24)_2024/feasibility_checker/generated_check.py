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
    require(set(s) == {"policy"}, "Submit integer policy entries in tree order")
    policy = s["policy"]
    require(policy.ndim == 1 and policy.dtype.kind in "iu", "Expected a flat integer tree policy")
    stages = {st["id"]:st["variables"] for st in d["stages"]}
    nodes = d["scenario_tree"]["nodes"]
    values, offset, objective = {}, 0, 0.
    for node in nodes:
        variables = stages[node["stage"]]
        x = list(map(int,policy[offset:offset+len(variables)]))
        require(len(x) == len(variables) and all(v["lb"] <= t <= v["ub"] for v,t in zip(variables,x)), "Invalid stage variable")
        offset += len(x)
        prev = values[node["parent"]] if node["parent"] is not None else []
        for row, link, b in zip(node["A"],node["B"],node["b"]):
            require(sum(c*t for c,t in zip(row,x)) + sum(c*t for c,t in zip(link,prev)) == b,
                    "Tree transition balance violated")
        for row in node["local_constraints"]:
            require(row["sense"] == "<=" and sum(c*t for c,t in zip(row["coefficients"],x)) <= row["rhs"], "Local resource violation")
        values[node["id"]] = x
        objective += node["probability"] * sum(c*t for c,t in zip(node["objective"],x))
    require(offset == len(policy), "Unexpected tree coordinates")
    return result(objective)
