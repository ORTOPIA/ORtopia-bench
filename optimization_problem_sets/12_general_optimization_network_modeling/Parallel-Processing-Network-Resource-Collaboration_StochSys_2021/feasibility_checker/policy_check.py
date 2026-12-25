"""Check submitted policies. Without a private oracle, only observable constraints can be certified."""
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys

class Unsupported(Exception):
    pass

def need(ok, message):
    if not ok:
        raise ValueError(message)

def support(ok, why):
    if not ok:
        raise Unsupported(why)

def fraction(x):
    if isinstance(x, dict):
        need(x.keys() <= {"fraction", "decimal"} and "fraction" in x, "Expected a rational decision")
        q = fraction(x["fraction"])
        if "decimal" in x:
            need(close(q, x["decimal"]), "Conflicting fraction and decimal fields")
        return q
    need(type(x) in (int, float, str), "Expected a number")
    return Q(str(x))

def close(x, y):
    return type(y) in (int, float) and math.isfinite(y) and math.isclose(float(x), y, rel_tol=2e-9, abs_tol=2e-9)

def check_fields(v, required, allowed=()):
    if not required <= v.keys():
        raise Unsupported("Unrecognized decision schema. Expected " + ", ".join(sorted(required)))
    support(v.keys() <= (required | set(allowed)), "Extra decision fields require a different policy verifier")

def number(q):
    return {"fraction": str(q), "decimal": float(q)}

def exact(q):
    return {"value": str(q), "value_decimal": float(q)}

def compare(x, y):
    if type(x) is dict:
        need(type(y) is dict and x.keys() == y.keys(), "Wrong evaluation fields")
        for field in x:
            compare(x[field], y[field])
    elif type(x) is list:
        need(type(y) is list and len(x) == len(y), "Wrong evaluation shape")
        for a, b in zip(x, y):
            compare(a, b)
    elif type(x) is float:
        need(close(x, y), "Incorrect reported evaluation")
    else:
        need(type(x) is type(y) and x == y, "Incorrect reported evaluation")

def public_check(instance, solution, row, scratch):
    if not __debug__:
        raise RuntimeError("Enable assertions for this verifier")
    d = json.loads(instance.read_bytes())
    case = d.get("case", d.get("id", d.get("instance_id")))
    if row.get("instance_id") is not None:
        need(row["instance_id"] == case, "Wrong instance identifier")
    if "instance_sha256" in row:
        need(hashlib.sha256(instance.read_bytes()).hexdigest() == row["instance_sha256"], "Input identity mismatch")
    v = row.get("variables")
    need(isinstance(v, dict) and v and any(x is not None for x in v.values()), "Missing decisions")
    support(not (row.keys() & {"actions", "decisions", "decision_values", "policy"}), "Multiple policy representations")
    if v.get("kind") == "anticipating_joint_fifo_v1":
        from joint_fifo import check
        return check(instance, row)
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    if submitted is not None and not isinstance(submitted, dict):
        return dict(passed=False, feasible=True, state="incorrect_evaluation",
                    reason="Invalid reference evaluation", objective_verified=False)
    supplied = submitted.get("value") if submitted else None
    try:
        if value is not None and supplied is not None:
            compare(value, supplied)
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except ValueError as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective)
    if (value is None and supplied is not None) or (objective is None and claim is not None):
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    result = dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)
    receipt = scratch / "base_reference.json"
    if receipt.is_file():
        cert = json.loads(receipt.read_bytes())
        check = cert["independent_verification"]
        need(check["passed"] is True and not check["issues"], "Unverified physical certificate")
        e = cert["primary_proposal"]["evidence"]
        p = d["base_instance"]["parameters"]
        columns = list(zip(*p["incidence"]))
        # Equal supports can use different tie-breaking conventions.
        if len(set(columns)) != len(columns):
            return result
        means = e["expected_class_counts_ancestor"]
        weights = [Q(h) * Q(c) for h, c in zip(p["holding_cost"], d["holding_multipliers"], strict=True)]
        scale = Q(p["discount_rate"]) * p["system_index"] * Q(d["physical_clock_multiplier"])
        bounds = [sum(Q(pair[j]) * w for pair, w in zip(means, weights, strict=True)) / scale
                  for j in (0, 1)]
        if d["physical_clock_multiplier"] == 1 and all(c == 1 for c in d["holding_multipliers"]):
            joint = e["encoded_intervals"]["ancestor_policy"]
            bounds = [max(bounds[0], Q(joint[0])), min(bounds[1], Q(joint[1]))]
        result["verified_objective_interval"] = [str(x) for x in bounds]
    else:
        result["scoring_requires_private_input"] = True
    return result

def evaluate(d, v, instance, solution, scratch):
    check_fields(v, {"kind"}, {"rule"})
    support(v["kind"] == "ancestor_priority_fifo", "Expected the nonanticipating maximal-support FIFO rule")
    if v.get("rule") is not None:
        from independent import ANCESTOR
        need(v["rule"] == ANCESTOR, "Conflicting ancestor FIFO rule")
    p = d["base_instance"]["parameters"]
    n, m, a = p["resource_count"], p["job_type_count"], p["incidence"]
    need(len(a) == n and all(len(row) == m and set(row) <= {0,1} for row in a), "Invalid network incidence")
    regions = [set(i for i in range(n) if a[i][j]) for j in range(m)]
    need(all(regions) and all(x <= y or y <= x or x.isdisjoint(y) for x in regions for y in regions),
         "Incomparable, overlapping types can overbook a resource")
    # Inclusion-maximal jobs have pairwise disjoint resource requirements.
    # Equal supports admit one FIFO head, with ties broken by class index.
    return "Ancestor-priority FIFO, pathwise disjointness of every simultaneous service set", None, None
