"""Check submitted policies. Without a private oracle, only observable constraints can be certified."""
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys

class Unsupported(Exception):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details

class Infeasible(ValueError):
    """An identified decision contradicts a mathematical constraint."""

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
    missing = sorted(required - v.keys())
    extra = sorted(v.keys() - (required | set(allowed)))
    if missing or extra:
        def describe(fields):
            return ", ".join(str(k)[:100] for k in fields[:12]) or "none"
        raise Unsupported(
            f"Unrecognized policy representation. Missing ({len(missing)}): {describe(missing)}. "
            f"Unexpected ({len(extra)}): {describe(extra)}.",
            missing=missing[:30], unexpected=extra[:30], missing_count=len(missing),
            unexpected_count=len(extra), required=sorted(required), optional=sorted(allowed))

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
    if "priority_order" in v or v.get("kind") == "priority":
        p = d["base_instance"]["parameters"]
        n, m, a = p["resource_count"], p["job_type_count"], p["incidence"]
        need(len(a) == n and all(len(row) == m and set(row) <= {0, 1} for row in a),
             "Invalid resource matrix")
        regions = [set(i for i in range(n) if a[i][j]) for j in range(m)]
        support(all(regions), "A job has no resource assignment")
        if "service_rates_by_nonempty_mask" in v:
            check_fields(v, {"discipline", "preemptive_resume", "priority_order",
                             "service_rates_by_nonempty_mask"})
            support(v["discipline"] == "FIFO" and v["preemptive_resume"] is True,
                    "Unknown within-class discipline")
            table = v["service_rates_by_nonempty_mask"]
            groups = v["priority_order"]
            need(type(groups) is list and all(type(group) is list and group and
                 all(type(j) is int for j in group) for group in groups) and
                 sorted(j for group in groups for j in group) == list(range(1, m+1)),
                 "Expected each class in one priority group")
            need(type(table) is dict and len(table) == 1 << m, "Incomplete occupancy table")
            for i in range(1 << m):
                mask = format(i, f"0{m}b")
                rates = table.get(mask)
                need(type(rates) is list and len(rates) == m and
                     all(type(z) is int and z in (0, 1) for z in rates), f"Invalid action at {mask}")
                if any(z and mask[j] == "0" for j, z in enumerate(rates)):
                    raise Infeasible(f"Service assigned to an empty queue at {mask}")
                for r, row in enumerate(a):
                    used = sum(z*b for z,b in zip(rates,row))
                    busy = int(any(b and bit == "1" for b,bit in zip(row,mask)))
                    if used != busy:
                        raise Infeasible(f"Resource {r} usage {used}, required {busy} at {mask}")
            return "FIFO and (4b)-(4c) verified for every queue occupancy mask", None, None
        if v.get("kind") == "priority":
            check_fields(v, {"kind","rule"})
            support(v["rule"] == "largest_resource_set_first", "Unknown priority rule")
        else:
            check_fields(v, {"priority_order", "policy", "selection_rule", "service_discipline"})
            support(v["service_discipline"] == "FIFO" and v["policy"] == "preemptive_resume"
                    and v["selection_rule"] == "At every event choose the lexicographically largest binary activity vector in priority_order (first highest), restricted to nonempty queues and serving each resource with pending work exactly once.",
                    "Unsupported scheduling or tie-breaking rule")
            order = v["priority_order"]
            need(isinstance(order, list) and all(type(j) is int for j in order) and
                 sorted(order) == list(range(1, m+1)), "Not a permutation of queue classes")
        # For a laminar family the inclusion-maximal nonempty supports
        # constitute an exact cover of busy resources for every occupancy.
        # Hence the finite lexicographic selector has a feasible action too.
        support(all(x<=y or y<=x or x.isdisjoint(y) for x in regions for y in regions),
                "Non-laminar supports require a separate exact-cover audit")
        return "All occupancies: FIFO heads, laminar exact cover and non-idling", None, None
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
