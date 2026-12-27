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
        j = v["waiting_class_zero_based"]
        lo, hi = map(Q, e["reference_K_interval"])
        result["verified_objective_interval"] = [
            str(lo * Q(e["lower_factors"][j])), str(hi * Q(e["upper_factors"][j]))]
        if e["policy_proved_optimal"] and j == e["policy"]["waiting_class_zero_based"]:
            result.update(verified_policy_match=True, optimality_checked=True, optimality_passed=True)
    else:
        result["scoring_requires_private_input"] = True
    return result

def evaluate(d, v, instance, solution, scratch):
    if "waiting_fractions" in v or isinstance(v.get("policy"), dict):
        p = d["base_instance"]["parameters"]
        m = p["m"]
        if "policy" in v:
            check_fields(v, {"policy"})
            policy = v["policy"]
            check_fields(policy, {"type", "waiting_class", "waiting_fractions"})
            support(policy["type"] == "constant", "Expected constant waiting fractions")
        else:
            check_fields(v, {"policy_type","waiting_class","waiting_fractions"},
                         {"priority_order","initial_allocation"})
            support(v["policy_type"] == "constant_waiting_fractions", "Nonconstant waiting policy")
            policy = v
        j = policy["waiting_class"]
        weights = policy["waiting_fractions"]
        need(type(j) is int and 1 <= j <= m and isinstance(weights,list) and len(weights) == m,
             "Waiting class or allocation dimension mismatch")
        need(all(fraction(x) == int(i == j) for i,x in enumerate(weights,1)),
             "Waiting class disagrees with the supplied one-hot allocation")
        if "priority_order" in policy:
            order = policy["priority_order"]
            need(type(order) is list and all(type(i) is int for i in order) and
                 sorted(order) == list(range(1,m+1)) and order[-1] == j,
                 "Inconsistent priority order")
        if "initial_allocation" in policy:
            state = list(map(fraction,p["x"]))
            state[j-1] -= max(sum(state),0)
            need(list(map(fraction,policy["initial_allocation"])) == state,
                 "Initial allocation conflicts with the waiting fractions")
        v = dict(kind="all_waiting_in_one_class", waiting_class_zero_based=j-1)
    check_fields(v, {"kind", "waiting_class_zero_based"}, {"rule"})
    support(v["kind"] == "all_waiting_in_one_class" or
            (v["kind"]=="constant_waiting_class" and v.get("rule")=="all_waiting_to_one_class"),
            "Expected a fixed waiting-class diffusion policy")
    p = d["base_instance"]["parameters"]
    j = v["waiting_class_zero_based"]
    need(type(j) is int and 0 <= j < p["m"] and len(p["mu"]) == p["m"], "Waiting class outside the network")
    # w_j = (sum y)^+ and w_i = 0 otherwise is nonnegative and exhausts
    # positive workload for every state. u = y - w meets the capacity constraint.
    need(all(fraction(x)>0 for x in p["mu"]) and fraction(p["alpha"])>0, "Invalid dynamics")
    return "All-state work conservation and waiting-class eligibility", None, None
