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
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
        compare(value, submitted["value"])
    if objective is not None and claim is not None:
        need(close(objective, claim), "Incorrect objective value")
    if value is None and submitted is not None or objective is None and claim is not None:
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def evaluate(d, v, instance, solution, scratch):
    check_fields(v, {"shared_pooling_interval", "full_radius_fraction"}, {"rule"})
    tau, radius = fraction(v["shared_pooling_interval"]), fraction(v["full_radius_fraction"])
    need(tau > 0 and tau <= fraction(d["horizon"]) and 0 <= radius <= 1, "Invalid pooling interval or radius")
    variable=any("demand_rate" in z for z in d["zones"])
    for z in d["zones"]:
        initial,extra=z["initial_demand_count"],z["excess_supply_count"]
        need(z["volume_eighths"]>0 and initial>0 and extra>=0, "Invalid zonal profile")
        arrivals=z["demand_rate"] if variable else [Q(initial,4)]
        supply=z["supply_rate"] if variable else arrivals
        need(len(arrivals)==len(supply)==(4 if variable else 1), "Incomplete arrival profiles")
        for x,y in zip(arrivals,supply,strict=True):
            # Rate vectors are zone counts per unit time, i.e. lambda times volume.
            need(Q(str(x))*tau>=1, "Pooling interval violates (37)")
            support(Q(str(y))>=Q(str(x)), "Supply ordering requires an explicit density path")
    if variable or tau!=4 or radius!=1:
        support(radius==1, "A partial radius needs a complete matching response trajectory")
        # At full radius the success probability is one. The demand count
        # at time s within each constant-rate interval is the convex blend
        # exp(-s/tau)*m(0)+(1-exp(-s/tau))*tau*arrivals. It remains positive.
        # The difference n-m has derivative supply-arrivals and starts >=0.
        return "All shared pooling bounds, full-radius policy and nonnegative continuous state paths. Cost not evaluated.", None, None
    from model import matching
    value, low, high, _, _ = matching(d)
    need(low <= value <= high, "Inconsistent constant-state matching cost")
    return "Full-radius stationary matching, travel, waiting and terminal cost", exact(value), float(value)
