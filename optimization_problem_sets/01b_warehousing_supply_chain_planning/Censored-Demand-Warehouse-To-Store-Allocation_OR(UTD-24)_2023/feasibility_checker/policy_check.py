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
    n, t = d["stores"], d["periods"]
    cap = fraction(d["warehouse_units"])
    if "shipments" in v:
        check_fields(v, {"shipments"})
        plan = v["shipments"]
        need(len(plan)==t and all(len(row)==n for row in plan), "Wrong shipment table dimensions")
        deliveries = [fraction(x) for row in plan for x in row]
        need(min(deliveries)>=0 and sum(deliveries)<=cap, "Insufficient warehouse stock")
        return "Nonanticipating open-loop shipments and pathwise warehouse balance", None, None
    check_fields(v, {"q"}, {"rule","opening_store_inventories","information"})
    q = fraction(v["q"])
    need(q >= 0 and q*n*t <= cap, "Fixed deliveries violate warehouse balance")
    if "raw_support" not in d:
        return "Nonnegative constant deliveries and pathwise warehouse balance", None, None
    from model import uniform_put, second_leftover
    a = json.loads(instance.read_bytes(), parse_float=Q)
    edge = [a["raw_support"][0], *[Q(x+y,2) for x,y in zip(a["demand_labels"],a["demand_labels"][1:])], a["raw_support"][1]]
    moments = []
    for low, weights in zip(a["low_mass_by_type"],a["high_weights"]):
        law = list(zip(edge, edge[1:], [low,*[(1-low)*w for w in weights]]))
        mu = sum((l+r)*m/2 for l,r,m in law)
        moments.append((mu, sum(m*uniform_put(q,l,r) for l,r,m in law), second_leftover(q,q,law)))
    out = []
    for k in (0,1):
        value = a["disposal"]*(cap-2*q*n)
        for i,(b,h,c) in enumerate(zip(a["shortage"],a["holding"],a["shipping"],strict=True)):
            mu,l1,l2 = moments[(i+k)%2]
            value += 2*q*c+b*(2*mu-2*q+l2)+h*(l1+l2)
        out.append({"environment":f"(zero_based_store_index+{k}) modulo 2",**{"value":str(value),"value_decimal":float(value)}})
    return "Exact two-period inventory balance and expected cost by environment", {"environments":out}, None
