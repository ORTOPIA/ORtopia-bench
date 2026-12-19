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
    import numpy as np
    check_fields(v, {"kind", "event_count_by_initial_state"}, {"rule"})
    support(v["kind"] == "event-count full-effort contract", "Unsupported event contract")
    events = v["event_count_by_initial_state"]
    need(events.keys() == {"up", "down"} and all(type(n) is int and n >= 0 for n in events.values()),
         "Both initial states need nonnegative event counts")
    need(events["up"] % 2 == 1 and events["down"] % 2 == 0, "Phase parity mismatch")
    n = max(events.values())
    support(n <= 3000000, "Phase count exceeds the available verification budget")
    r, up, us, down, ds, cu, cd, R = [d[k] for k in ("r","mu_up","mu_up_shirk","mu_down","mu_down_shirk","c_up","c_down","R")]
    bu, bd = cu/(us-up), cd/(down-ds)
    promise, payoff = 0., R/r*ds/(r+us+ds)
    out = {"down": payoff} if not events["down"] else {}
    for j in range(1,n+1):
        if j%2:
            mu, shirk, cost, name = up, us, cu, "up"
            w, h = promise+bu, -bu
        else:
            mu, shirk, cost, name = down, ds, cd, "down"
            w = max(down*bd/r, down*promise/(r+down))
            h = max(bd, promise-w)
        flow, bonus = r*w-mu*h, h+w-promise
        need(min(w, flow, bonus) >= -1e-8 and cost+(shirk-mu)*h <= 1e-8, "Limited liability or incentive failure")
        payoff = ((R if j%2 else 0)-cost-flow + mu*(payoff-bonus))/(r+mu)
        promise = w
        if j == events[name]:
            out[name] = payoff
    return "Phase incentives, promises, limited liability and discounted cash flows", out, None
