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
    try:
        if value is None and claim is not None:
            other = submitted.get("value") if isinstance(submitted,dict) else submitted
            if type(other) in (int,float):
                need(close(other,claim), "Conflicting reported contract values")
        if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
            compare(value, submitted["value"])
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except (TypeError, ValueError, ArithmeticError) as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective)
    if value is None and submitted is not None or objective is None and claim is not None:
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def barrier_terms(d, v):
    """Read only contracts explicitly specifying the same cap and switch dynamics."""
    def require_terms(row, terms, free):
        need(type(row) is dict, "Expected a contract object")
        check_fields(row, set(terms) | set(free))
        for name, expected in terms.items():
            item = row[name]
            if type(expected) in (float,int):
                match = type(item) in (float,int) and item == expected
            else:
                match = type(item) is type(expected) and item == expected
            support(match, f"Unsupported contract term {name}")
    if v.get("policy_type") == "continuous_time_promised_utility_barrier":
        require_terms(v, dict(
            policy_type="continuous_time_promised_utility_barrier", hire_at_zero=True,
            initial_payment=0, work_payment_rate=d["b"], idle_payment_rate=0,
            random_switch_intensity=0, work_drift="rho*W-mu*beta",
            work_arrival_payment="max(0,W+beta-cap)", work_arrival_next_promise="min(cap,W+beta)",
            terminate_at_stop=False, idle_drift="rho*W", idle_arrival_increment=0,
            other_lump_payments=0, switch_promise_change=0,
            arrival_at_threshold="process arrival before threshold test"),
            {"initial_promise","cap","stop_at","restart_at","waiting_time","beta","work_arrival_increment"})
        need(fraction(v["beta"])==fraction(v["work_arrival_increment"]), "Drift and jump coefficient disagree")
        return (v["initial_promise"],v["cap"],v["stop_at"],v["restart_at"],v["waiting_time"],v["beta"])
    if v.get("policy_type") == "stationary_promised_utility_thresholds":
        require_terms(v, dict(policy_type="stationary_promised_utility_thresholds",
            initial_work=True, initial_payment=0, random_switch_intensity=0, switch_payment=0),
            {"initial_utility","payment_cap_utility","pause_utility","resume_utility",
             "pause_duration","work","idle"})
        require_terms(v["work"], dict(
            intensity=d["mu"], payment_rate=d["b"], utility_drift="rho*W - mu*arrival_increment",
            arrival_payment="max(0, W + arrival_increment - payment_cap_utility)",
            arrival_utility="min(payment_cap_utility, W + arrival_increment)",
            stop_when="W <= pause_utility"), {"arrival_increment"})
        require_terms(v["idle"], dict(
            intensity=d["mu_low"], payment_rate=0, arrival_increment=0, arrival_payment=0,
            utility_drift="rho*W", resume_when="W >= resume_utility"), set())
        return (v["initial_utility"],v["payment_cap_utility"],v["pause_utility"],
                v["resume_utility"],v["pause_duration"],v["work"]["arrival_increment"])
    check_fields(v, {"kind","stage_promise","stages","cooldown_salt","rule"})
    support(v["kind"]=="capped_continuation_utility", "Unrecognized threshold contract")
    need(type(v["stages"]) is int and v["stages"]>0 and type(v["cooldown_salt"]) is int,
         "Invalid block metadata")
    # Parse a complete rule, never infer defaults from the kind or fill
    # in the missing suspension terms of a partially specified contract.
    import re
    number = r"([0-9]{1,20}(?:[.][0-9]{1,30})?(?:[eE][-+]?[0-9]{1,3})?)"
    rule = (
        "Hire at t=0 with W=stage_promise and cap A={}. Work at full effort with continuous pay b and q=0. "
        "Between arrivals dW/dt=rho*W-mu*beta, beta=b/(mu-mu_low). At each active arrival pay "
        "max(0,W_before+beta-A) and set W=min(A,W_before+beta). Repeat after every block of stages "
        "arrivals without any extra intervention; salt unused. Process any simultaneous arrival first. "
        "At W={} suspend with zero pay, ignore idle arrivals and let dW/dt=rho*W until W={}, "
        "then resume at cost K. Repeat indefinitely.")
    match = re.fullmatch(number.join(map(re.escape,rule.split("{}"))),v["rule"])
    support(match is not None, "Unrecognized continuation, payment or suspension rule")
    cap, stop, restart = map(Q,match.groups())
    return (v["stage_promise"],cap,stop,restart,None,None)


def check_barrier(d, v):
    w, cap, stop, restart, delay, inc = barrier_terms(d,v)
    w, cap, stop, restart = [x if isinstance(x,Q) else fraction(x) for x in (w,cap,stop,restart)]
    mu, low, b, rho, limit = map(fraction,(d["mu"],d["mu_low"],d["b"],d["rho"],d["W_max"]))
    need(mu>low>=0 and rho>=fraction(d["r"])>0 and b>0, "Invalid rates or cost")
    beta = b/(mu-low)
    if inc is None:
        jump = beta
    else:
        need(type(inc) in (float,int), "Expected numerical arrival credit")
        jump = fraction(inc)
        # A correctly rounded representation of the IC threshold is allowed.
        if jump < beta and inc != float(beta):
            raise Infeasible("Working-state arrival credit below incentive threshold")
    if cap > limit or w > limit or w < 0:
        raise Infeasible("Initial promise or payment cap outside utility bounds")
    support(0 < stop < restart <= cap and stop < w <= cap,
            "Cannot certify ordered, positive suspension and restart boundaries")
    support(rho*cap < mu*jump, "Working drift need not point inward at the cap")
    if delay is not None:
        need(type(delay) in (float,int) and delay > 0 and math.isclose(
             delay, math.log(float(restart/stop))/float(rho),rel_tol=1e-12,abs_tol=1e-15),
             "Idle duration inconsistent with promise growth")
    # The checked equations imply drift rho*W-mu*jump at work and rho*W
    # at rest. Overflow payment plus the promise change equals jump at every
    # active arrival. Continuous pay b covers the work cost, idle pay and q
    # are zero. Between switches W stays in [stop,cap]. Suspension has a
    # positive duration, so switches cannot accumulate in finite time.
    # Bounded W kills the discounted terminal term in promise keeping.
    return "Continuous capped promise, limited liability, incentive credit and nonexplosive restarts", None, None


def evaluate(d, v, instance, solution, scratch):
    if "policy_type" in v or v.get("kind") == "capped_continuation_utility":
        return check_barrier(d, v)
    check_fields(v, {"kind", "stages", "stage_promise", "cooldown_salt"}, {"rule"})
    support(v["kind"] == "full-effort contract with restart", "Unsupported restart contract")
    n, salt = v["stages"], v["cooldown_salt"]
    need(type(n) is int and n > 0 and type(salt) is int, "Invalid restart count or cooldown")
    support(n <= 3000000, "Too many stages")
    w = float(fraction(v["stage_promise"]))
    r,rho,mu,low,b,c,R,K = [d[k] for k in ("r","rho","mu","mu_low","b","c","R","K")]
    need(0 <= w <= d["W_max"] and (mu-low)*rho*w/mu >= b-1e-10, "Incentive or promise bound violated")
    rest = low*R/r
    payoff = rest
    for j in range(n-1,-1,-1):
        delta = 1-(.25+((773*j+salt)%n)/n)/n if j+1 < n else 0.
        bonus = (1+rho/mu)*w - w*delta**(rho/r)
        need(bonus >= 0, "Negative payment")
        continuation = rest*(1-delta)+delta*(payoff-K)
        payoff = (-c+mu*(R-bonus+continuation))/(r+mu)
    return "Stage incentives, discounted promise keeping and restart cash flows", payoff-K, payoff-K
