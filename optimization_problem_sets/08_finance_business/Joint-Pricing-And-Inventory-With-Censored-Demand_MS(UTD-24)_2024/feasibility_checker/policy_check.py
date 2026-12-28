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
        if value is None and isinstance(submitted,dict) and "expected_profit" in submitted:
            named = submitted["expected_profit"]
            need(type(named) in (int,float), "Invalid reported profit")
            if claim is not None:
                need(close(named,claim), "Conflicting reported expected profit")
            for field in ("profit_by_world","profit_by_type"):
                if field in submitted:
                    pair = submitted[field]
                    need(isinstance(pair,list) and len(pair)==2 and all(type(z) in (float,int) for z in pair),
                         f"Invalid {field}")
                    prior = d["prior_type1"]
                    need(close((1-prior)*pair[0]+prior*pair[1],named),
                         f"Reported expected profit conflicts with {field}")
        if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
            if (submitted.get("value_type") == "interval_vector" and isinstance(value,dict)
                    and "environments" in value):
                rows, claims = value["environments"], submitted["value"]
                need(type(claims) is list and len(claims)==len(rows), "Wrong profit environment count")
                def interval(bounds):
                    need(type(bounds) is list and len(bounds)==2 and
                         all(type(x) in (int,float) and math.isfinite(x) for x in bounds),
                         "Expected finite endpoints")
                    lo,hi = (Q(str(x)) for x in bounds)
                    need(lo <= hi,"Reversed evaluation interval")
                    return lo,hi
                for i,(r,c) in enumerate(zip(rows,claims)):
                    need(type(c) is dict and {"profit"} <= c.keys() <= {"profit","regret"},
                         f"Unknown interval fields for environment {i}")
                    lo,hi = interval(c["profit"])
                    need(lo <= Q(r["value"]) <= hi, f"Profit interval excludes environment {i} value")
                    if "regret" in c:
                        interval(c["regret"])
                if any("regret" in c for c in claims):
                    return dict(passed=None,feasible=True,state="partial_evaluation",check_completed=True,
                                verification_scope=scope,objective_verified=False,recomputed_evaluation=value,
                                profit_intervals_verified=True,
                                reason="Profit intervals verified. Regret claims require separate optimal-profit bounds.")
            else:
                compare(value, submitted["value"])
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except (TypeError, ValueError, ArithmeticError) as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective, recomputed_evaluation=value)
    if value is None and submitted is not None or objective is None and claim is not None:
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def adaptive_domain(d, v):
    """Pathwise certificate over the full belief interval or all finite states."""
    support("high_probabilities" in d and "continuous_law" in d and len(d["high_probabilities"])==2,
            "A two-type continuous shock law is needed")
    lo, hi = map(fraction, d["continuous_price_interval"])
    cap, prior = fraction(d["stock_cap"]), fraction(d["prior_type1"])
    need(0 <= prior <= 1 and lo <= hi <= 8, "Invalid prior or negative minimum possible demand")

    def vector(x, size=None):
        need(isinstance(x,list) and x and (size is None or len(x)==size) and
             all(type(z) in (int,float) and math.isfinite(z) for z in x), "Invalid policy vector")
        return x
    def enclosure(coeff):
        # |T_k(2b-1)| <= 1 on [0,1]. Use rational bounds, not a sample grid.
        q = list(map(fraction,vector(coeff)))
        radius = sum(map(abs,q[1:]))
        return q[0]-radius,q[0]+radius
    poly = "policy" in v
    if poly:
        check_fields(v, {"model","initial_belief","type_slopes","rule","update","policy"})
        support(v["model"]=="continuous" and v["rule"] ==
                "For each period use sum_k coefficient[k]*T_k(2*belief-1) for price and target "
                "(Chebyshev first kind); y=max(opening inventory,target)." and v["update"] ==
                "Let u=(sales-4+price/2)/3. For each type i set L_i=1+type_slopes[i]*(2*u-1) if sales<y, "
                "else L_i=1+type_slopes[i]*u. Set belief=belief*L_1/((1-belief)*L_0+belief*L_1).",
                "Unsupported polynomial basis, observation or inventory rule")
        need(fraction(v["initial_belief"]) == prior, "Incorrect initial belief")
        slopes, policy = v["type_slopes"], v["policy"]
    else:
        check_fields(v, {"type","initial_inventory","initial_state","state_denominator","state_rule",
                         "observation_rule","transition_rule","slopes","periods"})
        support(v["type"] == "continuous_finite_state_policy" and v["state_rule"] ==
                "Use zero-based state i to index price and target_inventory for this period. Set w=i/state_denominator."
                and v["observation_rule"] ==
                "For sales o, price p and target y, let a=(y-4+p/2)/3 if o>=y, otherwise a=2*(o-4+p/2)/3-1."
                and v["transition_rule"] ==
                "Let L[j]=1+slopes[j]*a. Set u=w*L[1]/((1-w)*L[0]+w*L[1]). Next state is the count of "
                "NEXT period posterior_thresholds <= u. Stop after last period.",
                "Unsupported finite-state or observation rule")
        m = v["state_denominator"]
        need(type(m) is int and m>0 and type(v["initial_state"]) is int and
             Q(v["initial_state"],m)==prior and fraction(v["initial_inventory"])==0,
             "Invalid initial inventory or state")
        slopes, policy = v["slopes"], v["periods"]
    # For uncensored sales the standardized shock is in [0,1]; for a
    # stockout the same holds for the censoring point by the bounds below.
    # Thus both likelihoods are strictly positive and Bayes' update stays
    # in [0,1]. Counting m thresholds always returns a state in 0..m.
    for g, p in zip(vector(slopes,2),d["high_probabilities"],strict=True):
        need(abs(g)<1 and close(6*(p-.5),g), "Invalid likelihood slope")
    need(isinstance(policy,list) and len(policy)==d["periods"], "Incomplete period coverage")
    carry = Q(0)
    for j,row in enumerate(policy,1):
        need(type(row) is dict and type(row.get("period")) is int and row["period"]==j,
             "Invalid policy period")
        if poly:
            check_fields(row, {"period","price","target"})
            pl, ph = enclosure(row["price"])
            yl, yh = enclosure(row["target"])
            yl, yh = max(0,yl), max(carry,yh)
        else:
            check_fields(row, {"period","price","target_inventory","posterior_thresholds"})
            bounds = vector(row["posterior_thresholds"],m)
            need(0<=bounds[0] and bounds[-1]<=1 and all(x<=y for x,y in zip(bounds,bounds[1:])),
                 "Invalid posterior threshold sequence")
            prices, targets = vector(row["price"],m+1), vector(row["target_inventory"],m+1)
            pl, ph = fraction(min(prices)), fraction(max(prices))
            yl, yh = fraction(min(targets)), fraction(max(targets))
            support(yl >= carry, f"Cannot certify nonnegative replenishment in period {j}")
        support(lo<=pl<=ph<=hi and 0<=yl<=yh<=cap and yl>=4-pl/2 and yh<=7-ph/2,
                f"Cannot enclose prices, inventory and censoring point in period {j}")
        carry = max(0, yh-(4-ph/2))
    return "All-period price, inventory and observation-based state bounds", None, None


def evaluate(d, v, instance, solution, scratch):
    if "policy" in v or "periods" in v:
        return adaptive_domain(d, v)
    check_fields(v, {"price","order_up_to"}, {"rule","information"})
    p,y = fraction(v["price"]), fraction(v["order_up_to"])
    a = json.loads(instance.read_bytes(), parse_float=Q)
    low, high = a["continuous_price_interval"]
    need(low <= p <= high and 0 <= y <= a["stock_cap"], "Price or order-up-to target outside domain")
    if "high_probabilities" not in a:
        return "Fixed observable price and order-up-to level with nonnegative replenishment", None, None
    from model import profit17
    out = []
    for theta in a["high_probabilities"]:
        value = a["periods"]*profit17(p,y,theta,a["lost"],a["holding"])
        out.append({"environment":number(theta), "value":str(value), "value_decimal":float(value)})
    return "Continuous pricing, inventory and exact piecewise expected profits", {"environments":out}, None
