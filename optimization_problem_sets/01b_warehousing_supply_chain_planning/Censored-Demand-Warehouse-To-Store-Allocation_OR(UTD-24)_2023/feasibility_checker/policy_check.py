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
        if objective is not None and isinstance(submitted,dict):
            for field in ('expected_cost', 'finite_expected_cost'):
                if field in submitted:
                    need(close(objective,submitted[field]), f"Incorrect {field}")
        if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
            if (submitted.get("value_type") == "expected_cost_vector" and
                    submitted.get("value_scope") == "two_alternating_type_profiles" and
                    isinstance(value,dict) and "environments" in value):
                costs = submitted["value"]
                rows = value["environments"]
                need(type(costs) is list and len(costs) == len(rows) and
                     all(close(r["value_decimal"],c) for r,c in zip(rows,costs)),
                     "Expected costs differ for the alternating profiles in registered order")
            else:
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
    if "first_delivery" in v and "continuous_reference" in d and "raw_support" in d:
        profiles = continuous_stockout_profiles(json.loads(instance.read_bytes(),parse_float=Q),v)
        return dict(passed=True, feasible=True, state="verified", check_completed=True,
                    verification_scope=scope + "; separate integration over the two continuous type profiles",
                    objective_verified=True, finite_design_cost=objective,
                    evaluation={"environments":profiles})
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def continuous_stockout_profiles(d, v):
    """Integrate the *same* stockout rule against the two continuous benchmark laws.

    Conditional on each store's fixed type the two draws are independent.
    Split the first cell at the stockout boundary before integrating the
    positive part of opening stock plus the second delivery minus demand.
    """
    from functools import lru_cache
    first = v["first_delivery"]
    second = v["second_delivery_by_stockout"]
    n = d["stores"]
    labels = d["demand_labels"]
    edges = [d["raw_support"][0]] + [Q(a+b, 2) for a,b in zip(labels,labels[1:])] + [d["raw_support"][1]]
    laws = []
    for low,weights in zip(d["low_mass_by_type"],d["high_weights"],strict=True):
        law = list(zip(edges[:-1],edges[1:],[low]+[(1-low)*x for x in weights],strict=True))
        need(all(l<r and w>=0 for l,r,w in law) and sum(w for _,_,w in law)==1,
             "Invalid continuous demand law")
        laws.append(law)
    @lru_cache(None)
    def terms(i,profile,bit,s):
        q,law = first[i],laws[(i+profile)%2]
        mass = cost = Q(0)
        for a,b,p in law:
            l,r = (max(a,q),b) if bit else (a,min(q,b))
            if l>=r or not p:
                continue
            w = p*(r-l)/(b-a)
            mass += w
            left = Q(0) if bit else q-(r+l)/2
            lost = (r+l)/2-q if bit else Q(0)
            hold, shortage = left, lost
            for c,e,prob in law:
                if bit:
                    rest = (max(0,s-c)**2-max(0,s-e)**2)/(2*(e-c))
                else:
                    # Average (q+s-X-Y)^+ over [l,r] x [c,e].
                    def F(x,y):
                        return max(0,q+s-x-y)**3
                    rest = (F(l,c)-F(l,e)-F(r,c)+F(r,e))/(6*(r-l)*(e-c))
                hold += prob*rest
                shortage += prob*(rest+(c+e)/2-left-s)
            cost += w*(d["holding"][i]*hold+d["shortage"][i]*shortage+d["shipping"][i]*(q+s))
        return mass,cost
    out=[]
    for profile in range(2):
        total = probability = Q(0)
        for bits,row in second.items():
            pairs = [terms(i,profile,int(flag),row[i]) for i,flag in enumerate(bits)]
            prob = math.prod(x for x,_ in pairs)
            if prob:
                probability += prob
                total += prob*(sum(cost/mass for mass,cost in pairs)+
                               d["disposal"]*(d["warehouse_units"]-sum(first)-sum(row)))
        need(probability==1, "Incomplete continuous stockout partition")
        out.append(dict(environment=f"(zero_based_store_index+{profile}) modulo 2",
                        value=str(total),value_decimal=float(total)))
    return out

def stockout_plan(d, v):
    """Integrate over hidden store types and both demands, conditional on the observed bits."""
    check_fields(v, {"first_delivery", "second_delivery_by_stockout"}, {"history_encoding"})
    if "history_encoding" in v:
        support(v["history_encoding"] == "store order, 1 iff sales equal first delivery",
                "Unknown order of the stockout bits")
    support(d["periods"] == 2 and "first_delivery_menu" in d and "prior_probability_type1" in d,
            "Stockout tables require the registered two-period demand design")
    first, second = v["first_delivery"], v["second_delivery_by_stockout"]
    n, stock = d["stores"], d["warehouse_units"]
    def check_row(row):
        need(isinstance(row,list) and len(row) == n and all(type(x) is int for x in row),
             "Expected one integer shipment per store")
        if min(row) < 0:
            raise Infeasible("Negative shipment")
    check_row(first)
    need(first in d["first_delivery_menu"], "First shipment outside the finite design menu")
    need(isinstance(second,dict) and len(second) == 1 << n and
         all(len(bits)==n and set(bits)<={"0","1"} for bits in second),
         "A delivery row is required for each observable stockout history")
    for bits, row in second.items():
        check_row(row)
        if sum(first)+sum(row) > stock:
            raise Infeasible(f"Warehouse stock exceeded after history {bits}")
    labels = d["demand_labels"]
    laws = [[low]+[(1-low)*w for w in weights] for low, weights in
            zip(d["low_mass_by_type"], d["high_weights"], strict=True)]
    # For each store, integrate both periods at once conditional on its
    # persistent type. Other stores influence its shipment only via the bits.
    from functools import lru_cache
    @lru_cache(None)
    def store(i, flag, shipment):
        prior = d["prior_probability_type1"][i]
        mass = cost = 0.
        def penalty(x):
            return d["holding"][i]*max(0,x) + d["shortage"][i]*max(0,-x)
        for prob, law in zip((1-prior,prior),laws,strict=True):
            for x, p in zip(labels,law,strict=True):
                if int(x >= first[i]) != flag:
                    continue
                left = first[i]-x
                weight = prob*p
                mass += weight
                cost += weight*(penalty(left) + d["shipping"][i]*(first[i]+shipment) +
                                sum(q*penalty(max(0,left)+shipment-y)
                                    for y,q in zip(labels,law,strict=True)))
        return mass, cost
    total = probability = 0.
    for bits, row in second.items():
        terms = [store(i,int(flag),row[i]) for i,flag in enumerate(bits)]
        p = math.prod(x for x,_ in terms)
        if not p:
            continue
        probability += p
        total += p*(sum(cost/mass for mass,cost in terms) +
                    d["disposal"]*(stock-sum(first)-sum(row)))
    need(close(1,probability), "Stockout history probability mass changed")
    return "Two-period finite design, all stockout histories and warehouse balances", total, total


def evaluate(d, v, instance, solution, scratch):
    n, t = d["stores"], d["periods"]
    cap = fraction(d["warehouse_units"])
    if "second_delivery_by_stockout" in v or "first_delivery" in v:
        return stockout_plan(d, v)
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
