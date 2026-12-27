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
        if isinstance(submitted,dict) and "V_D" in submitted:
            need(close(objective,submitted["V_D"]), "Conflicting exclusion profit")
        if isinstance(submitted,dict) and "exclusion" in submitted:
            branch = submitted["exclusion"]
            need(isinstance(branch,dict) and isinstance(branch.get("good"),dict),
                 "Invalid exclusion evaluation")
            if "profit" in branch["good"]:
                need(close(objective,branch["good"]["profit"]), "Conflicting good-type profit")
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

def sign_contract(d, v):
    """Evaluate only the instance's explicitly step-constant deviation set."""
    support(d.get("public_signal")=="Sign of output increment; within-step effort is constant."
            and d.get("terminal")=="At horizon freeze wage determined by observed signs and continue at zero effort.",
            "Cannot infer a sign-tree effort restriction from an unrestricted continuous model")
    support(v.get("regime")=="exclusion", "Only a single good-type sign-tree offer is supported")
    depth = d["periods"]
    support(type(depth) is int and 0<depth<=24, "Unsupported sign-tree depth")
    if "c_g" in v:
        check_fields(v, {"regime","c_g","a_g","a_b_c"})
        def rows(table):
            need(type(table) is dict and len(table)==(1<<(depth+1))-1 and
                 all(len(h)<=depth and set(h)<={"-","+"} for h in table),
                 "Incomplete or malformed sign-history tree")
            # The key count and alphabet prove full coverage before expansion.
            out = [[None]*(1<<j) for j in range(depth+1)]
            for key,x in table.items():
                i = int(key.replace("-","0").replace("+","1"),2) if key else 0
                out[len(key)][i] = x
            return out
        wages, good, bad = (rows(v[k]) for k in ("c_g","a_g","a_b_c"))
    else:
        check_fields(v, {"regime","good_contract","bad_contract","indexing","terminal"})
        support(v["bad_contract"] is None and v["indexing"] ==
                "[period][history as binary, oldest bit first, 1=positive, 0=nonpositive]"
                and v["terminal"]=="Repeat last row forever at zero effort",
                "Ambiguous exclusion contract or sign-tree axes")
        plan = v["good_contract"]
        need(type(plan) is dict, "Missing good contract")
        check_fields(plan, {"wages","good_effort","bad_effort"})
        wages,good,bad = (plan[k] for k in ("wages","good_effort","bad_effort"))
    for table in (wages,good,bad):
        need(isinstance(table,list) and len(table)==depth+1 and
             all(isinstance(row,list) and len(row)==1<<j and
                 all(type(x) in (int,float) and math.isfinite(x) for x in row)
                 for j,row in enumerate(table)), "One finite entry required at every history")
    if any(min(row)<0 or max(row)>d["wage_cap"] for row in wages):
        raise Infeasible("Sign-tree wage outside the admissible interval")
    effort,cost = d["effort"],d["effort_cost"]
    need(effort>0 and cost>0 and d["dt"]>0 and d["rate"]>0 and d["sigma"]!=0,
         "Invalid effort, noise or discount parameters")
    discount = math.exp(-d["rate"]*d["dt"])
    flow = 1-discount
    p = 0.5*(1+math.erf(effort*math.sqrt(d["dt"]/2)/abs(d["sigma"])))
    # If a numerical margin is indistinguishable from a tie, do not
    # certify incentive compatibility by rounding the difference to zero.
    tol = 1e-12
    def response(theta,actions,truthful):
        if any(actions[-1]):
            if truthful:
                raise Infeasible("Terminal wage is frozen, so positive effort is strictly dominated")
            raise ValueError("Terminal deviation response must be zero")
        utility = [theta*math.sqrt(w) for w in wages[-1]]
        profit = [-w for w in wages[-1]]
        for j in reversed(range(depth)):
            values,profits = [],[]
            for i,(w,a) in enumerate(zip(wages[j],actions[j],strict=True)):
                need(a in (0,effort), f"Invalid effort at step {j}, history {i}")
                left,right = utility[2*i],utility[2*i+1]
                margin = discount*(p-.5)*(right-left)-flow*cost
                support(abs(margin)>tol, f"Best response too close to a tie at step {j}, history {i}")
                if (a==effort) != (margin>0):
                    if truthful:
                        raise Infeasible(f"Profitable effort deviation at step {j}, history {i}")
                    raise ValueError(f"Incorrect best-response witness at step {j}, history {i}")
                chance = p if a else .5
                values.append(flow*(theta*math.sqrt(w)-(cost if a else 0)) +
                              discount*((1-chance)*left+chance*right))
                profits.append(flow*(a-w)+discount*((1-chance)*profit[2*i]+chance*profit[2*i+1]))
            utility,profit = values,profits
        return utility[0], profit[0]
    b,g = d["theta"]
    accepted, value = response(g,good,True)
    deviation, _ = response(b,bad,False)
    reservation = d["reservation"]
    if accepted < reservation-tol or deviation > reservation+tol:
        raise Infeasible("Sign-tree participation or exclusion violated")
    support(accepted > reservation+tol and deviation < reservation-tol,
            "Participation or exclusion is too close to a tie")
    return ("Registered public-sign instance only: effort constant within each step, both types' "
            "best responses and frozen terminal wages. No unrestricted continuous-time IC claim.",
            value, value)


def evaluate(d, v, instance, solution, scratch):
    if "regime" in v:
        return sign_contract(d, v)
    check_fields(v, {"selected_regime", "constant_wage", "recommended_effort"}, {"rule"})
    b,g = map(fraction,d["theta"])
    wage, effort = fraction(v["constant_wage"]), fraction(v["recommended_effort"])
    R = fraction(d["reservation"])
    need(0 <= wage <= fraction(d["wage_cap"]) and effort == 0 and d["effort_cost"] > 0, "Wage or effort constraint")
    need(g*g*wage >= R*R, "Good type participation fails")
    if v["selected_regime"] in ("good_type_only", "good_only"):
        need(b*b*wage < R*R, "Bad type does not strictly reject")
    elif v["selected_regime"] in ("pooling", "both_types"):
        need(b*b*wage >= R*R, "Bad type participation fails")
    else:
        raise Unsupported("Only constant wages with pooling or exclusion are supported")
    if v["selected_regime"]=="good_only":
        support(v.get("rule","constant_wage_zero_effort")=="constant_wage_zero_effort",
                "Unexpected wage or effort rule")
        return "Participation, constant wages, zero-effort incentives and discounted profit", float(-wage), float(-wage)
    return "Participation, constant wages, zero-effort incentives and discounted profit", exact(-wage), float(-wage)
