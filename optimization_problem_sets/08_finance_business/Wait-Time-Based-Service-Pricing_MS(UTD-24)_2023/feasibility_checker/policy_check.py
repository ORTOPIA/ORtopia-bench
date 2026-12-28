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


def check_claim(value, lower, upper, name):
    if value is None:
        return
    need(type(value) in (int, float, str), f"Invalid {name}")
    x = float(Q(str(value)))
    need(math.isfinite(x) and
         (lower <= x <= upper or math.isclose(x, lower, rel_tol=2e-9, abs_tol=2e-9)
          or math.isclose(x, upper, rel_tol=2e-9, abs_tol=2e-9)),
         f"Reported {name} is inconsistent with the verified policy")


def score_long_run(data, solution, row):
    from decimal import Decimal
    import longrun_adapter as adapter
    # The caller has already checked duplicate keys, identity and finite numbers.
    # Preserve decimal policy coefficients exactly as written.
    raw = json.loads(solution.read_bytes(), parse_float=Decimal)
    v = raw.get("decisions", raw)["variables"]
    ev = row.get("reference_evaluation") or {}
    need(isinstance(ev, dict), "Expected an evaluation object")
    report = dict(passed=True, feasible=True, check_completed=True, state="verified",
                  objective_scope=adapter.SCOPE, objective_verified=True,
                  instance_id=row["instance_id"])
    from pricing_score import evaluate
    if "polynomial_intervals" not in v:
        support(set(v) <= {"idle_price", "busy_price", "breaks", "prices"},
                "Unsupported additional pricing controls")
    result = evaluate(data, v)
    if result["feasible"] is False:
        raise Infeasible(result["reason"])
    support(result["certified"], result.get("reason", "No pricing certificate"))
    lo, hi = result["objective_interval"]
    report.update(objective_sense="max", verified_objective_interval=[lo, hi],
                  numerical_enclosure_verified=True,
                  verification_scope="Stationary feedback revenue per minute, enclosed independently")
    try:
        need(row.get("objective_sense", report["objective_sense"]) == report["objective_sense"],
             "Incorrect objective sense")
        for scope in (row.get("objective_scope"), ev.get("value_scope")):
            need(scope in (None, adapter.SCOPE, data["scope"]), "Incorrect objective scope")
        for value in (row.get("objective_value"), row.get("objective_exact"), ev.get("value")):
            check_claim(value, lo, hi, "objective")
    except (ValueError, ArithmeticError, TypeError) as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation",
                    check_completed=True, reason=str(exc), objective_verified=False)
    return report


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
    if d.get("scope") == "long_run_continuous" and ("idle_price" in v and "service_minutes" not in v):
        need(row.get("instance_id") == case, "Missing or incorrect instance identifier")
        return score_long_run(d, solution, row)
    if any(k.startswith("duration_ticks_by_slot") for k in v):
        support("horizon_slots" in d, "A finite slot menu does not define continuous-time long-run prices")
        total=finite_menu(d, v)
        supplied=row.get("objective_value")
        return dict(passed=None, feasible=True, feasibility_passed=True, check_completed=False,
                    state="finite_policy_only", objective_verified=False,
                    verification_scope="Finite menu, price responses, arrivals and workloads over the submitted slots",
                    finite_total_revenue=total, finite_claim_matches=close(total,supplied),
                    reason="Finite policy verified. A finite total does not establish the long-run average rate.")
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    try:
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

def finite_menu(d, v):
    """Replay every price response and the slot-by-slot Poisson transition.

    Finite total revenue is never used as an infinite-horizon revenue rate.
    """
    a = Q(d["utility_linear_coefficient_eighths"],8)
    cost = Q(d["waiting_cost_quarter_units"],4)
    ticks, slots = d["ticks_per_minute"], d["horizon_slots"]
    need(ticks>0 and d["empty_initial_workload"] is True, "Invalid slot model")
    menu = set(d["menu_duration_ticks"])
    full = "duration_ticks_by_slot_prior_arrivals_in_slot_workload"
    simple = "duration_ticks_by_slot_and_workload"
    patch = "overrides_slot_prior_arrivals_workload_duration_ticks"
    dense = full in v
    changes = {}
    if dense:
        check_fields(v,{full,"default_duration_ticks"})
        need(type(v["default_duration_ticks"]) is int and v["default_duration_ticks"]==0,
             "Unknown tail action")
        rows = v[full]
        cap = len(rows[0])
    else:
        check_fields(v,{simple,patch,"reject_after_arrivals_per_slot"})
        rows, cap = v[simple], v["reject_after_arrivals_per_slot"]
    need(len(rows)==slots and type(cap) is int and cap>0, "Inconsistent number of slots or arrival levels")
    width = len(rows[0][0] if dense else rows[0])
    support(cap*slots*width <= 20_000_000, "Slot table exceeds the in-memory replay size")
    if not dense:
        for rec in v[patch]:
            need(type(rec) is list and len(rec)==4 and all(type(x) is int for x in rec),
                 "Invalid sparse override")
            i,j,k,x=rec
            need(0<=i<slots and 0<=j<cap and 0<=k<width and (i,j,k) not in changes,
                 "Duplicate or out-of-range override")
            changes[i,j,k]=x
    price = {x:a-Q(x,ticks) for x in menu}
    need(0 in menu and all(0<=x<=ticks*d["service_cap_minutes"] and 0<=price[x]<=a for x in menu),
         "Invalid posted price menu")
    # At price a-u the utility-maximizing service is u, and a customer
    # joins if and only if u^2/2 covers the wait cost (including equality).
    reward = {x:float(price[x]*Q(x,ticks)) for x in menu}
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec=66
        mean=Decimal(d["arrival_rate_eighths"])/(8*ticks)
        pmf=[(-mean).exp()]
        for i in range(1,cap):
            pmf.append(pmf[-1]*mean/i)
        tail=float(1-sum(pmf))
    pmf=list(map(float,pmf))
    dist={0:1.0}
    total=0.0
    for i,schedule in enumerate(rows):
        if dense:
            need(len(schedule)==cap, f"Arrival layers missing at slot {i}")
        next_dist={}
        # One bucket per workload. Store the mass-weighted total receipts
        # along paths having exactly the first j arrivals.
        mass={w:(prob,0.) for w,prob in dist.items()}
        for j,prob in enumerate(pmf+[tail]):
            if j<cap:
                row=schedule[j] if dense else schedule
                need(len(row)==width, f"Wrong width at slot {i}, arrival {j}")
                for k,base in enumerate(row):
                    x=changes.get((i,j,k),base)
                    need(type(base) is int and base in menu and x in menu, "Invalid duration menu entry")
                    need(k+x<width, f"Missing workload continuation at {(i,j,k)}")
                    if x and x*x < 2*cost*k*ticks:
                        raise Infeasible(f"Prescribed service rejected at slot {i}, arrival {j}, workload {k}")
            after={}
            for k,(m,r) in mass.items():
                end=max(k-1,0)
                next_dist[end]=next_dist.get(end,0.)+prob*m
                total+=prob*r
                if j<cap:
                    x=changes.get((i,j,k),row[k])
                    m0,r0=after.get(k+x,(0.,0.))
                    after[k+x]=(m0+m,r0+r+m*reward[x])
            mass=after
        dist=next_dist
    need(abs(sum(dist.values())-1)<1e-9, "Probability conservation failed")
    return total


def busy_reward(a, p, busy, t, rate, cap, cost, b):
    """Renewal reward under two prices. Work in exact input rationals."""
    from decimal import Decimal, localcontext
    step=min(cap,(a-busy)/(2*b))
    support(rate>0 and step>0 and cost>0 and b>0, "Unsupported service or waiting-cost parameters")
    threshold=((a-busy)*step-b*step*step)/cost
    if t==0:
        return 0.0
    # For threshold H, let B(w) be the expected count of future admissions
    # before the workload empties. D(x)=B(H)-B(H-x) starts at zero and
    # satisfies D'=rate*(1+D(x)-D(x-step)). Integrate by steps, using
    # the finite delayed-exponential expansion of its fundamental solution.
    def dec(x):
        return Decimal(x.numerator)/x.denominator
    def evaluate_count(x):
        if x<=0:
            return Decimal(0)
        result=Decimal(0)
        for k in range(1+int(x//step)):
            z=dec(rate*(x-k*step))
            # Integral of exp(z)*(-z)^k/k! from 0 to z.
            term=z.exp()
            integral=term-1
            for i in range(1,k+1):
                term*=-z/i
                integral+=term
            result+=integral
        return result
    support(threshold/step<500 and rate*threshold<400, "Renewal integration needs a wider precision budget")
    with localcontext() as context:
        context.prec=80+2*int(rate*threshold)
        count=evaluate_count(threshold)-evaluate_count(threshold-t)
        need(count>=0, "Invalid expected busy-period admissions")
        return float((dec(p*t)+dec(busy*step)*count)/(dec(1/rate+t)+dec(step)*count))


def evaluate(d, v, instance, solution, scratch):
    check_fields(v, {"idle_price", "busy_price", "service_minutes"}, {"rule"})
    a = fraction(d["utility_linear"]) if "utility_linear" in d else Q(d["utility_linear_coefficient_eighths"], 8)
    rate = fraction(d["arrival_rate"]) if "arrival_rate" in d else Q(d["arrival_rate_eighths"], 8)
    b = fraction(d.get("utility_quadratic", .5))
    p, busy, t = (fraction(v[key]) for key in ("idle_price", "busy_price", "service_minutes"))
    need(0 <= p <= a and 0 <= busy <= a and t >= 0, "Price or service duration outside domain")
    best = min(fraction(d["service_cap_minutes"]), (a-p)/(2*b))
    need(abs(t-best) <= Q(1,10**10), "Idle duration is inconsistent with the customer's utility maximum")
    if busy != a:
        support(v.get("rule","idle_price if w == 0 else busy_price") == "idle_price if w == 0 else busy_price",
                "Unsupported price selector")
        cost = Q(d["waiting_cost_quarter_units"],4) if "waiting_cost_quarter_units" in d else fraction(d["waiting_cost"])
        value = busy_reward(a,p,busy,best,rate,fraction(d["service_cap_minutes"]),cost,b)
        return "Predictable idle and busy prices, best response, regenerative busy periods and long-run revenue", value, value
    value = p*best/(1/rate+best)
    return "Idle-only admission, duration and exact renewal reward", exact(value), float(value)
