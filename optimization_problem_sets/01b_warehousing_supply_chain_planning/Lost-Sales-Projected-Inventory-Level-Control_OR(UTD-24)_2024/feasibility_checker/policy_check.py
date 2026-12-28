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
    from inventory_score import evaluate
    scores = evaluate(data, v)
    stock, pil = scores["all_policy"], scores["pil"]
    for part in (stock, pil):
        if not part["verified"]:
            if part["reason_type"] == "NotImplementedError":
                raise Unsupported(part["error"])
            raise ValueError(part["error"])
    lo = hi = stock["value"]
    report.update(objective_sense="min", objective_value=lo, objective_exact=stock["exact"],
                  pil_target=pil["target"], pil_interval=[pil["lower"], pil["upper"]],
                  pil_lower_exact=pil["lower_exact"], pil_upper_exact=pil["upper_exact"],
                  verification_scope="Exact average cost of the stock policy and separate PIL enclosure")
    try:
        need(row.get("objective_sense", report["objective_sense"]) == report["objective_sense"],
             "Incorrect objective sense")
        for scope in (row.get("objective_scope"), ev.get("value_scope")):
            need(scope in (None, adapter.SCOPE, data["scope"]), "Incorrect objective scope")
        for value in (row.get("objective_value"), row.get("objective_exact"), ev.get("value")):
            check_claim(value, lo, hi, "objective")
        if ev.get("pil") is not None:
            other = ev["pil"]
            need(isinstance(other, dict), "Expected a PIL evaluation object")
            target = float(Q(pil["target"]))
            for field in ("target", "target_exact"):
                check_claim(other.get(field), target, target, "PIL target")
            for field in ("value", "value_exact"):
                check_claim(other.get(field), pil["lower"], pil["upper"], "PIL cost")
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
    if d.get("scope") == "long_run_continuous" and ("all_policy_orders" in v or "pil_target" in v):
        need(row.get("instance_id") == case, "Missing or incorrect instance identifier")
        return score_long_run(d, solution, row)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    if finite_policy(d, v):
        exact_cost = isinstance(submitted,dict) and "exact_average_cost" in submitted
        scope, costs = finite_costs(d, v, exact_cost)
        # A total or mean over a finite horizon must not be scored
        # against an unlabelled stationary cost.
        result = finite_report(scope, costs, submitted, claim)
        result["requires_explicit_objective_scope"] = True
        return result
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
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

def finite_policy(d, v):
    return ("policy" in v or ("constant_order" in v and ("order_cap" in d or "horizon" in d))
            or (isinstance(v.get("rule"),str) and v["rule"].startswith("q[t+1]")))


def finite_report(scope, costs, evidence, claim):
    """Keep period-average and total costs distinct, including the unit of the submitted scalar."""
    h = len(costs)-1
    total = sum(costs[1:]) if isinstance(costs[0],Q) else math.fsum(costs[1:])
    average = total/h
    evaluation = {"expected_total_cost":float(total),"expected_average_cost":float(average),
                  "cost_periods_inclusive":[1,h]}
    total_unit = "finite_horizon_expected_total_cost"
    average_unit = "finite_horizon_expected_average_cost"
    unit, objective = total_unit, float(total)
    try:
        ref = {} if evidence is None else evidence
        need(type(ref) is dict, "Expected named finite-horizon cost fields")
        for field, expected in (("expected_total_cost",total),("expected_average_cost",average),
               ("expected_cost_periods_0_through_horizon_minus_1",math.fsum(costs[:-1]))):
            if field in ref:
                need(close(expected,ref[field]), f"Incorrect {field}")
        if "exact_average_cost" in ref:
            need(isinstance(average,Q) and fraction(ref["exact_average_cost"])==average,
                 "Incorrect exact average cost")
            evaluation["exact_average_cost_verified"] = True
        if "expected_cost_by_period_from_zero" in ref:
            compare(list(map(float,costs)),ref["expected_cost_by_period_from_zero"])
        for field,expected in (("first_cost_period",1),("last_cost_period",h),
                               ("cost_periods_inclusive",[1,h])):
            if field in ref:
                compare(expected,ref[field])
        if "value_scope" in ref:
            need(ref["value_scope"] in (total_unit,average_unit), "Conflicting cost horizon or units")
        # A naked scalar is always checked as the total. An average needs
        # explicit units or both named values and the exact averaging window.
        named = {"expected_average_cost","expected_total_cost"} <= ref.keys()
        window = ({"first_cost_period","last_cost_period"} <= ref.keys()
                  or "cost_periods_inclusive" in ref)
        if (ref.get("value_scope")==average_unit or
            ("value_scope" not in ref and named and window and claim is not None
             and close(average,claim) and not close(total,claim))):
            unit, objective = average_unit, float(average)
        if ref.get("value") is not None:
            need(close(objective,ref["value"]), "Reported value conflicts with finite cost units")
        if claim is not None:
            need(close(objective,claim), "Incorrect finite-horizon objective")
    except (TypeError, ValueError, ArithmeticError) as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective, objective_scope=unit, evaluation=evaluation)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=True, objective_scope=unit,
                objective_value=objective, evaluation=evaluation)


def finite_costs(d, v, exact_cost=False):
    """Finite-horizon orders before demand. Charge periods 1 through H, including terminal stock."""
    support(d.get("lead_time")==1 and "horizon" in d and "order_cap" in d,
            "Finite order tables require one-period lead time and a horizon")
    h, cap = d["horizon"], d["order_cap"]
    support(type(h) is int and h > 0 and type(cap) is int and cap >= 0 and
            all(type(x) is int and x >= 0 for x in d["demand"]), "Integer stock grid required")
    if "constant_order" in v:
        check_fields(v, {"constant_order"})
        q = fraction(v["constant_order"])
        if q.denominator != 1 or not 0 <= q <= cap:
            raise Infeasible(f"Constant order must be an integer between 0 and {cap}")
        amount = int(q)
        def order(t,i):
            return amount
    elif "policy" in v:
        check_fields(v, {"policy"})
        table = v["policy"]
        need(isinstance(table,list) and len(table)==h, "Missing period in finite order policy")
        for t,row in enumerate(table):
            need(isinstance(row,list) and len(row)==1+t*cap and
                 all(type(q) in (int,float) and math.isfinite(q) for q in row),
                 f"Expected one order for each opening stock at period {t}")
            if any(q!=int(q) or not 0<=q<=cap for q in row):
                raise Infeasible(f"Order must be an integer between 0 and {cap} at period {t}")
        def order(t,i):
            return int(table[t][i])
    else:
        check_fields(v, {"inputs","rule","target"})
        support(v["rule"] == "q[t+1] = min(order_cap, max(demand), max(0, target - I[t])) for 0 <= t < horizon"
                and v["inputs"] == ["I[t]","order_cap","demand","horizon"],
                "Unknown finite target rule or information set")
        target = v["target"]
        need(type(target) is int and target>=0, "Expected nonnegative integer target")
        bound = min(cap,max(d["demand"]))
        def order(t,i):
            return min(bound,max(0,target-i))
    law = list(zip(d["demand"],d["masses"],strict=True))
    need(all(p >= 0 for _,p in law) and abs(sum(p for _,p in law)-1)<1e-12, "Invalid demand distribution")
    zero, holding, lost = 0., d["holding"], d["lost"]
    if exact_cost:
        zero, holding, lost = Q(0), fraction(holding), fraction(lost)
        law = [(demand,fraction(p)) for demand,p in law]
        support(sum(p for _,p in law)==1, "Exact probability law unavailable for the stated rational cost")
    mass = {0:zero+1}
    cost = []
    for t in range(h+1):
        nxt = {}
        period = zero
        for stock, weight in mass.items():
            if t < h:
                q = order(t,stock)
            for demand,prob in law:
                flow = prob*weight
                left = max(0,stock-demand)
                # Period zero is a diagnostic only and is never charged.
                period += flow*(holding*left + lost*max(0,demand-stock))
                if t < h:
                    nxt[left+q] = nxt.get(left+q,zero) + flow
        need(abs(math.fsum(mass.values())-1)<1e-9, "Inventory probability mass changed")
        cost.append(period)
        mass = nxt
    return "Finite-horizon integer orders and costs in periods 1 through H", cost


def finite_orders(d, v):
    scope, costs = finite_costs(d, v)
    total = math.fsum(costs[1:])
    return scope,total,total


def evaluate(d, v, instance, solution, scratch):
    if finite_policy(d, v):
        return finite_orders(d, v)
    if "constant_order" in v:
        check_fields(v, {"constant_order"})
        q = fraction(v["constant_order"])
        need(q >= 0, "Negative order")
        if q == 0:
            cost = sum(m*y for m,y in zip(d["masses"],d["demand"],strict=True))*d["lost"]
            return "Zero-order long-run lost sales cost", cost, cost
        return "Nonnegative constant order before demand with the prescribed lead time", None, None
    check_fields(v, {"target"}, {"inputs","rule"})
    if "rule" in v or "inputs" in v:
        support(v.get("rule")=="After receipt and before demand, order q = U - sum_d Pr(d) max(I-d,0) "
                "for delivery next period. Start empty." and
                v.get("inputs")=="Observed inventory and known input demand law.",
                "Unknown or conflicting projected-inventory rule or information")
    target = fraction(v["target"])
    need(target >= 0, "Negative inventory target")
    support(d["lead_time"]==1 and d["demand"]==[0,1,2], "Multi-period lead time requires a pipeline-aware rule")
    if d.get("scope") == "long_run_continuous":
        # A standalone PIL control is also an admissible all-policy candidate.
        # Its exact PIL optimum need not be the optimum over all controls.
        if not target:
            value = sum(fraction(m)*y for m,y in zip(d["masses"],d["demand"],strict=True))*fraction(d["lost"])
            return "Zero PIL target, exact long-run average cost", exact(value), float(value)
        if d.get("order_domain") == "nonnegative_real" and d.get("demand_process") == "iid":
            from longrun519 import solve as solve_long_run
            try:
                result = solve_long_run(d)
            except ValueError:
                result = None
            if result and target == Q(result["pil"]["target"]):
                value = Q(result["pil"]["value"])
                return "Exact cost of the minimizing constant PIL target", exact(value), float(value)
    from model import pil_certificate
    masses = [fraction(x).limit_denominator(1000000) for x in d["masses"]]
    support(sum(masses)==1 and (target+sum(i*m for i,m in enumerate(masses)))*48 in range(96,10001),
            "An exact residual enclosure is unavailable for this inventory mesh")
    lo, hi, _ = pil_certificate(target, masses, fraction(d["holding"]), fraction(d["lost"]))
    return "Projected inventory, nonnegative orders and infinite-horizon cost bounds", {
        "interval_exact":[str(lo),str(hi)], "interval":[float(lo),float(hi)]}, None
