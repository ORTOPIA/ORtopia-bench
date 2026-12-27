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
        if isinstance(submitted,dict) and ("stages" in v or "terminate_after_events" in v):
            for state in ("up","down"):
                if state not in submitted:
                    continue
                reported = submitted[state]
                need(isinstance(reported,dict), f"Invalid evaluation for state {state}")
                for field in ("profit","feasible_profit"):
                    if field in reported:
                        need(close(value[state],reported[field]), f"Incorrect {state} {field}")
                initial = (v["stages"][0][state]["W"] if "stages" in v else v[state]["promise"][0])
                for field in ("agent_utility","extra_payments"):
                    if field in reported:
                        need(close(initial,reported[field]), f"Incorrect {state} {field}")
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
    if isinstance(value,dict) and set(value)=={"up","down"} and all(
            isinstance(x,dict) and set(x)=={"lower","upper"} for x in value.values()):
        # Here "lower" is the independently recomputed return from the
        # submitted policy. The cost-free revenue ceiling is not its return.
        return dict(passed=True, feasible=True, state="verified", check_completed=True,
                    verification_scope=scope, objective_verified=True,
                    evaluation={k:x["lower"] for k,x in value.items()}, payoff_bounds=value)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def event_tables(v):
    """Expose one submitted (payment rate, bonus, promise) per state and event index."""
    if "stages" in v or "stop_after_events" in v:
        check_fields(v, {"policy","stop_after_events","initial_payment","terminal_utility","timing","stages"})
        support(v["policy"]=="event_count" and v["timing"]==
                "Use pre-event state; pay ell continuously and I at the next transition, "
                "then stop directly if the event limit is reached.", "Unknown payment timing")
        support(fraction(v["initial_payment"])==fraction(v["terminal_utility"])==0,
                "Expected no initial transfer and zero utility after termination")
        n, rows = v["stop_after_events"], v["stages"]
        need(type(n) is int and n>0 and type(rows) is list and len(rows)==n, "Incomplete event table")
        def entry(j, state):
            row = rows[j]
            need(type(row) is dict, "Invalid event row")
            check_fields(row, {"events_completed","up","down"})
            need(type(row["events_completed"]) is int and row["events_completed"]==j,
                 f"Invalid event index {j}")
            item = row[state]
            need(type(item) is dict, f"Missing event terms at {state}[{j}]")
            check_fields(item, {"W","H","ell","I","q","continuation_utility"})
            support(fraction(item["q"])==0, "Random termination requires a different contract recurrence")
            return item["ell"],item["I"],item["W"],(item["H"],item["continuation_utility"])
    else:
        check_fields(v, {"terminate_after_events","q","effort","index","up","down"})
        support(fraction(v["q"])==0 and fraction(v["effort"])==1 and
                v["index"]=="number of events already observed, starting at zero",
                "Expected full effort, no termination lottery and elapsed-event indexing")
        n = v["terminate_after_events"]
        need(type(n) is int and n>0, "Invalid termination index")
        for state in ("up","down"):
            need(type(v[state]) is dict, f"Missing {state} schedule")
            check_fields(v[state], {"payment_rate","event_bonus","promise"})
            need(all(type(col) is list and len(col)==n for col in v[state].values()),
                 f"Incomplete {state} schedule")
        def entry(j, state):
            row = v[state]
            return row["payment_rate"][j],row["event_bonus"][j],row["promise"][j],None
    return n, entry


def explicit_event_contract(v, params):
    from decimal import Decimal as D
    def amount(x):
        need(type(x) in (int,float) and math.isfinite(x), "Invalid contract amount")
        return D(str(x))
    def witness(x, value, label):
        need(abs(amount(x)-value) <= D("1e-12")*max(1,abs(value)), f"Incorrect {label}")
    count, entry = event_tables(v)
    r,up,us,down,ds,cu,cd,R = params
    # Direct stopping occurs after the specified event payment. The
    # machine survives in its new state, with the no-agent continuation.
    promised = [D(0),D(0)]
    payoffs = [R*(r+ds)/(r*(r+us+ds)), R*ds/(r*(r+us+ds))]
    for j in range(count-1,-1,-1):
        values, profits = [], []
        for i,(state,mu,shirk,cost) in enumerate((("up",up,us,cu),("down",down,ds,cd))):
            rate, transfer, stated, extra = entry(j,state)
            ell, bonus = amount(rate), amount(transfer)
            where = f"{state}[{j}]"
            if min(ell,bonus)<0:
                raise Infeasible(f"Negative payment at {where}")
            # Compute W and H from the actual cash flows and opposite
            # state's continuation, independently of rounded witnesses.
            future = promised[1-i]
            event = future+bonus
            w = (ell+mu*event)/(r+mu)
            jump = event-w
            if min(w,event)<0:
                raise Infeasible(f"Participation or jump bound fails at {where}")
            witness(stated,w,f"promise at {where}")
            if extra is not None:
                witness(extra[0],jump,f"arrival credit at {where}")
                witness(extra[1],future,f"continuation at {where}")
            # Multiplying by r+mu avoids cancellation when H is small.
            # IC is cost+(shirk-mu)*H <= 0 at every instant in the phase.
            lhs = (mu-shirk)*(r*event-ell)
            rhs = (r+mu)*cost
            gap = lhs-rhs
            eps = D("1e-40")*max(1,abs(lhs),abs(rhs))
            if gap < -eps:
                raise Infeasible(f"Profitable shirking at {where}")
            support(gap > eps, f"Incentive margin too close to a tie at {where}")
            profit = ((R if not i else D(0))-cost-ell+mu*(payoffs[1-i]-bonus))/(r+mu)
            values.append(w)
            profits.append(profit)
        promised,payoffs = values,profits
    return ("All explicit event payments, promises, participation and full-effort incentives",
            dict(up=float(payoffs[0]),down=float(payoffs[1])), None)


def compressed_event_contract(v, params):
    """Evaluate an alternating minimum-cost contract in constant space."""
    from decimal import Decimal as D
    check_fields(v, {"kind","event_count_by_initial_state"}, {"rule"})
    compact = v["kind"]=="event_count_contract"
    if compact:
        support(v.get("rule")=="minimum_cost_backward_induction", "Missing minimum-cost payment rule")
    else:
        support(v["kind"]=="event-count full-effort contract", "Unsupported event contract")
        if "rule" in v:
            # Only the published rule may accompany the canonical schema.
            from layout import policy_for
            template = {key: {"event_count": 0} for key in ("up","down")}
            expected = policy_for(None,{"result":{"initial_states":template}},None)
            support(v["rule"]==expected["rule"], "Unrecognized event-contract payment rule")
    events = v["event_count_by_initial_state"]
    need(type(events) is dict and events.keys()=={"up","down"} and
         all(type(n) is int and n>=0 for n in events.values()), "Missing or invalid initial-state counts")
    if not compact:
        need(events["up"]%2==1 and events["down"]%2==0, "Phase parity mismatch")
    r,up,us,down,ds,cu,cd,R = params
    bu, bd = cu/(us-up), cd/(down-ds)
    a, b = up/(r+up), down/(r+down)
    floor = down*bd/r
    # With continuation x>=0, up uses W=x+bu, H=-bu, I=0 and
    # ell=r*W+up*bu. Down uses W=max(floor,b*x), H=r*W/down,
    # ell=0 and I=W+H-x. Thus I>=0, H>=bd in down, W+H>=0
    # and r*W=ell+mu*H in either state for every possible x.
    # Down promises iterate max(floor,b*(x+bu)) every two events.
    # Its fixed-point expression needs only one geometric power.
    def down_promise(n):
        if not n:
            return D(0)
        start = floor if n%2 else max(floor,b*bu)
        asymptote = down*bu/r
        return max(floor,asymptote+(start-asymptote)*b**((n-1)//2))
    # Transfers cancel from total surplus P+W. Apply the two-step
    # affine map analytically and subtract the promised payments.
    up0,down0 = R*(r+ds)/(r*(r+us+ds)), R*ds/(r*(r+us+ds))
    u0,d0 = (R-cu)/(r+up), -cd/(r+down)
    ratio = a*b
    def evaluate_state(state,n):
        if state=="up":
            init = u0+a*down0 if n%2 else up0
            limit = (u0+a*d0)/(1-ratio)
            promise = bu+down_promise(n-1) if n else D(0)
        else:
            init = d0+b*up0 if n%2 else down0
            limit = (d0+b*u0)/(1-ratio)
            promise = down_promise(n)
        surplus = limit+(init-limit)*ratio**(n//2)
        return surplus-promise
    values = {}
    for state, n in events.items():
        value = evaluate_state(state,n)
        if compact:
            # Always working, ignoring all costs and transfers, bounds
            # profit above since effort improves both transition rates.
            upper = R*(down+(r if state=="up" else 0))/(r*(r+up+down))
            need(value<=upper, "Operating revenue bound violated")
            values[state] = {"lower":float(value),"upper":float(upper)}
        else:
            values[state] = float(value)
    return "Alternating phases, minimum-cost payments, incentives and discounted cash flows", values, None


def evaluate(d, v, instance, solution, scratch):
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 60
        params = [Decimal(str(d[k])) for k in
                  ("r","mu_up","mu_up_shirk","mu_down","mu_down_shirk","c_up","c_down","R")]
        r,up,us,down,ds,cu,cd,R = params
        need(0<up<us and 0<ds<down and min(r,R)>0 and min(cu,cd)>=0, "Invalid rates or costs")
        if "terminate_after_events" in v or "stop_after_events" in v:
            return explicit_event_contract(v, params)
        return compressed_event_contract(v, params)
