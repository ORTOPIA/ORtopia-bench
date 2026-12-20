"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F
from decimal import Decimal as D, localcontext


def evaluate(c, s):
    # Check the fixed low-price policy and its submitted regret bound.
    lo,hi = c["price_interval_cents"]
    price = s["policy_price_cents"]
    assert type(price) is int and lo <= price <= hi
    if price != lo:
        raise NotImplementedError("A general constant price requires its own regret certificate")
    x = c["inventory"]
    rate = F(c["reference_units"],c["reference_weeks"])
    assert 0 < rate <= c["max_rate"]
    with localcontext() as context:
        context.prec = 60
        mass = (-D(x)).exp()
        loss = D(0)
        for k in range(x):
            loss += (x-k)*mass
            mass *= D(x)/(k+1)
        bound = 1-D(lo)/D(hi)*(1-loss/x)
        assert bound <= D(str(s["regret_upper"])) <= 1 and s["lower"] == 0
        return bound



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'field_case_20261207') != 'field_case_20261207':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Fixed low-price policy and a Poisson regret upper bound. The value is the bound.",
            "optimality_checked": False, "value": score,
            "feasibility_passed": True,
            "objective_kind": "policy_upper_bound", "objective_verified": False,
            "verified_objective_interval": [None, str(value)]}
