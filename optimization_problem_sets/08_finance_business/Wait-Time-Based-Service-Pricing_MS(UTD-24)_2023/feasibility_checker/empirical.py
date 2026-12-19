"""Independent primal checks for the registered empirical instance."""
import json
import math

def evaluate(c, s):
    cap, slope, lam = c["max_paid_hours"], c["utility_slope_at_zero"], c["Lambda"]
    p = s["idle_price"]
    assert 0 <= p <= slope and s["busy_price"] >= 0, "Invalid price"
    if s["busy_price"] != slope:
        raise NotImplementedError("This replay supports policies admitting arrivals only when idle")
    hours = cap*(1-p/slope)
    assert math.isclose(hours, s["accepted_hours"])
    value = lam*p*hours/(1+lam*hours)
    assert math.isclose(value,s["expected_USD_per_hour"]), "Renewal reward mismatch"
    return value



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
