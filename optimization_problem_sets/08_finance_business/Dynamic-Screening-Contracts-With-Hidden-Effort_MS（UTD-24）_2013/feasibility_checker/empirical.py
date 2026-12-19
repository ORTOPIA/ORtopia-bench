"""Independent primal checks for the registered empirical instance."""
import json
import math

def evaluate(c, s):
    w = s["wage"]
    assert 0 <= w <= c["cM"], "Wage outside the contract domain"
    if s["effort"] != 0:
        raise NotImplementedError("This contract form uses constant wages and zero effort")
    assert c["g_high"] > 0 and c["r"] > 0
    assert len(s["agent_utilities"]) == 2
    for theta,u in zip([c["theta_b"],c["theta_g"]], s["agent_utilities"]):
        assert math.isclose(theta*math.sqrt(w),u) and theta*math.sqrt(w) >= c["R"], "Participation violated"
    assert math.isclose(c["p_b"]+c["p_g"],1) and s["normalized_profit"] == -w
    return -w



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
