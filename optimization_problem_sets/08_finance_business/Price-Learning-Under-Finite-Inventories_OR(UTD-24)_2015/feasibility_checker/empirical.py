"""Independent primal checks for the registered empirical instance."""
import json
import math

def evaluate(c, s):
    a,b = c["environment"]["beta_true"]
    p = s["policy"]["constant_price"]
    assert type(p) in (int, float) and c["p_l"] <= p <= c["p_h"], "Price outside interval"
    q = 1/(1+math.exp(-a-b*p))
    T,H,stock = c["T"],c["S"],c["C"]
    value = T*p*sum(min(j,stock)*math.comb(H,j)*q**j*(1-q)**(H-j) for j in range(H+1))
    assert math.isclose(value,s["expected_value"],rel_tol=1e-10), "Expected sales mismatch"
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
