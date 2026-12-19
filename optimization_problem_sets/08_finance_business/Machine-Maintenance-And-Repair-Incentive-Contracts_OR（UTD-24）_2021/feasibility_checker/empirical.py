"""Independent primal checks for the registered empirical instance."""
import json
import math

def evaluate(c, s):
    u,d,r = 1/c["MTBF_hours"], 1/c["MTTR_hours"], c["r"]
    U,V = s["W_up"],s["W_down"]
    up,down = s["extra_up"],s["extra_down"]
    assert min(U,V,up,down) >= 0
    assert math.isclose(r*U,up+u*(V-U)) and math.isclose(r*V,down+d*(U-V)), "Promised utility mismatch"
    assert r*U+1e-11 >= up+c["c_up"]+c["up_to_down_shirk"]*(V-U)
    assert r*V+1e-11 >= down+c["c_down"]+c["down_to_up_shirk"]*(U-V)
    j = s["principal_profit"]
    jdown = (d*j-c["c_down"]-down)/(r+d)
    assert math.isclose(r*j,c["R"]-c["c_up"]-up+u*(jdown-j)), "Principal Bellman residual"
    return j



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
