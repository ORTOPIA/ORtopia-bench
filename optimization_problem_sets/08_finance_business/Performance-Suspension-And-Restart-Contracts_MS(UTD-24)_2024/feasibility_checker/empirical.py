"""Independent primal checks for the registered empirical instance."""
import json
import math

def evaluate(c, s):
    mu,base,rho,r = c["mu"],c["base_rate"],c["rho"],c["r"]
    b,fee,W = c["effort_cost"],s["event_bonus"],s["promised_utility"]
    assert (mu-base)*fee >= b-1e-10, "Incentive condition violated"
    assert math.isclose(rho*W,s["flow"]+mu*fee-b) and 0 <= W <= c["W_cap"]
    assert s["flow"] >= b and fee >= 0 and s["initial_setup"] == c["start_cost"]
    value = (c["event_reward"]*mu-(c["work_cost"]-b)-s["flow"]-mu*fee)/r-c["start_cost"]
    assert math.isclose(value,s["principal_profit"])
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
