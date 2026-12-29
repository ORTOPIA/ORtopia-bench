"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c, s):
    T = c["periods"]
    value = F(0)
    assert set(s["policy"]) == {item["fit"]["brand"] for item in c["items"]}
    for item in c["items"]:
        fit = item["fit"]
        price = F(s["policy"][fit["brand"]]["constant_price"])
        a,b = F(str(fit["intercept"])),F(str(fit["decrease"]))
        lo,hi = map(F,item["price_range"])
        assert lo <= price <= hi, "Price outside interval"
        y = F(item["stock"])
        rate = a-b*price
        width = F(item["width_to_mean"])*rate
        assert y >= 0 and rate >= width >= 0
        if width == 0:
            value += price*min(y,T*rate)
            continue
        # Expected unsold stock from the convolution of T uniforms.
        threshold = (y-T*(rate-width))/(2*width)
        surplus = sum((-1)**i*math.comb(T,i)*max(F(0),threshold-i)**(T+1) for i in range(T+1))/math.factorial(T+1)
        value += price*(y-2*width*surplus)
    assert value == F(s["expected_exact"]) and math.isclose(float(value),s["expected_value"])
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
