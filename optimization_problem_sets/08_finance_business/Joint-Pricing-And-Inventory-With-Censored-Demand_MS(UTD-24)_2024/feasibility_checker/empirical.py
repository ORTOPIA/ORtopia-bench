"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(C, S):
    fit = C["fit"]
    a,b = F(str(fit["intercept"])),F(str(fit["decrease"]))
    w = F(str(fit["residual_abs_median"]))
    p = F(S["policy"]["constant_price"])
    y = F(S["policy"]["order_up_to"])
    h,g = F(C["holding_cost"]),F(C["lost_sales_penalty"])
    assert F(C["price_lower"]) <= p <= F(C["price_upper"]), "Price outside interval"
    assert F(C["opening_stock"]) <= y <= F(C["stock_bound"]), "Order level outside stock bounds"
    assert a-b*p >= w
    rate=a-b*p
    # Integrate each piece of the payoff against 3(1-e^2/w^2)/(4w).
    cut=max(-w,min(w,y-rate))
    def integral(m,k,left,right):
        def primitive(x):return 3/(4*w)*(k*x+m*x*x/2-k*x**3/(3*w*w)-m*x**4/(4*w*w))
        return primitive(right)-primitive(left)
    lower=C['periods']*(integral(p+h,(p+h)*rate-h*y,-w,cut)+integral(-g,p*y-g*(rate-y),cut,w))

    assert lower == F(S["expected_exact"]) and math.isclose(float(lower),S["expected_value"])
    return lower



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
