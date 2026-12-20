"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'field_case_20261207') != 'field_case_20261207':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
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
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score,
            "feasibility_passed": True,
            "objective_kind": "discounted_revenue", "objective_verified": True,
            "objective_exact": str(value)}


from fractions import Fraction as F

def evaluate(c, s):
    assert set(s) <= {'prices', 'optimal', 'value', 'upper'}
    assert type(s['prices']) is list and len(s['prices']) == 2 and all((type(q) in (str, int, float) for q in s['prices']))
    p = F(c['reference_price_cents'], 100)
    q = F(c['reference_units'], c['reference_weeks'])
    a = q / p
    U = F(7, 5) * p
    g = F(9, 10)
    r = p
    total = 0
    offers = list(map(F, s['prices']))
    assert len(offers) == 2 and min(offers) >= 0 and (max(offers) <= U)
    b = 2 * q
    assert b - (a + a / 8) * U >= 0 and U >= b / (2 * a)
    rstar = b + a * U / 2
    peak = rstar / (2 * (a + a / 2))
    assert 0 <= peak <= U
    cap = (rstar * peak - (a + a / 2) * peak * peak) / (1 - g)
    for i in range(400):
        y = offers[i % 2]
        eta = a / 2 if r > y else a / 8
        total += g ** i * y * (b - a * y + eta * (r - y))
        r = (r + y) / 2
    if 'value' in s:
        assert total <= F(s['value']) <= total + g ** 400 * cap
    from reference499_verify import cycle_revenue
    exact = cycle_revenue(offers, p, F(1, 2), g, b, a, a/2, a/8)
    assert total <= exact <= total + g**400 * cap
    return exact
