"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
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
            "optimality_checked": False, "value": score}


def evaluate(case, sol):
    """Charge one constant price at positive inventory and stop at stockout."""
    if set(sol) - {'positive_stock_price_USD', 'policy', 'policy_value_USD', 'status', 'candidate_prices', 'search_seconds', 'full_policy_upper_USD'}:
        raise NotImplementedError('Use one scalar positive_stock_price_USD')
    p = sol['positive_stock_price_USD']
    assert type(p) in (int, float) and p >= 0 and math.isfinite(p)
    seq = case['evidence']['daily_entries']
    rate = sum(seq) / len(seq)
    m = case['evidence']['displayed_USD']
    assert case['WTP_uniform_max'] == 2 * m and case['Lambda'] == rate and (0 <= p <= 2 * m)
    assert min(rate / 2 - case['capacity'] / case['T'], *[rate / 2 - g / t for g, t in zip(case['sales_targets'], case['checkpoints'])], *[rate * m / 2 - g / t for g, t in zip(case['revenue_targets'], case['checkpoints'])]) > 0

    def survival(n, t):
        x = t * rate * (1 - p / (2 * m))
        return 1 - math.exp(-x) * sum((x ** k / math.factorial(k) for k in range(n)))
    C = case['capacity']
    v = p * sum((survival(k, case['T']) for k in range(1, C + 1)))
    for t, g, h in zip(case['checkpoints'], case['sales_targets'], case['revenue_targets']):
        for k in range(C + 1):
            mass = (1 if k == 0 else survival(k, t)) - (survival(k + 1, t) if k < C else 0)
            v -= mass * (case['sales_penalty'] * max(0, g - k) + case['revenue_penalty'] * max(0, h - k * p))
    if 'policy_value_USD' in sol:
        assert abs(v - sol['policy_value_USD']) < 1e-05
    return v
