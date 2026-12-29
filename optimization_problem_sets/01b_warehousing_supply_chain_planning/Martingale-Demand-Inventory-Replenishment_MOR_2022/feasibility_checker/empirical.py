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
            "optimality_checked": False, "value": score}


from fractions import Fraction as F

def evaluate(c, s):
    assert set(s) <= {'first', 'switch', 'optimal', 'value', 'lower'}
    assert not any((isinstance(s[k], bool) for k in ('first', 'switch')))
    freq = {int(x): n for x, n in c['weekly_sales_histogram'].items()}
    U = max(freq)
    mu = F(sum((x * n for x, n in freq.items())), sum(freq.values()))
    b = F(c['backlog_unit_cost'])
    assert b>0 and c['periods']==2 and c['holding']==1
    x = F(s['first'])
    k = F(s['switch'])
    assert 0 <= k <= U and 0 <= F(c['initial_stock']) <= x <= U
    points = []
    for d in sorted({F(0), x, k, F(U)}):
        y = max(x - d, 0) if d <= k else F(U)
        assert 0 <= y <= U and y >= x - d

        def loss(y, d):
            return max(y - d, 0) + b * max(d - y, 0)
        g = loss(x, d) + ((U - d) * loss(y, 0) + d * loss(y, U)) / U
        points.append((d, g))
    # The loss is convex on each interval. Include the right limit at
    # a discontinuous switch when taking the supremum over rational demands.
    if k < U:
        points.append((k, loss(x, k) + (U - k)))
    slopes = {(z - v) / (t - d) for d, v in points for t, z in points if t > d}
    dual = min((max((v + m * (mu - d) for d, v in points)) for m in slopes))
    if 'value' in s:
        assert F(s['value']) == dual
    return dual
