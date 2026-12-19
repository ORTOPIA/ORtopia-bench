"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'household_tank1_resets') != 'household_tank1_resets':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(j, s):
    C = j['capacity']
    k = j['max_reset_interval_days']
    g = F(j['discount'])
    cp, cf, pen, risk = [F(j[key]) for key in ('purchase_per_unit', 'purge_per_unit', 'shortage_per_unit', 'age_cost_per_unit_per_day')]
    dist = [(int(w), n) for w, n in j['day_histogram'].items()]
    N = sum((n for w, n in dist))
    assert N == j['eligible_days']

    def running(age, y, w):
        return pen * max(w - y, 0) + risk * age * min(w, y)
    act = s['actions_by_age_and_opening_inventory']
    fresh = next((v for row in act.values() for r, v in row if r))
    assert set(act) == {str(t) for t in range(k + 1)}
    cost = {}
    discount = {}
    for age in range(k, -1, -1):
        assert len(act[str(age)]) == C + 1
        for x, (reset, y) in enumerate(act[str(age)]):
            assert reset in (0, 1) and 0 <= y <= C
            if reset:
                assert y == fresh
                cost[x, age], discount[x, age] = (cf * x, F(1))
            else:
                assert y >= x and age < k
                cost[x, age] = cp * (y - x) + sum((n * (running(age, y, w) + g * cost[max(0, y - w), age + 1]) for w, n in dist)) / N
                discount[x, age] = g * sum((n * discount[max(0, y - w), age + 1] for w, n in dist)) / N
    base = cp * fresh + sum((n * (running(0, fresh, w) + g * cost[max(0, fresh - w), 1]) for w, n in dist)) / N
    coef = g * sum((n * discount[max(0, fresh - w), 1] for w, n in dist)) / N
    assert 0 <= coef < 1
    reset_value = base / (1 - coef)
    V = {key: cost[key] + disc * reset_value for key, disc in discount.items()}
    return V[j['initial']['inventory'], j['initial']['days_since_flush']]
