"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0488-calvert-major-oak-2024') != 'P0488-calvert-major-oak-2024':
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
from collections import Counter
from itertools import product

def verify(a, sol):
    Q = F
    d = a['burn_tons']
    z = a['production_tons']
    assert len(d) == len(z) == 4 and sum(d) > sum(z)
    assert (a['horizon'], a['lead_time'], a['supply'], a['holding_cost'], a['lost_sales_penalty'], a['initial_inventory'], a['initial_pipeline']) == (4, 1, 'min(q,Z)', 1, 8, 0, [0])
    hist = Counter()
    values = Counter()
    stock_sets = [set() for _ in range(4)]
    actions = [set() for _ in range(4)]
    for shock in product(range(4), repeat=6):
        w = Q(0)
        cost = Q(8 * sum(d), 4)
        for t in range(1, 5):
            stock_sets[t - 1].add(w)
            q = Q(sol['policy'][str(t)].get(str(w), sol['off_support_order'])) if t < 4 else Q(sol['terminal_order'])
            assert 0 <= q <= max(z)
            actions[t - 1].add(q)
            if t == 1:
                w = min(q, z[shock[0]])
                continue
            demand = d[shock[2 * t - 3]]
            end = max(w - demand, 0)
            cost += end + 8 * max(demand - w, 0)
            if t < 4:
                w = end + min(q, z[shock[2 * t - 2]])
        values[cost] += 1
    ub = sum((x * n for x, n in values.items())) / 4096
    return ub
