"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I011') != 'I011':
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
import itertools

def verify(case, sol):
    N = len(case['stop_ids'])
    groups = case['clusters']
    depot = case['depot']
    group_of = {i: g for g, members in enumerate(groups) for i in members}
    route = sol['route']
    assert route[0] == route[-1] == depot and sorted(route[1:-1]) == list(range(1, N))
    assert all((type(t) is int for t in route + sol['zone_order']))
    blocks = [(g, list(xs)) for g, xs in itertools.groupby(route[1:-1], key=group_of.get)]
    assert sorted((g for g, _ in blocks)) == list(range(len(groups))) and all((set(p) == set(groups[g]) for g, p in blocks))
    assert sol['zone_order'] == [g for g, _ in blocks]
    assert sum((F(case['demand_cm3'][i]) for i in route[1:-1])) <= F(case['vehicle_capacity_cm3'])
    return F(sum((case['costs_ticks'][i][j] for i, j in zip(route, route[1:]))), case['tick_seconds_denominator'])
