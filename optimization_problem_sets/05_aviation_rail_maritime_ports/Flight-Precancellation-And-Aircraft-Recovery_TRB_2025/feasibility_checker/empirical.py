"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0080-JETBLUE-FAA-20230111-0745') != 'P0080-JETBLUE-FAA-20230111-0745':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade80(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def grade80(x, d):
    pre = set(d['advance_cancelled'])
    assert pre <= x['flights'].keys() and set(d['policy']) == x['scenarios'].keys()
    score = len(pre) * x['cost']['advance']
    for k, sc in x['scenarios'].items():
        a = d['policy'][k]
        paths = a.get('routes', a)
        used = set()
        dest = Counter()
        v = 0
        assert set(paths) == x['aircraft'].keys()
        for key, tail in x['aircraft'].items():
            t = tail['release']
            loc = tail['origin']
            r = paths[key]
            for f, delay in r['legs'] if isinstance(r, dict) else r:
                flight = x['flights'][f]
                req(f not in used | pre and f in tail['eligible'] and (delay in x['delay_grid']) and (flight['origin'] == loc), 'assignment')
                dep = flight['depart'] + delay
                arr = flight['arrival'] + delay
                req(t <= dep and arr <= x['horizon'] and (not sc['start'] <= dep + flight['prior_taxi'] < sc['end']), 'turn or ground restriction')
                v += delay + (key != flight['tail']) * x['cost']['swap']
                used.add(f)
                t = arr + x['turn']
                loc = flight['destination']
            dest[loc] += 1
        v += len(x['flights'].keys() - used - pre) * x['cost']['realtime'] + sum((max(0, q - dest[i]) * x['cost']['base'] for i, q in x['end_targets'].items()))
        score += F(*sc['probability']) * v
    return score
