"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0431-Hangu-three-class-busy-hour') != 'P0431-Hangu-three-class-busy-hour':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0431(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter
from fractions import Fraction
EPS = 1e-07

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def vec(a):
    return [n(k) for k in a]

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def need(test, why):
    if not test:
        raise Unknown(why)

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def c0431(x, d):
    order = ints(d['order'])
    slots = ints(d['slots'])
    T = x['horizon_seconds']
    N = len(x['scenarios'])
    req(Counter(order) == Counter(dict(enumerate(x['roster_counts']))), 'visit type counts')
    req(len(slots) == len(order) and slots == sorted(slots) and (slots[0] >= 0) and (slots[-1] <= T), 'appointment order or horizon')
    num, den = x['beta']
    need(0 < num <= den and x['p'] == 1, 'unsupported beta')

    def tail(v):
        a, b = divmod(N*num, den)
        z = sorted(v, reverse=True)
        return (sum(z[:a]) * den + (z[a] * b if b else 0)) / (N*num)
    fin = [0] * N
    for j, k in enumerate(order):
        wait = [max(u - slots[j], 0) for u in fin]
        req(tail(wait) + den / num * x['wasserstein_seconds'] <= x['planning_tolerances_seconds'][k] + EPS, 'robust wait at position ' + str(j))
        fin = [slots[j] + w + z['durations_seconds'][j][k] for w, z in zip(wait, x['scenarios'])]
    return tail([max(u - T, 0) for u in fin])
