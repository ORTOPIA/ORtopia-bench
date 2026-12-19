"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'RideAustin-2017-03-25-ten-minute-epoch') != 'RideAustin-2017-03-25-ten-minute-epoch':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0451(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction

def vec(a):
    return [n(k) for k in a]

class Violated(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def c0451(x, d):
    ii = set()
    jj = set()
    obj = 0.0
    for pair in d['assignments']:
        i, j = ints(pair)
        req(0 <= i < len(x['vehicles']) and 0 <= j < len(x['customers']), 'invalid index')
        req(i not in ii and j not in jj, 'duplicated match')
        ii.add(i)
        jj.add(j)
        obj += n(x['V']) * x['cost_seconds'][i][j] - x['customers'][j]['wait_s']
    return obj
