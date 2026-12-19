"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0536-HANGU-UNIQUE-HALFDAY-13') != 'P0536-HANGU-UNIQUE-HALFDAY-13':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0536(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

class Violated(Exception):
    pass

def vec(a):
    return [n(k) for k in a]

def req(test, why):
    if not test:
        raise Violated(why)

def c0536(x, d):
    A = vec(d['appointments_seconds'])
    req(len(A) == x['jobs'] + 1 and A[0] == 0, 'appointment count or initial time')
    t = 0
    for v in x['samples']:
        b = 0
        for z, a in zip(v['seconds'], A[1:]):
            end = b + z
            t += max(0, end - a) * x['rates']['patient_wait'] + max(0, a - end) * x['rates']['physician_idle']
            b = max(end, a)
    return t / x['draws']
