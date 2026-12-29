"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0001-RFID-three-station-consecutive-clinic-days') != 'P0001-RFID-three-station-consecutive-clinic-days':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade1(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from itertools import product

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def eq(x, y, tol=1e-06):
    return abs(num(x) - float(y)) <= tol + 1e-10 * abs(float(y))

def grade1(x, d):
    K = x['K']
    N = x['N']
    y = d.get('values', {})

    def val(k, *idx):
        name = '.'.join(map(str, [k, *idx]))
        if name in y:
            return num(y[name])
        if 'scenarios' in d and k != 'a':
            a = d['scenarios'][idx[0]][k]
            idx = idx[1:]
        else:
            a = d[k]
        for i in idx:
            a = a[i]
        return num(a)
    from clinic_replay import replay
    result = replay(x, [[val('a', i, j) for j in range(N)] for i in range(K)])
    if set(d) == {'a'}:
        return float(result['q'].mean())
    for w in range(len(x['D'])):
        for i, j in product(range(K), range(N)):
            for key in ('s', 'r', 'v'):
                if (key == 'r' and not j or key == 'v' and not i) and 'scenarios' not in d:
                    continue
                req(eq(val(key, w, i, j), result[key][w,i,j]), key)
        for j in range(N):
            req(eq(val('f', w, j), result['f'][w,j]), 'finish')
        if 'scenarios' in d:
            for key in 'WLIRO':
                if key in d['scenarios'][w]:
                    for idx, expected in enumerate(result[key][w]):
                        req(eq(val(key, w, idx), expected), key)
    return float(result['q'].mean())
