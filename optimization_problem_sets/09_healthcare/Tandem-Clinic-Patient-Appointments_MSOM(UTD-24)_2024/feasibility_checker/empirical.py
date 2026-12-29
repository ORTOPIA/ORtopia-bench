"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0001-RFID-three-station-consecutive-clinic-days' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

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
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def grade1(x, d):
    c = x['costs_times_two']
    K = x['K']
    N = x['N']
    T = x['T']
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
    cost = 0
    for i, j in product(range(K), range(N)):
        a = val('a', i, j)
        req(max(val('a', i - 1, j) if i else 0, val('a', i, j - 1) if j else 0) - 1e-06 <= a <= T[j] + 1e-06 and (i + j > 0 or eq(a, 0)), 'appointment')
        for w, D in enumerate(x['D']):
            u = val('s', w, i, j)
            r = v = a
            if j:
                prev = val('s', w, i, j - 1) + D[i][j - 1]
                r = max(a, prev)
                req(eq(val('r', w, i, j), r), 'ready')
                cost += c['L'] * (r - prev)
            if i:
                prev = val('s', w, i - 1, j) + D[i - 1][j]
                v = max(a, prev)
                req(eq(val('v', w, i, j), v), 'machine')
                cost += c['R'] * (v - prev)
            req(u >= max(r, v) - 1e-06, 'service')
            cost += c['W'] * (u - r) + c['I'] * (u - v)
            if i == K - 1:
                f = val('f', w, j)
                req(f >= max(T[j], u + D[i][j]) - 1e-06, 'finish')
                cost += c['O'] * (f - T[j])
    return cost / (2 * len(x['D']))
