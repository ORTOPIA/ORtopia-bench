"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0067-Meituan-lunch-AJRP') != 'P0067-Meituan-lunch-AJRP':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade67(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def grade67(x, d):
    k = list(map(integ, by(d, 'dispatch_counts', 'future_dispatch_counts')))
    P = x['profiles']
    den = x['denominator']
    c = x['current']
    y = []
    cost = 0
    used = []
    assert not any(x['prior_busy']) and len(k) == 4
    for r in d['routes']:
        if type(r) == dict:
            r = by(r, 'customers', 'ordered_customers', 'route', 'route_with_return')
        if r and r[0] == 0:
            r = r[1:]
        if r and r[-1] == 0:
            r = r[:-1]
        if not r:
            continue
        assert all((1 <= v <= len(c['demand']) for v in r))
        y.extend(r)
        req(sum((c['demand'][v - 1] for v in r)) <= x['Q'], 'route capacity')
        t = j = 0
        for v in r:
            t += c['travel'][j][v]
            req(t <= x['limit'], 'deadline')
            cost += t
            t += x['dwell']
            j = v
        used.append(t + c['travel'][j][0])
    req(sorted(y) == list(range(1, len(c['demand']) + 1)) and len(used) <= x['K'], 'coverage')
    for i, v in enumerate(k):
        req(0 <= v < len(P[i]) and P[i][v] is not None, 'future plan')
        req((v + sum((t > (i + 1) * x['period'] for t in used))) * den + sum((P[j][k[j]][i - j] for j in range(i))) <= x['K'] * den, 'driver availability')
    return cost + sum((P[i][v][0] for i, v in enumerate(k))) / den
