"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0006-Mediterranean-Harvest' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0006-Mediterranean-Harvest') != 'P0006-Mediterranean-Harvest':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade6(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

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

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def grade6(x, d):
    plan = d['plan']
    B = x['B']
    C = x['crops']
    assert len(plan) == len(C)
    ar = [0.0, 0.0]
    score = 0
    for c, (b, uv) in zip(C, plan):
        b = integ(b)
        req(0 <= b < 4, 'interval')
        assert len(uv) == 2
        uv = list(map(num, uv))
        for j, y in enumerate(uv):
            i = (b >> j) % 2
            l, u = c['level_ha'][j][i]
            req(l - 1e-06 <= y <= min(u,x['b'][j]) + 1e-06, 'crop interval')
            ar[j] += y
            score -= c['per_kha'][j] * y
        w = c['weights'][b]
        for r, (v, z) in enumerate(c['kg']):
            supply = uv[0] * v + uv[1] * z
            demand = 1000 * c['D'][r]
            score += (c['P'] * min(demand, supply) + c['O'] * max(0, supply - demand)) * w[r] / sum(w)
    req(all((u <= v + 1e-06 for u, v in zip(ar, B))), 'regional area')
    return score
