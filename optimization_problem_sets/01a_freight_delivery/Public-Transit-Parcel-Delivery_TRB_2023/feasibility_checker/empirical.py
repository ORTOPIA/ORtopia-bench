"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0279-SP-metro-shared-freight') != 'P0279-SP-metro-shared-freight':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade279(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections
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

def _replay_math1():

    def native(x, z):
        op = x['lines']
        n = len(x['stations'])
        w = x['paths']
        q = x['orders']
        y = set(z['lines'])
        a = set(z['stations'])
        f = set(z['fleets'])
        assert a <= set(range(n)) and y <= set(range(len(op))) and (f <= set(range(len(x['operators']))))
        assert len(y) <= x['max_l'] and len(a) <= x['max_s'] and (len(f) <= x['max_f'])
        price = sum((x['cost_s'][i] for i in a)) + x['cost_f'] * len(f) + x['cost_l'] * len(y)
        assert price <= x['budget']
        assert f == {op[i][0] for i in y} and all((set(op[i][1]) & a and set(op[i][2]) & a for i in y))
        assert all((any((s in op[i][1] + op[i][2] for i in y)) for s in a))
        v = dict(z['flow'])
        assert len(v) == len(z['flow']) and all((type(i) == int and 0 <= i < len(w) and (type(amount) == int) and (amount > 0) for i, amount in v.items()))
        U = collections.Counter()
        L = collections.Counter()
        S = collections.Counter()
        for j, (k, l, s, t) in enumerate(w):
            assert s != t and s in op[l][1] and (t in op[l][2])
            qty = v.get(j, 0)
            U[k] += qty
            L[l] += qty
            S[t] += qty
            S[s] += qty
        assert all((U[k] <= q[k][2] for k in range(len(q))))
        assert all((L[i] <= x['capacity_l'] * (i in y) for i in range(len(op))))
        assert all((S[i] <= x['capacity_s'] * (i in a) for i in range(n)))
        assert sum(v.values()) == z['objective']
    return locals()

def grade279(x, d):
    z = {k: [integ(t) for t in d[k]] for k in ('stations', 'lines', 'fleets')}
    z['flow'] = [[integ(i), integ(v)] for i, v in d['flow'] if num(v)]
    z['objective'] = sum((v for _, v in z['flow']))
    _replay_math1()['native'](x, z)
    return z['objective']
