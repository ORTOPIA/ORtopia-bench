"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0201-Southern-Chile-Switching') != 'P0201-Southern-Chile-Switching':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0201(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

class Invalid(Exception):
    pass

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

def integer(v):
    t = num(v)
    ck(abs(round(t) - t) < 1e-06, 'nonintegral control')
    return round(t)

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

def between(v, l, h, msg='range', eps=1e-06):
    ck(num(l) - eps <= num(v) <= num(h) + eps, msg)

def g0201(x, d):
    raw = d

    def flagged(z):
        if isinstance(z, list):
            return set(z)
        assert set(z) == set(x['lines'])
        ck(all((integer(v) in (0, 1) for v in z.values())), 'binary flag')
        return {k for k, v in z.items() if integer(v)}
    P, ls, t, f = ({k: num(z) for k, z in d[q].items()} for q in ('p', 'delta', 'theta', 'f'))
    L = x['lines']
    G = x['generators']
    N = x['demand']
    A = num(x['angle_abs'])
    off = flagged(d['open'])
    over = flagged(d['overload'])
    ck(set(P) == set(G) and set(ls) == set(t) == set(N) and (set(f) == set(L)) and (off | over <= set(L)), 'index coverage')
    bal = {k: ls[k] - num(v) for k, v in N.items()}
    ck(min(ls.values()) >= -1e-06 and max(map(abs, t.values())) <= A + 1e-06, 'load or angle')
    for k, u in P.items():
        g = G[k]
        bal[g['bus']] += u
        between(u, max(0, num(g['lo'])), g['hi'], 'output')
        between(abs(u - num(g['prev'])), 0, g['ramp'], 'ramp')
    for k, l in L.items():
        w = int(k not in off)
        b = num(l['B'])
        a, c = (l['a'], l['b'])
        ck(w <= l['availability'] == 1, 'availability')
        between(f[k], num(l['lo']) * w, num(l['hi']) * w, 'line capacity')
        between(abs(b * (t[a] - t[c]) - f[k]), 0, (1 - w) * abs(b) * 2 * A, 'flow-angle')
        between(abs(f[k]), 0, l['peak'] if k in over else l['nom'], 'thermal limit')
        bal[a] += f[k]
        bal[c] -= f[k]
    ck(max(map(abs, bal.values())) <= 1e-06, 'nodal balance')
    return sum((num(G[k]['cost']) * v for k, v in P.items())) + num(x['shed_cost']) * sum(ls.values())
