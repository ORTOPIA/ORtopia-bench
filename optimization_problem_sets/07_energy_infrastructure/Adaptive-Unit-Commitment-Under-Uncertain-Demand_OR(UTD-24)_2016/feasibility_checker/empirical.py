"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0168-October-Firm-Repower') != 'P0168-October-Firm-Repower':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0168(model, decisions)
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

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise KeyError(keys)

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

def eq(u, v, msg='balance', tol=1e-06):
    x, y = (num(u), num(v))
    ck(abs(x - y) <= tol + 1e-10 * abs(y), msg)

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

def between(v, l, h, msg='range', eps=1e-06):
    ck(num(l) - eps <= num(v) <= num(h) + eps, msg)

def g0168(x, d):
    T = x['T']
    params = x['generators']
    if 'generators' in d:
        X, U, V, W, Q = ([[*r[k]] for r in d['generators']] for k in ('x', 'u', 'v', 'intercept', 'coef'))
    else:
        X, U, V, W = ([pick(d, k, m)[g] for g in range(2)] for k, m in [('x', 'x_on'), ('u', 'u_startup'), ('v', 'v_shutdown'), ('w', 'p_base')])
        Q = [[a[0] for a in r] for r in d.get('response_coeffs', d)['W']]
    cost = 0
    policy = []
    for i, g in enumerate(params):
        x0 = 1
        coeff = []
        for a in [X, U, V, W, Q]:
            ck(len(a[i]) == T, 'periods')
        for t, raw in enumerate(X[i]):
            y = integer(raw)
            u = integer(U[i][t])
            v = integer(V[i][t])
            ck(y in (0, 1) and u == max(0, y - x0) and (v == max(0, x0 - y)), 'on/off transition')
            if u or v:
                ck(all((integer(k) == y for k in X[i][t:t + (6 if u else 2)])), 'min up/down')
            cost += g['G'] * y + g['S'] * u
            x0 = y
            w = list(map(num, Q[i][t]))
            ck(len(w) <= T and all((abs(k) < 1e-09 for k in w[t + 1:])), 'nonanticipativity')
            coeff.append((num(W[i][t]), w[:t + 1]))
        policy.append(coeff)
    worst = 0
    for D in x['vertices']:
        loads = [0] * T
        fuel = 0
        for i, g in enumerate(params):
            prev = g['p0']
            old = 1
            for t, (b, w) in enumerate(policy[i]):
                p = b + sum((a * k for a, k in zip(w, D)))
                y = integer(X[i][t])
                between(p, y * g['pmin'], y * g['pmax'], 'generation bounds')
                between(p - prev, -g['RD'] * y - g['SD'] * max(0, old - y), g['RU'] * old + g['SU'] * max(0, y - old), 'ramping')
                if i:
                    between(p, -300, 300, 'network limit')
                loads[t] += p
                fuel += p * g['C']
                prev = p
                old = y
        for u, v in zip(loads, D):
            eq(u, v, 'balance')
        worst = max(worst, fuel)
    return (cost + worst) * num(x['unit_L'])
