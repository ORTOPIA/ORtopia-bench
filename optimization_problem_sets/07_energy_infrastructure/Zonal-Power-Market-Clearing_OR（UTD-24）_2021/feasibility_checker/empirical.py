"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0209-REAL45-R3') != 'P0209-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0209(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import defaultdict
from fractions import Fraction

def ck(v):
    assert math.isfinite(v) and v <= 2e-06, 'constraint violation'

def integer(v, b=None):
    box(v, 0, b)
    eq(v, round(v))

def f(z):
    return float(Fraction(z))

def eq(a, b):
    ck(abs(a - b))

def dot(a, b):
    assert len(a) == len(b)
    return sum((i * j for i, j in zip(a, b)))

def box(v, a=0, b=None):
    ck(a - v)
    if b != None:
        ck(v - b)

def P0209(x, z):
    a = z['native']
    Z = x['zones']
    rho = a['rho']
    pi = a['pi']
    cost = 0.0
    rhs = 0.0
    p = defaultdict(float)
    res = defaultdict(float)
    for k, g in x['g'].items():
        h = g['z']
        L = f(g['L'])
        K = f(g['K'])
        U = f(g['U'])
        R = f(g['R'])
        E = a['offer'][k]
        slow = L > 0
        y = a['u'][k] if slow else 1
        integer(y, 1)
        w = E['w']
        box(w, 0, y)
        res[h] += R * w
        cost += K * y
        v = L * y
        nu = E['nu']
        tau = E['tau']
        sigma = E['sigma']
        box(nu)
        box(tau, max(0, R * (pi[h] - nu)))
        box(sigma)
        for i, (n, c) in enumerate(g['bids']):
            q = E['v'][i]
            box(q, 0, y)
            n = f(n)
            c = f(c)
            v += n * q
            cost += n * q * c
            box(E['varsigma'][i], max(0, n * (rho[h] - nu - c)))
        box(v + R * w, 0, U)
        p[h] += v
        if slow:
            box(sigma, L * (rho[h] - nu) + sum(E['varsigma']) + tau - K - f(g['M']) * (1 - y))
            rhs -= sigma
        else:
            rhs += sum(E['varsigma']) + tau
        rhs -= U * nu
    for k, (h, n, c) in x['D'].items():
        n = f(n)
        c = f(c)
        v = a['x'][k]
        box(v, 0, 1)
        cost += c * n * v
        p[h] -= n * (1 - v)
        box(a['sigma_c'][k], max(0, n * (rho[h] - c)))
        rhs += n * rho[h] - a['sigma_c'][k]
    eq(sum(a['p']), 0)
    for i, h in enumerate(Z):
        n, c = map(f, x['res'][h])
        v = a['y'][h]
        box(v, 0, 1)
        box(pi[h])
        cost += n * c * v
        box(res[h], n * (1 - v))
        eq(p[h], a['p'][i])
        box(a['sigma_r'][h], max(0, n * (pi[h] - c)))
        rhs += n * pi[h] - a['sigma_r'][h]
        eq(0, rho[h] + a['phi'] + dot(a['gamma'], [f(r['V'][i]) for r in x['facets']]))
    for k, t in enumerate(x['facets']):
        box(a['gamma'][k])
        box(f(t['W']), dot(a['p'], list(map(f, t['V']))))
        rhs -= a['gamma'][k] * f(t['W'])
    box(rhs, cost)
    return cost
