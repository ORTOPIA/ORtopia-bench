"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0215-REAL45-R3') != 'P0215-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0215(model, decisions)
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

def f(z):
    return float(Fraction(z))

def eq(a, b):
    ck(abs(a - b))

def box(v, a=0, b=None):
    ck(a - v)
    if b != None:
        ck(v - b)

def P0215(x, z):
    indices = z['plan_indices']
    assert isinstance(indices, list) and len(indices) == len(x['programs'])
    assert all(type(a) is int and 0 <= a < len(options)
               for a, options in zip(indices, x['programs']))
    plans = [x['programs'][m][k] for m, k in enumerate(indices)]
    assert len(plans) == len(x['programs'])
    o = -sum((p['value_cents'] for p in plans)) * x['T'] * f(x['beta2'])
    production = defaultdict(float)
    capacity = defaultdict(float)
    quality = defaultdict(float)
    for i, j, p, r, t, qty in z['flows']:
        assert all(type(a) is int and a >= 0 for a in (i, j, p, r, t))
        assert type(qty) in (int, float) and math.isfinite(qty)
        box(qty)
        s, g, d, *attrs = plans[i]['lots'][j]
        box(t, s, x['last_delivery'][s])
        box(s, x['first_production'][t])
        production[i, j] += qty * x['TR']
        capacity[p, t] += qty * x['TR']
        for k, (lo, hi) in enumerate(x['ports'][p]['products'][g][r]):
            quality[p, t, g, r, k, 0] += qty * (lo - attrs[k])
            quality[p, t, g, r, k, 1] += qty * (attrs[k] - hi)
    for i, p in enumerate(plans):
        for j, l in enumerate(p['lots']):
            eq(production[i, j], l[2])
    for (p, t), v in capacity.items():
        box(v, 0, x['ports'][p]['capacity'])
    for (_, _, _, _, k, _), e in quality.items():
        o += max(0, e) * x['lambda_cents'][k] * x['TR'] * f(x['beta1'])
    return o * 0.01
