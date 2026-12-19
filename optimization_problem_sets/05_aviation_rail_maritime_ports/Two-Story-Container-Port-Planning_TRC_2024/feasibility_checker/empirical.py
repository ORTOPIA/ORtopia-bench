"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0202-REAL45-R3') != 'P0202-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0202(model, decisions)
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

def box(v, a=0, b=None):
    ck(a - v)
    if b != None:
        ck(v - b)

def P0202(x, z):
    W = x['scenarios']
    M = x['M']
    Z = x['z']
    S = x['yard_blocks']
    cost = 0.0
    occ = defaultdict(int)
    Q = defaultdict(lambda: [0, 0])
    yard = defaultdict(float)
    for s in x['ships']:
        a = z['ships'][s['id']]
        berth = a['berth']
        assert berth in x['berths']
        d = a['dedicated']
        integer(d)
        box(d, s['min_yard'])
        S -= d
        b = a['base']
        box(b['psi'], max(0, s['ae'] - b['start']))
        box(b['chi'], max(0, b['finish'] - s['be']))
        cost += s['penalty'] * (b['psi'] + b['chi']) + d * f(x['dedicated_cost'])
        for w in range(-1, len(W)):
            r = b if w < 0 else a['scenarios'][W[w]]
            p = s['profiles'][r['profile_index']]
            t = r['start']
            integer(t)
            box(t, s['af'] if w < 0 else max(s['af'], s['recovery'][w]))
            box(t + len(p) - 1, 0, s['bf'] if w < 0 else x['H'])
            eq(r['finish'], t + len(p) - 1)
            for j, (u, v) in enumerate(p):
                occ[berth, w, t + j] += 1
                Q[w, t + j][0] += u
                Q[w, t + j][1] += v
            if w < 0:
                continue
            l = s['L'][w]
            pi = r['pi']
            integer(pi, 1)
            t0 = r['tau']
            a0 = f(r['shared'])
            box(a0)
            box(l - d * Z, M * (pi - 1), M * pi)
            box(t0, max(0, d + M * (pi - 1)), min(d, M * pi))
            box(l / Z - d, a0 - 1, a0)
            yard[w] += a0
            box(r['rho'], max(0, r['finish'] - b['finish']))
            cost += f(x['probability'][w]) * (s['penalty'] * r['rho'] + (f(x['dLE']) - f(x['dLS'])) * (Z * t0 - l * pi) + f(x['dLE']) * l + f(x['dU']) * s['U'][w] + f(x['shared_cost']) * a0)
    box(S)
    for v in yard.values():
        box(v, 0, S)
    for (w, t), (a, b) in Q.items():
        box(a + b, 0, min(x['max_total_cranes'], x['power_crane_cap']))
        box(abs(a - b), 0, x['max_floor_difference'])
    for v in occ.values():
        box(v, 0, 1)
    return cost
