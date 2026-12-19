"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0213-REAL45-R3') != 'P0213-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0213(model, decisions)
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

def P0213(x, z):
    h = z['head2']
    flow = z['flow']
    pipe = z['pipes']
    balance = defaultdict(float)
    o = 0.0
    for a in x['pipes']:
        t = pipe[a['id']]
        u = a['u']
        v = a['v']
        box(t, f(a['lo']), f(a['hi']))
        balance[u] += t
        balance[v] -= t
        eq(h[u] - h[v], f(a['c']) * t * abs(t))
    for i, s in enumerate(sorted([k for k, v in x['nodes'].items() if v.get('role') == 'entry'], key=lambda k: int(k[5:]))):
        o += f(x['source_head_cost'][i]) * h[s]
    for k, v in x['nodes'].items():
        box(h[k], f(v['pmin']) ** 2, f(v['pmax']) ** 2)
        if 'role' in v:
            u = flow[k]
            eq(balance[k], u)
            box(u, f(v['lo']), f(v['hi']))
            c = f(x[('withdrawal' if v['role'] == 'local' else v['role']) + '_penalty'])
            o += c * (u - f(v['ref'])) ** 2
        else:
            eq(balance[k], 0)
    return o
