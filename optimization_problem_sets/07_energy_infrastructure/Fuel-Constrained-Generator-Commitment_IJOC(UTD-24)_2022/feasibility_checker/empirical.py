"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0057-REAL45-R3') != 'P0057-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0057(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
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

def P0057(x, z):
    p = z['generation_MW']
    y = z['y']
    u = z['u']
    o = 0.0
    T = x['T']
    assert len(p) == len(y) == len(u) == T
    box(sum(p), 0, f(x['Q_MWh']))
    for i, t in enumerate(p):
        b = y[i]
        a = y[i - 1] if i else x['y0']
        s = p[i - 1] if i else f(x['x0'])
        integer(b, 1)
        integer(u[i], 1)
        box(u[i], b - a)
        box(sum(u[max(0, i - x['L'] + 1):i + 1]), 0, b)
        box(sum(u[max(0, i - x['ell'] + 1):i + 1]), 0, 1 - (y[i - x['ell']] if i >= x['ell'] else x['y0']))
        box(t, b * f(x['minimum_MW']), b * f(x['maximum_MW']))
        box(t - s, -f(x['V_MW'] if b else x['Vbar_MW']), f(x['V_MW'] if a else x['Vbar_MW']))
        k = x['f_t'][i]
        r = list(map(f, k['breakpoints_MW']))
        v = list(map(f, k['values']))
        m = next((j for j in range(1, len(r)) if t <= r[j] + 1e-08))
        c = v[m - 1] + (v[m] - v[m - 1]) * (t - r[m - 1]) / (r[m] - r[m - 1])
        box(c)
        eq(z['shutdown'][i], a - b + u[i])
        o += c * f(x['period_length']) + b * f(x['c_running_USD'][i]) + u[i] * f(x['startup_USD']) + (a - b + u[i]) * f(x['shutdown_USD']) - t * f(x['xi_USD_per_MWh'][i])
    return o
