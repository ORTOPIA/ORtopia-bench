"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0167-REAL45-R3') != 'P0167-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0167(model, decisions)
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

def P0167(x, z):
    assert x['history'] == 'no start or stop in lookback'
    j0 = x['battery']
    lo, E, hi = j0['energy_kWh']
    dt = f(x['delta_hour'])
    eta = f(j0['eta'])
    o = 0.0
    for t in range(x['H']):
        power = defaultdict(float)
        for i, g in enumerate(x['units']):
            a = z['units'][t][i]
            b, p, u, v = (a['x'], a['p'], a['u'], a['v'])
            integer(b, 1)
            box(u)
            box(v)
            a0 = z['units'][t - 1][i] if t else {'p': g['p0'], 'x': g['init']}
            eq(b - a0['x'], u - v)
            box(sum((h[i]['u'] for h in z['units'][max(0, t - g['ut'] + 1):t + 1])), 0, b)
            box(sum((h[i]['v'] for h in z['units'][max(0, t - g['dt'] + 1):t + 1])), 0, 1 - b)
            box(p, g['minimum'] * b, g['rating'] * b)
            box(p - a0['p'], -(g['ramp'] if b else g['stop']), g['ramp'] if a0['x'] else g['start'])
            eq(sum(a['w']), b)
            eq(p, dot(a['w'], [h[0] for h in g['vertices']]))
            for w in a['w']:
                box(w)
            power[g['bus']] += p
            o += dot(a['w'], [h[1] for h in g['vertices']])
        c = z['charge'][t]
        d = z['discharge'][t]
        box(c, 0, j0['kW'])
        box(d, 0, j0['kW'])
        E += dt * (c * eta - d / eta)
        eq(E, z['storage'][t])
        box(E, lo, hi)
        w = z['wind_used'][t]
        box(w, 0, x['available_wind_kW'][t])
        eq(w + z['wind_spilled'][t], x['available_wind_kW'][t])
        flow = defaultdict(float)
        V = z['angles'][t]
        eq(V[x['angle_reference']], 0)
        for i, a in enumerate(x['lines']):
            q = z['flows'][t][i]
            s = a['start']
            r = a['end']
            box(q, -a['cap'], a['cap'])
            eq(q, a['B'] * (V[r] - V[s]))
            flow[r] += q
            flow[s] -= q
        flow[x['wind_bus']] += w
        flow[j0['bus']] += d - c
        for b in x['buses']:
            h = z['load_shed'][t][b]
            g = z['generation_spilled'][t][b]
            dem = x['demand_by_bus_kW'][t][b]
            box(g, 0, power[b])
            box(h, 0, dem)
            eq(power[b] + flow[b] + h, dem + g)
            o += dot([h, g], x['penalties'])
    return o * dt
