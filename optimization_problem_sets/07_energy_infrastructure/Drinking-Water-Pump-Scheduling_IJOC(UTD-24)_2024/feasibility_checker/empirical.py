"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0208-Fazarga-Two-Pump-Station') != 'P0208-Fazarga-Two-Pump-Station':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0208(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools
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

def g0208(x, d):
    K = x['hours']
    nodes = x['nodes']
    A = num(x['tank']['area'])
    depth = list(map(num, d['tank_depth']))
    ck(len(depth) == K + 1 and depth[-1] >= 2 - 1e-06, 'terminal reserve')
    eq(depth[0], 2, 'initial depth')
    for h in depth:
        between(h, 0.3, 2.3, 'depth')
    P, R = [[[num(u) for u in row] for row in v['knots']] for v in [x['pump'], x['pipe']]]

    def curve(grid, q, u, is_pump):
        between(q, grid[0][0], grid[-1][0], 'grid')
        a, b = next(((a, b) for a, b in itertools.pairwise(grid) if a[0] - 1e-07 <= q <= b[0] + 1e-07))
        chord = a[1] + (q - a[0]) * (b[1] - a[1]) / (b[0] - a[0])
        tangents = [y + g * (q - z) for z, y, g in grid]
        lo, hi = (chord, min(tangents)) if is_pump else (max(tangents), chord)
        between(u, lo, hi, 'pump/pipe envelope')

    def get(a, t, key, k):
        if isinstance(a, list) and isinstance(a[t], list):
            return num(a[t][k])
        options = [key, key.replace('->', '-'), str(k) + ':' + key]
        return num(pick(a, *options)[t] if isinstance(a, dict) else pick(a[t], *options))
    if 'periods' in d:
        heads = [u['heads'] for u in d['periods']]
        flows = [u['link_flows'] for u in d['periods']]
        valves = [u['valve_open'] for u in d['periods']]
    else:
        heads = pick(d, 'node_heads_m', 'node_head_m', 'head')
        flows = pick(d, 'link_flows_lps', 'link_flow_lps', 'link_flow')
        valves = d.get('valve_open')
    C, B = map(num, x['pump']['power'])
    bill = 0
    starts = [0, 0]
    old = [0, 0]
    pumps = ['S->A', 'S->B']
    for t in range(K):
        on = [integer(get(pick(d, 'pump_status', 'pump_on'), t, k, j)) for j, k in enumerate(pumps)]
        ck(set(on) <= {0, 1}, 'pump activation')
        f = [get(pick(d, 'pump_flow_lps', 'pump_flow'), t, k, j) for j, k in enumerate(pumps)]
        Q = sum(f)
        H = {u: get(heads, t, u, k) for k, u in enumerate(nodes)}
        eq(H['R'], x['supply'], 'source head')
        eq(H['T'], 405 + depth[t], 'tank head')
        for k, (lo, hi) in zip(nodes, x['head_ranges']):
            between(H[k], lo, hi, 'head bound')
        D = num(x['demand'][t])
        eq((depth[t + 1] - depth[t]) * A, 3.6 * (Q - D), 'tank conservation')
        between(D - Q, -80, 25, 'net tank injection')
        for e, ((i, j, kind, m), q) in enumerate(zip(x['links'], [Q, *f, *f, Q, Q, D])):
            key = i + '->' + j
            delta = H[i] - H[j]
            eq(get(flows, t, key, e), q, 'link flow')
            between(q, 0, m)
            if kind == 'pump':
                k = e - 1
                a = on[k]
                between(q, 24 * a, m * a, 'pump active flow')
                if t:
                    starts[k] += int(a > old[k])
                if a:
                    curve(P, q, -delta, True)
                if 'periods' in d:
                    eq(d['periods'][t]['pumps']['S-' + j]['head_gain'], -delta * a, 'pump head')
                for v in ['pump_gain_m', 'pump_head_gain_m', 'pump_gain']:
                    if v in d:
                        eq(get(d[v], t, key, k), -delta * a, 'pump head')
            elif kind == 'valve':
                a = integer(get(valves, t, key, e)) if valves is not None else int(q > 1e-06)
                ck(a in (0, 1) and q <= m * a + 1e-06, 'closed valve')
                if a:
                    eq(delta, 0, 'valve head')
            elif q > 1e-06:
                curve(R, q, delta, False)
            else:
                eq(delta, 0, 'pipe head')
        old = on
        bill += num(x['eur_per_kWh'][t]) * (sum(on) * C + Q * B)
    ck(max(starts) <= 3, 'pump starts')
    return bill
