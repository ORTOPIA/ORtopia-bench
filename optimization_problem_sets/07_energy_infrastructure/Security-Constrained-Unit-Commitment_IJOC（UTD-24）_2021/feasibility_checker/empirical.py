"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0078-PL-20190513-16PROV-24H') != 'P0078-PL-20190513-16PROV-24H':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check_P0078(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Full-day unit commitment, ramp limits, reserve, and base and N-1 transmission', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

class Unknown(Exception):
    pass

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def number(x):
    if type(x) not in (int, float, str) or len(str(x)) > 100:
        raise Unknown('non-scalar')
    n = float(F(str(x)))
    known(math.isfinite(n), 'non-finite')
    return n

def near(x, y, eps=1e-06):
    return abs(x - y) <= eps

def known(c, label):
    if not c:
        raise Unknown(label)

def check_P0078(x, d):
    import numpy as np
    n = len(x['units'])
    h = x['T']
    z = len(x['zones'])
    L = x['lines']
    inj = -np.asarray(x['net_MW'], float)
    res = -np.asarray(x['upward_reserve_MW'], float)
    obj = 0.0
    tol = 1e-05
    if 'cases' in d:
        require(len(d['cases']) == 1, 'one system day')
    case = d['cases'][0] if 'cases' in d else None
    for i, g in enumerate(x['units']):

        def seq(k):
            return [number(v) for v in case[k][i]] if case else [number(d[f'{k}_g{i}_t{j}']) for j in range(h)]
        on, start, end, y, r = map(seq, ['x', 'z', 'w', 'y', 'r'])
        if case:
            segments = case['y_segments'][i]
            k = [number(v[0] if isinstance(v, list) else v) for v in segments]
        else:
            k = [number(d[f'y_g{i}_t{j}_k0']) for j in range(h)]
        known(all((len(v) == h for v in [on, start, end, y, r, k])), 'generator series')
        require(all((abs(a - round(a)) <= tol and round(a) in (0, 1) for a in on + start + end)), 'commitment domain')
        require(abs(start[0]) + abs(end[0]) <= tol, 'initial transitions')
        for t in range(h):
            b = g['width'] * on[t]
            a = g['pmax'] - g['ru']
            c = g['pmax'] - g['rd']
            require(min(y[t], r[t], k[t]) >= -tol and k[t] <= g['width'] + tol and (y[t] <= g['pmax'] + tol) and near(y[t], g['pmin'] * on[t] + k[t], tol), 'generation, segment or reserve bounds')
            if t == h - 1:
                ub = b - a * start[t]
            elif g['up'] > 1:
                ub = b - a * start[t] - c * end[t + 1]
            else:
                ub = min(b - a * start[t] - max(g['ru'] - g['rd'], 0) * end[t + 1], b - c * end[t + 1] - max(g['rd'] - g['ru'], 0) * start[t])
            require(k[t] + r[t] <= ub + tol, 'reserve or ramp headroom')
            require(sum(start[max(0, t - g['up'] + 1):t + 1]) <= on[t] + tol and sum(start[max(0, t - g['down'] + 1):t + 1]) <= 1 - on[max(0, t - g['down'])] + tol, 'minimum up/down time')
            if t:
                require(near(on[t] - on[t - 1], start[t] - end[t], tol) and -g['rd'] - tol <= y[t] - y[t - 1] <= g['ru'] + tol, 'transition or ramp')
            obj += g['c0'] * on[t] + k[t] * g['slope'] + g['start_cost'] * start[t]
        inj[g['region']] += y
        res += r
    require(np.min(res) >= -tol and np.max(abs(inj.sum(axis=0))) <= tol, 'system reserve or balance')
    for j in range(-1, len(L)):
        B = np.zeros((z, z))
        for k, e in enumerate(L):
            if k == j:
                continue
            u = e['s']
            v = e['t']
            w = e['susceptance']
            B[u, u] += w
            B[v, v] += w
            B[u, v] -= w
            B[v, u] -= w
        theta = np.vstack([np.zeros(h), np.linalg.solve(B[1:, 1:], inj[1:])])
        for k, e in enumerate(L):
            if k != j:
                f = (theta[e['s']] - theta[e['t']]) * e['susceptance']
                require(np.max(abs(f)) <= e['emergency' if j >= 0 else 'limit'] + tol, 'base or contingency transmission')
    return obj
