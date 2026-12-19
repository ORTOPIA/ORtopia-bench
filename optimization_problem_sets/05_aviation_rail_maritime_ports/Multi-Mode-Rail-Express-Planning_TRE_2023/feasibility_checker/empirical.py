"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0353-Hankou-BeijingWest') != 'P0353-Hankou-BeijingWest':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0353(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
import numpy as np
EPS = 1e-07

def vec(a):
    return [n(k) for k in a]

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def need(test, why):
    if not test:
        raise Unknown(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def arr(a):
    v = np.asarray(a, dtype=float)
    req(bool(np.all(np.isfinite(v))), 'nonfinite decision')
    return v

def c0353(x, d):
    t = n(d['theta'][0] if isinstance(d['theta'], list) and len(d['theta']) == 1 else d['theta'])
    a = arr(d['alpha36'])
    g = arr(d['delta'])
    Z = arr(d['zeta'])
    L = arr(d['iota'])
    b = ints(d['beta'][:2])
    gam = arr(d['gamma']).item()
    e = d['eta']
    if isinstance(e, dict):
        E = arr(e['intermediate_to_intermediate'])
        E[:, 0, :] = arr(e['origin_to_intermediate'])
        E[:, :, 14] = arr(e['intermediate_to_destination'])
    else:
        E = arr(e)
    need(a.shape == g.shape == (9, 4) and E.shape == (4, 15, 15) and (Z.shape == L.shape == (4, 15)), 'matrix dimensions')
    req(t >= 0 and t.is_integer() and all((1 <= v <= 3 for v in b)) and (gam in (0, 1)), 'departure time or coach count')
    req(np.all(L >= 1) and np.all(np.floor(L) == L) and all((np.all((v == 0) | (v == 1)) for v in (E, Z, g))), 'position or binary domain')
    Q = arr(x['q']) * 36
    y = a.sum(axis=0)
    A = arr(x['t1'])
    B = arr(x['t7'])
    T = arr(x['t6'])
    D = arr(x['d2'])
    req(np.all(y <= Q + EPS) and y.sum() <= 36 * min(x['u1']) + EPS and (np.min(a) >= 0) and np.all(a <= 36 * x['M'] * g + EPS), 'quantity')
    cost = 36 * (x['c3'] * sum(b) + x['c4'] * gam)
    for k, r in enumerate(x['K']):
        dep = r['t2']
        cap = 72 * b[k] if k < 2 else r['u2_36']
        req(sum(a[k]) <= min(cap, *[l * w for l, w in zip(r['t3'], x['w_36'])]) + EPS, 'train capacity')
        for i, v in enumerate(r['l']):
            req(g[k, i] * (A[i] - dep) <= 0 and (dep + r['t4'] + a[k, i]) * v <= B[i] + EPS and (v or not g[k, i]), 'train availability')
            cost += 36 * x['c6'] * g[k, i] * (dep - A[i]) + a[k, i] * r['c2'] * r['d1']
    req(sum(a[8]) <= 36 * x['u2ded'] + EPS, 'dedicated capacity')
    for i, p in enumerate(E):
        req(g[8, i] <= gam and g[8, i] * (A[i] - t) <= 0, 'chartered departure')
        req(sum(p[0, 1:14]) == sum(p[1:14, 14]) == 1 and (not p[0, 14]), 'chartered terminals')
        for j in range(1, 14):
            req(sum(p[:14, j]) == Z[i, j] == sum(p[j, 1:]), 'station flow')
            req(all((L[i, j] + 1 - x['M'] * (1 - p[j, k]) <= L[i, k] for k in range(1, 14))), 'subtour')
        req(t + np.sum(T * p) + a[8, i] <= B[i] + EPS, 'delivery deadline')
        cost += x['c2ded'] * np.sum(D * p) * a[8, i] + 36 * x['c6'] * g[8, i] * (t - A[i])
    req(np.all(np.sum(E * a[8, :, None, None], axis=0) <= arr(x['u4_36']) + EPS), 'arc capacity')
    return (sum(y * (arr(x['p']) - 2 * x['c1']) - arr(x['c5']) * (Q - y)) - cost) / 3600
