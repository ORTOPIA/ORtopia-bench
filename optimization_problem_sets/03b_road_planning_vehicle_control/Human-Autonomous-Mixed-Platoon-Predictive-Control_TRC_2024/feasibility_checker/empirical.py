"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0479-Vicolungo-Full-GP') != 'P0479-Vicolungo-Full-GP':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0479(model, decisions)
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

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def vec(a):
    return [n(k) for k in a]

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

def equal(a, b, why, tol=EPS):
    aa, bb = (arr(a), arr(b))
    req(aa.shape == bb.shape and np.allclose(aa, bb, atol=tol, rtol=1e-10), why)

def arr(a):
    v = np.asarray(a, dtype=float)
    req(bool(np.all(np.isfinite(v))), 'nonfinite decision')
    return v

def c0479(x, d):
    from statistics import NormalDist
    u = arr(d['u'])
    N = x['N']
    na = x['na']
    dt = n(x['T'])
    lo, hi = vec(x['acceleration'])
    req(u.shape == (N, na) and np.min(u) >= lo - EPS and (np.max(u) <= hi + EPS), 'acceleration range')
    v = np.vstack([np.zeros(na), np.cumsum(u, axis=0)]) * dt + arr(x['speed_mm'][:na]) / 1000
    p = np.vstack([np.zeros(na), np.cumsum(v[:-1], axis=0)]) * dt + arr(x['start_mm'][:na]) / 1000
    equal(d['v'], v, 'speed dynamics')
    equal(d['p'], p, 'position dynamics')
    speed_lo,speed_hi = vec(x['velocity'])
    req(0 <= speed_lo < speed_hi, 'ordered finite nonnegative speed bounds')
    req(np.min(v) >= speed_lo-EPS and np.max(v) <= speed_hi+EPS and (np.min(-np.diff(p, axis=1)) >= x['delta'] - EPS), 'speed or AV spacing')
    h = arr(x['lag_mm']) / 1000
    hist = h.tolist()
    K = n(x['K'])
    a = x['A']
    b = x['B']
    for speed in v[:-1, -1]:
        hv = sum((K * b[j] * hist[-1 - j][1] - a[j + 1] * hist[-1 - j][0] for j in range(4))) / a[0]
        hist.append([hv, speed])
    data = arr([vec(row) for row in x['train']])
    D = data[:, :2] / 1000
    amp = n(x['amplitude_squared'])
    scale = arr(x['lengths'])

    def kernel(A):
        return amp * np.exp(-0.5 * np.sum(((A[:, None, :] - D[None, :, :]) / scale) ** 2, axis=-1))
    C = kernel(D) + n(x['noise_squared']) * np.eye(len(D))
    B = kernel(arr(hist[3:-1]))
    T = np.linalg.solve(C, B.T).T
    mu = T @ data[:, 2]
    var = amp - np.sum(T * B, axis=1)
    need(min(var) > 0, 'invalid GP variance')
    mean = x['start_mm'][3] / 1000 + dt * np.cumsum(arr(hist[4:])[:, 0] + mu)
    risk = NormalDist().inv_cdf(n(x['p_def'])) * dt * np.sqrt(np.cumsum(var))
    req(min(p[1:, -1] - mean - risk) >= x['delta'] - EPS, 'risk adjusted human spacing')
    return x['Q1'] * np.sum((v[1:, 0] - arr(x['preview_mm']) / 1000) ** 2) + x['Q2'] * np.sum(np.diff(v[1:], axis=1) ** 2) + x['R'] * np.sum(u * u)
