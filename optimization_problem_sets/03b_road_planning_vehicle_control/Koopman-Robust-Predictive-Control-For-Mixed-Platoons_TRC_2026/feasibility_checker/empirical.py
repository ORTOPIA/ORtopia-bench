"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0480-Tucson-C-Mixed-Platoon-Hybrid') != 'P0480-Tucson-C-Mixed-Platoon-Hybrid':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0480(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
import itertools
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

def arr(a):
    v = np.asarray(a, dtype=float)
    req(bool(np.all(np.isfinite(v))), 'nonfinite decision')
    return v

def c0480(x, d):
    k, b = vec(x['encoder'])

    def phi(a):
        return [*a, 1, max(0, a[3] - k * a[2] - b)]
    Y = [vec(r) for r in x['offline']]
    A = arr([phi(y[:4]) + y[4:] for y in Y])
    P = np.linalg.pinv(A[:-1]).T
    K = A[1:, :6].T @ P
    sig = arr(vec(x['sigma']))
    z = arr(phi(vec(x['X0'])))
    e = n(x['epsilon'])
    r0 = arr(vec(x['target']))
    B = x['limits']
    W = x['weights']
    E, T, M = vec([B['head'], B['actuation'], B['control']])
    R = n(W['control'])
    bound = arr(vec([B['space'], B['velocity']]) * 2)
    q = vec([W['gap'], W['speed']])
    q += [v * n(W['decay']) for v in q]
    U = vec(d['u'])
    X = arr([vec(z0) for z0 in d['x']])
    req(len(U) == x['N'] and X.shape == (x['N'], 4) and (max(map(abs, U)) <= M + EPS) and (abs(e) <= E), 'horizon or control range')

    def l1(a):
        return sum(abs(P @ a))
    C = z
    G = np.empty((0, 6))
    for u in U:
        dirs = np.pad(G, ((0, 0), (0, 3)))
        rad = 1 + max((l1(np.r_[C, u, e + h, f]) for h, f in itertools.product([-E, E], [-T, T]))) + np.abs(P @ dirs.T).sum()
        C = K @ np.r_[C, u, e, 0]
        G = np.vstack((np.vstack((dirs, np.eye(9)[7] * E, np.eye(9)[8] * T)) @ K.T, np.diag(sig)[[3, 5]] * rad))
        need(np.min(bound - abs(C[:4] - r0) - np.sum(abs(G[:, :4]), axis=0)) >= -EPS, 'outer containment insufficient')
    paths = []
    for h, f, i, j in itertools.product([E, -E], [T, -T], [-1, 1], [-1, 1]):
        C = z
        seq = []
        for u in U:
            v = np.r_[C, u, e + h, f]
            g = 1 + l1(v)
            C = K @ v
            C[3] += i * sig[3] * g
            C[5] += j * sig[5] * g
            seq.append(C[:4])
        paths.append(seq)
    req(np.all(np.min(paths, axis=0)[0] <= X[0] + EPS) and np.all(np.max(paths, axis=0)[0] >= X[0] - EPS), 'first-step reachable interval violated')
    need(np.all(np.min(paths, axis=0) <= X + EPS) and np.all(np.max(paths, axis=0) >= X - EPS), 'actual reachability brackets insufficient')
    return np.sum(q * (X - r0) ** 2) + R * np.sum(arr(U) ** 2)
