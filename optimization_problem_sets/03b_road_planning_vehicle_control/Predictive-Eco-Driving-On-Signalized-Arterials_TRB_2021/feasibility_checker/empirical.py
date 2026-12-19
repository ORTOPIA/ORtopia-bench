"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0477-Tianjin-Signal-Exact-SDP') != 'P0477-Tianjin-Signal-Exact-SDP':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0477(model, decisions)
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

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise Unknown('missing ' + str(keys[0]))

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

def c0477(x, d):
    N = x['n']
    dt = n(x['dt'])
    tau = n(x['tau_min'])
    C = np.array([[1, tau], [0, 1], [1, 0], [0, 1]])
    L = C.T @ C
    tr = d.get('trajectory', d)
    u = arr(tr['u']).reshape(N)
    states = arr(tr['x']).reshape(N + 1, 2)
    equal(states[0], arr(x['x_obs_mm']) / 1000, 'initial state')
    req(np.min(u) >= n(x['u_min']) - EPS and np.max(u) <= n(x['u_max']) + EPS and (np.max(states[:-1, 1]) <= n(x['v_limit']) + EPS), 'physical limits')
    equal(states[1:], states[:-1] @ arr([[1, 0], [dt, 1]]) + u[:, None] * arr([dt * dt / 2, dt]), 'trajectory dynamics')

    def vals(k):
        return arr(d[k] if k in d else [z[k] for z in pick(d, 'stages', 'stage_lifts')])

    def mom(z):
        mu = arr(z['sum']) / (z['n'] * 1000)
        return (mu, arr(z['cross']) / (z['n'] * 1000000.0) - np.outer(mu, mu))
    mu, S = mom(x['static_joint'])
    g1, g2, g3, g4 = vec([x['gamma' + str(i)] for i in range(1, 5)])
    X, U, Q, P, p, q, r, s = [vals(k).reshape(sh) for k, sh in zip(('X', 'U', 'Q_d', 'P_d', 'p_d', 'q_d', 'r_d', 's_d'), ((N, 2, 2), N, (N, 4, 4), (N, 4, 4), (N, 4), (N, 4), N, N))]
    equal(q, -p - Q @ mu, 'moment equality')
    req(np.min(U) >= -EPS and np.min(r) >= -EPS, 'negative acceleration lift or epigraph')

    def psd(A, label):
        equal(A, A.T, label + ' symmetry')
        req(np.min(np.linalg.eigvalsh(A)) >= -EPS, label + ' PSD')
    obj = 0
    for j, st in enumerate(x['stages']):
        ml, V = mom(st['ipv'])
        l, v = states[j]
        for g, a in [(g2, l + tau * v)] + ([(g1, l)] if not st['signal'] else []):
            req(a + math.sqrt(g * V[0, 0] / (1 - g)) <= ml[0] - n(x['s_jam']) + EPS, 'traffic safety stage ' + str(j))
        b = q[j] / 2 + C @ states[j]
        psd(Q[j], 'Q')
        psd(X[j], 'X')
        for A, t, w in ((Q[j] - np.eye(4), b, r[j] - (L * X[j]).sum() - U[j]), (P[j], p[j], s[j])):
            psd(np.block([[A, t[:, None]], [t[None, :], np.array([[w]])]]), 'stage ' + str(j))
        obj += np.sum((g4 * S - np.outer(mu, mu)) * Q[j]) + r[j] + np.sum(S * P[j]) - 2 * mu @ p[j] + g3 * s[j]
    return obj
