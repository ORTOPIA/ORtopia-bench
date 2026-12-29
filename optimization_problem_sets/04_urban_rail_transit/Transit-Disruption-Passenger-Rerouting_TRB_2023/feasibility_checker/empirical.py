"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0077-REAL45-R3') != 'P0077-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check0077(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import numpy as np
from fractions import Fraction as Q

def close(a, b, tol=1e-07):
    a = float(a)
    b = float(b)
    assert math.isfinite(a) and math.isfinite(b) and (abs(a - b) <= tol), (a, b, tol)

def check0077(x, dec):
    c = x['cells']
    n = len(c)
    h = np.array([z[0] for z in c])
    dest = np.array([z[2] for z in c])
    obs = np.array([[float(Q(v)) for v in z[-1]] for z in c])
    mu = np.mean(obs, axis=1)
    mix=Q(x.get('sample_covariance_weight','1/2'))
    assert 0<mix<1
    Sigma=float(mix)*np.cov(obs)+float(1-mix)*np.diag(mu)
    D = np.linalg.cholesky(Sigma)
    S = np.eye(64)[h].T
    total = S @ obs
    beta = np.array(x['beta'])
    stress = np.array(x['stress'])
    p, u, l, v, w, y = [np.array(dec[k]) for k in ('p', 'u1', 'u2', 'v1', 'v2', 'y')]
    assert [z.shape for z in [p, u, l, v, w, y]] == [(n, 2), (n,), (n,), (64,), (64,), (6, n)]
    a = dec['u3']
    assert a >= 0 and min((q.min() for q in (p, u, l, v, w))) >= 0 and (p.max() <= 1)
    close(np.max(abs(p.sum(axis=1) - 1)), 0, 1e-13)
    E = (stress[4] + stress[dest]) / 2
    base = (p * beta).sum(axis=1)
    weighted = base + E.T @ (np.array(x['eta']) * mu * (p[:, 0] - p[:, 1]))
    YY = np.vstack((weighted, u, -l, S.T @ v, -S.T @ w, np.full(n, a))) @ D
    YY[0] -= YY[1:].sum(axis=0)
    close(np.max(abs(y - YY)), 0, 1e-07)
    rho = float(Q(x['rho']))
    gamma=Q(x['gamma'])
    assert gamma >= 1 and math.isfinite(float(gamma))
    return float(gamma-1) * mu.sum() * a + base @ mu + rho * np.linalg.norm(y[0]) + u @ (obs.max(axis=1) - mu) + l @ (mu - obs.min(axis=1)) + v @ (total.max(axis=1) - S @ mu) + w @ (S @ mu - total.min(axis=1))
