"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0019-REAL45-R3') != 'P0019-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check0019(model, decisions)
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

def check0019(x, dec):
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import expm_multiply
    shape = tuple((i + 1 for i in x['initial_idle_by_type']))
    states = list(np.ndindex(shape))
    N = len(states)
    ids = {q: n for n, q in enumerate(states)}
    pi = np.zeros((2, N, 3, 4))
    seen = set()
    for m, i, j, k, r, *p in dec['policy']:
        key = (m, ids[i, j, k], r - 1)
        assert key not in seen and m in (0, 1) and (i + j + k > 0) and (1 <= r <= 3)
        assert len(p) == 4 and min(p) >= 0
        for n, z in enumerate((i, j, k)):
            if z == 0:
                assert p[n + 1] == 0
        close(sum(p), 1, 2e-14)
        pi[key] = p
        seen.add(key)
    assert len(seen) == 2 * (N - 1) * 3
    mu = np.array([float(Q(z)) for z in x['exit_hazard_per_driver_hour']])
    eq = np.array(states) * mu
    diff = np.zeros((N, 3), int)
    for h, q in enumerate(states):
        for i in range(3):
            diff[h, i] = ids[tuple((t - int(g == i and t > 0) for g, t in enumerate(q)))]
    rr = np.array(x['match_reward'])
    value = np.r_[np.zeros(N), 1.0]
    for m in (1, 0):
        rate = np.array(x['rider_rate_per_hour'][m])
        duration = float(Q(x['period_hours'][m]))
        acc = np.empty((3, 3))
        for i, j in np.ndindex((3, 3)):
            acc[i, j] = float(1 - sum((Q(w) for w, t in zip(x['patience_probabilities'][m][j], x['patience_minutes']) if t < x['pickup_minutes'][i][j])))
        rs = acc * rate
        jump = eq + np.einsum('nji,ij->ni', pi[:, :, :, 1:][m], rs)
        gain = np.einsum('nji,ij->n', pi[m, :, :, 1:], rs * rr)
        rows = np.repeat(np.arange(N), 5)
        cols = np.c_[diff, np.arange(N), np.full(N, N)].ravel()
        vals = np.c_[jump, -jump.sum(axis=1), gain].ravel()
        G = coo_matrix((vals, (rows, cols)), shape=(N + 1, N + 1)).tocsr()
        value = expm_multiply(duration * G, value)
    return value[-2]
