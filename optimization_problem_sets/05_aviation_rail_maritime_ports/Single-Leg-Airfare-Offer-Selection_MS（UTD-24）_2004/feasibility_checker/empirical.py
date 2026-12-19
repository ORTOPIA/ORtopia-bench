"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0447-REAL45-R3') != 'P0447-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check0447(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import numpy as np
import itertools, collections
from fractions import Fraction as Q

def close(a, b, tol=1e-07):
    a = float(a)
    b = float(b)
    assert math.isfinite(a) and math.isfinite(b) and (abs(a - b) <= tol), (a, b, tol)

def check0447(x, dec):
    from functools import lru_cache
    rates = x['fare_products_cents']
    types = x['preference_types']
    n = len(rates)
    T = x['horizon']
    C = x['capacity']
    assert (T, C, n) == (311, 178, 204)
    bags = [[] for _ in rates]
    for q in types:
        assert max(q['rank']) - min(q['rank']) <= 3
        bags[min(q['rank'])].append(q)

    @lru_cache(None)
    def outcome(mask):
        assert 0 <= mask < 1 << n
        sold = cents = 0
        for q in types:
            g = next((k for k in q['rank'] if mask >> k & 1), None)
            if g is not None:
                sold += q['weight']
                cents += q['weight'] * rates[g]
        return (sold, cents)

    def hull(points):
        H = []
        for s, r in sorted(set(points), key=lambda v: (v[0], -v[1])):
            if H and (s == H[-1][0] or r <= H[-1][1]):
                continue
            while len(H) > 1:
                a, b = H[-2]
                c, d = H[-1]
                if (d - b) * (s - c) > (r - d) * (c - a):
                    break
                H.pop()
            H.append((s, r))
        return H
    H = {0: [(0, 0)]}
    for j in range(n - 1, -1, -1):
        step = collections.defaultdict(list)
        for k, frontier in H.items():
            for a in range(2):
                mask = 2 * k + a
                s = r = 0
                for q in bags[j]:
                    for i in q['rank']:
                        if mask >> i - j & 1:
                            s += q['weight']
                            r += q['weight'] * rates[i]
                            break
                step[mask & 7].extend(((s + u, r + w) for u, w in frontier))
        H = {k: hull(v) for k, v in step.items()}
    frontier = hull(itertools.chain.from_iterable(H.values()))
    ordinal = {z: i for i, z in enumerate(frontier)}
    V = dec['values']
    M = dec['menus']
    assert np.shape(V) == (T + 1, C + 1) and np.shape(M) == (T, C) and (not any(V[0])) and (not any((z[0] for z in V)))
    a = Q(x['arrival_num'], x['arrival_den'] * sum((g['weight'] for g in types)))
    r = a.numerator
    d = a.denominator
    W = [0] * (C + 1)
    D = 1
    for t, row in enumerate(M, 1):
        Y = [0]
        for j, cell in enumerate(row, 1):
            assert cell.isdecimal()
            m, f = outcome(int(cell))
            k = ordinal[m, f]
            slope = W[j] - W[j - 1]
            assert slope >= 0
            offer = D * f - slope * m
            for u, v in frontier[max(0, k - 1):k + 2]:
                assert offer >= D * v - slope * u
            Y.append(d * W[j] + r * offer)
            close(Y[-1] / (D * d), V[t][j], 1e-08)
        W = Y
        D *= d
    answer = Q(W[-1], D)
    return answer
