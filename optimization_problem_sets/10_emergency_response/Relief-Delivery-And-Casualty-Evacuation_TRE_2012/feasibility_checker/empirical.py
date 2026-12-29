"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0322-Tainan-Relief-Fleet') != 'P0322-Tainan-Relief-Fleet':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade322(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools
from fractions import Fraction as F
from collections import Counter

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def _replay_math1(x):
    H = x['CS']
    D = x['CD']
    C = H + D
    V = x['vehicles']
    assert H == x['CH'] == [0, 1] and D == list(range(2, 21))
    assert len(V) == 2 and all(type(t[key]) is int and t[key] > 0 for t in V for key in ('capu', 'capl', 'mv'))
    assert list(map(sum, x['uq'])) == [73, 45] and x['tsup'] == [80, 80] and (sum(x['lq']) == 38) and (x['lsq'] == [5, 35])
    cols = list(itertools.permutations(C, 2))
    E = [(i, j, k) for i, j in cols for k in range(2)]
    dist = x['distance_m']
    cost = [dist[i][j] for i, j, _ in E]

    def check(y, u, l, s, caps=True):
        assert set(y) <= set(E) and len(u) == len(s) == 2 and all((set(f) <= set(cols) for f in u + [l])) and all((set(f) <= set(H) for f in s))
        assert all((type(v) == int and v >= 0 for f in u + s + [l, y] for v in f.values()))

        def receive(f, i):
            return sum((f[j, i] - f[i, j] for j in C))
        for q in range(2):
            assert sum(s[q].values()) <= x['tsup'][q]
            for i in H:
                assert -receive(u[q], i) <= s[q][i]
            for i, d in zip(D, x['uq'][q]):
                assert receive(u[q], i) == d
        for i, d in zip(D, x['lq']):
            assert receive(l, i) == -d
        for i, v in zip(H, x['lsq']):
            assert receive(l, i) <= v
        for k, t in enumerate(V):
            for i in D:
                assert sum((y[i, j, k] - y[j, i, k] for j in C)) == 0
            assert sum((y[i, j, k] for i in H for j in C)) <= t['mv']
        tight = [0, 0]
        viol = [0, 0]
        for i, j in cols:
            for r, (p, typ) in enumerate([(u[0][i, j] + u[1][i, j], 'capu'), (l[i, j], 'capl')]):
                cap = sum((y[i, j, k] * t[typ] for k, t in enumerate(V)))
                tight[r] += int(cap > 0 and p == cap)
                viol[r] += int(p > cap)
        if caps:
            assert not any(viol)
        return (sum((y[e] * v for e, v in zip(E, cost))), tight, viol)
    return locals()

def grade322(x, d):

    def parse(key):
        for r in d[key]:
            if type(r) == dict:
                idx = []
                if key in ('SUP', 'UZ'):
                    idx.append(by(r, 'commodity', 'a'))
                if key == 'SUP':
                    idx.append(by(r, 'supply_point', 's'))
                else:
                    idx.extend([by(r, 'from', 'o'), by(r, 'to', 'p')])
                if key == 'Y':
                    idx.append(by(r, 'vehicle', 'v'))
                r = idx + [by(r, 'count', 'value')]
            yield list(map(integ, r))
    s = [Counter(), Counter()]
    u = [Counter(), Counter()]
    y = Counter()
    l = Counter()
    for a, i, w in parse('SUP'):
        s[a][i] += w
    for i, j, k, w in parse('Y'):
        y[i, j, k] += w
    for a, i, j, w in parse('UZ'):
        u[a][i, j] += w
    for i, j, w in parse('LZ'):
        l[i, j] += w
    return _replay_math1(x=x)['check'](y, u, l, s)[0]
