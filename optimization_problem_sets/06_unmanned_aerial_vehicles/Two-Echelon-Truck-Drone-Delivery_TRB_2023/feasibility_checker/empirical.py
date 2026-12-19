"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0072-Curitiba-two-airframes') != 'P0072-Curitiba-two-airframes':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade72(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools
from fractions import Fraction as F
from collections import Counter, defaultdict

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def eq(x, y, tol=1e-06):
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def _replay_math1(x, z):
    from collections import defaultdict, Counter

    class Lin(dict):

        def __mul__(s, k):
            return Lin({a: v * k for a, v in s.items()})
        __rmul__ = __mul__

        def __add__(s, x):
            r = Lin(s)
            for k, v in (x if isinstance(x, Lin) else {None: x}).items():
                r[k] = r.get(k, 0) + v
            return r
        __radd__ = __add__

        def __neg__(s):
            return s * -1

        def __sub__(s, x):
            return s + -x

        def __rsub__(s, x):
            return -s + x

    def matrix():
        val = defaultdict(int)
        ub = {}
        rows = []
        fixed = set()
        counts = Counter()

        def reg(name, indices, limit=1):
            t = defaultdict(Lin)
            for k in indices:
                tag = (name, k)
                t[k] = Lin({tag: 1})
                ub[tag] = limit
            return t

        def row(group, l, r, eq=False):
            d = Lin() + l - r
            rhs = -d.pop(None, 0)
            d = {k: v for k, v in d.items() if v}
            a = sum((val[k] * v for k, v in d.items()))
            assert a == rhs if eq else a <= rhs, (group, d, a, rhs)
            counts[group] += 1
            rows.append((d, rhs, eq))

        def summary():
            assert all((k in ub and isinstance(v, int) and (0 <= v <= ub[k]) for k, v in val.items()))
            assert not any((val[k] for k in fixed))
            keep = set()
            active = set()
            for d, r, eq in rows:
                t = sorted(((k, v) for k, v in d.items() if k not in fixed))
                if not t:
                    continue
                if not eq and sum((max(v, 0) * ub[k] for k, v in t)) <= r:
                    continue
                div = math.gcd(r, *(v for k, v in t))
                if eq and t[0][1] < 0:
                    div = -div
                active.update((k for k, v in t))
                keep.add((tuple(((k, v // div) for k, v in t)), r // div, eq))
            return dict(native_variables=len(ub), families=dict(Counter((k for k, i in ub))), linear_rows=len(rows), by_group=counts, fixed_to_zero=len(fixed), reduced_variables=len(ub) - len(fixed), reduced_rows=len(keep), variables_in_reduced_rows=len(active), native_assignment=[[k, i, v] for (k, i), v in val.items() if v])
        return (val, reg, row, fixed, summary)
    n = len(x['grams'])
    Z = range(1, n + 1)
    V = range(n + 1)
    K = range(2)
    D = range(2)
    m = x['M']
    T = x['horizon']
    R = x['road']
    A = x['air']
    q = [0] + x['grams']
    sv = [0] + x['service']
    U = [i for i in Z if q[i] <= x['fly_g']]
    e = {(i, j) for i in Z for j in U if i != j and x['d_m'][i][j] <= x['radius']}
    assert x['K'] == x['D'] == x['Gamma'] == len(z['routes']) == 2
    assert m > sum(q) + 3 * T + max(map(max, R)) + 2 * max(map(max, A)) + x['launch'] + x['air_service']
    val, reg, row, fixed, summary = matrix()
    P = itertools.product
    X = reg('x', ((k, i, j) for k, i, j in P(K, V, V) if i != j))
    Y = reg('y', P(K, D))
    B = reg('h', P(K, Z))
    W = reg('omega', P(K, Z), x['Q'])
    L = reg('a', V, T)
    S = reg('phi', Z, T)
    u = reg('u', P(Z, U))
    v = reg('z', P(Z, U))
    for i, j in P(Z, U):
        if (i, j) not in e:
            fixed.add(('u', (i, j)))
        if i == j or ((i, j) not in e and (not any(((r, i) in e and (r, j) in e for r in Z)))):
            fixed.add(('z', (i, j)))
    nextid = 0
    drive = stop = 0
    cover = []
    loads = []
    ends = []
    for k, tour in enumerate(z['routes']):
        for d in range(tour['count']):
            val['y', (k, nextid)] = 1
            nextid += 1
        prev = at = 0
        load = x['device'] * tour['count']
        for g in tour['stops']:
            i = g['root']
            cover.append(i)
            delta = R[prev][i]
            at += delta
            drive += delta
            val['x', (k, prev, i)] = 1
            val['a', i] = at
            mass = q[i]
            dwell = sv[i]
            prev = i
            if g['chains']:
                val['h', (k, i)] = 1
            for seq in g['chains']:
                a = i
                time0 = at
                for j in seq:
                    cover.append(j)
                    mass += q[j]
                    val['u', (i, j)] = val['z', (a, j)] = 1
                    val['a', j] = time0 + x['launch'] + A[i][j]
                    time0 = val['a', j] + x['air_service'] + A[j][i]
                    a = j
                dwell = max(dwell, time0 - at)
            val['omega', (k, i)] = mass
            val['phi', i] = dwell
            load += mass
            at += dwell
            stop += dwell
        if prev:
            val['x', (k, prev, 0)] = 1
        drive += R[prev][0]
        ends.append(at + R[prev][0])
        loads.append(load)
    val['a', 0] = max(ends)
    assert sorted(cover) == list(Z)

    def enter(k, i):
        return sum((X[k, j, i] for j in V))

    def hh(i):
        return sum((B[k, i] for k in K))

    def yy(k):
        return sum((Y[k, d] for d in D))

    def fly(i):
        return sum((u[j, i] for j in Z))

    def arr(i, j):
        return sum((X[k, i, j] for k in K))
    for i in Z:
        row(1, sum((enter(k, i) for k in K)) + fly(i), 1, True)
    for k in K:
        row(2, sum((X[k, 0, i] for i in Z)), 1)
        row(7, yy(k), x['Gamma'])
        row(17, sum((W[k, i] for i in Z)) + x['device'] * yy(k), x['Q'])
        for i in V:
            row(3, enter(k, i), sum((X[k, i, j] for j in V)), True)
        for i in Z:
            row(5, B[k, i], yy(k))
            row(6, B[k, i], enter(k, i))
            row(14, sum((v[i, j] for j in U)), yy(k) + m * (1 - B[k, i]))
            row(16, q[i] + sum((q[j] * u[i, j] for j in U)) - W[k, i], m * (1 - enter(k, i)))
    for i, j in P(Z, U):
        row(4, u[i, j], hh(i))
        row(8, u[i, j], int((i, j) in e))
        if i in U:
            row(10, v[i, j] + hh(i), 1 + u[i, j])
            row(13, v[i, j], fly(i) + hh(i))
            for l in Z:
                row(12, u[l, i] - u[l, j], 1 + hh(i) - v[i, j])
                row(21, L[i] + x['air_service'] + A[i][l] + x['launch'] + A[l][j] - L[j], m * (2 - v[i, j] - u[l, i]))
        else:
            row(11, v[i, j], u[i, j])
        row(20, L[i] + x['launch'] + A[i][j] - L[j], m * (2 - v[i, j] - u[i, j]))
        row(23, L[j] + x['air_service'] + A[j][i] - L[i] - S[i], m * (1 - u[i, j]))
    for j in U:
        row(9, fly(j), sum((v[i, j] for i in Z)), True)
    for i in Z:
        row(15, sum((v[i, j] for j in U)), 1 + m * hh(i))
        row(18, R[0][i] - L[i], m * (1 - arr(0, i)))
        for j in V:
            row(19, L[i] + S[i] + R[i][j] - L[j], m * (1 - arr(i, j)))
        row(22, sv[i] * sum((enter(k, i) for k in K)), S[i])
    for i in V:
        row(24, L[i], T)
    for d in D:
        row(25, sum((Y[k, d] for k in K)), 1)
    return locals()

def grade72(x, d):
    ns = _replay_math1(x=x, z=d)
    assert all((t['count'] >= 0 and all((len(g['chains']) <= t['count'] for g in t['stops'])) for t in d['routes']))
    return ns['drive'] + ns['stop']
