"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0189-Campinas-moving-rendezvous') != 'P0189-Campinas-moving-rendezvous':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0189(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools
from fractions import Fraction as F
from collections import Counter, defaultdict

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise KeyError(keys)

def integer(v):
    t = num(v)
    ck(abs(round(t) - t) < 1e-06, 'nonintegral control')
    return round(t)

def eq(u, v, msg='balance', tol=1e-06):
    x, y = (num(u), num(v))
    ck(abs(x - y) <= tol + 1e-10 * abs(y), msg)

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

class Invalid(Exception):
    pass

def _replay_math1(x, z):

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
    assert x['K'] == x['D'] == 2 and x['cost'][1:3] == [1, 1] and (sum(x['grams']) > x['Q'])
    K = D = range(2)
    O = range(6)
    Om = range(5)
    Op = range(1, 6)
    Oo = range(1, 5)
    C = range(6, 14)
    N = range(14)
    P = itertools.product

    def coord(i):
        return i if i < 5 else 0 if i == 5 else i - 1
    R = lambda i, j: x['road'][coord(i)][coord(j)]
    A = lambda i, j: x['air'][coord(i)][coord(j)]
    due = lambda c: x['due'][c - 6]
    m = x['M']
    limit = 14 * max(max(map(max, x['road'])), max(map(max, x['air'])))
    assert 2 * limit < m and min((A(i, c) for i, c in P(O, C))) > 0
    g, _, __, w = x['cost']
    val, reg, row, fixed, summary = matrix()
    arcs = [(i, j) for i, j in P(Om, Op) if i != j]
    da = arcs + list(P(Om, C)) + list(P(C, Op))
    alpha = reg('alpha', ((k, i, j) for k in K for i, j in arcs))
    beta = reg('beta', ((k, d, i, j) for k, d in P(K, D) for i, j in da))
    E = reg('used', K)
    T = reg('delta', P(K, N), limit)
    mu = reg('mu', P(K, N), 6)
    phi = reg('phi', P(K, D, N), 14)
    plus = reg('late', P(K, C), limit)
    minus = reg('early', P(K, C), limit)
    drive = flight = tardy = 0
    loads = []
    skips = 0
    seen = []
    for k, b in enumerate(z['tours']):
        p = b['road'][:]
        assert p[0] == p[-1] == 0 and set(p[1:-1]) <= set(Oo) and (len(set(p[1:-1])) == len(p) - 2)
        p[-1] = 5
        val['used', k] = int(len(p) > 2)
        t = [0] * len(p)
        jobs = defaultdict(list)
        load = 0
        for a, i in enumerate(p):
            val['mu', (k, i)] = a
        for i, j in zip(p, p[1:]):
            val['alpha', (k, i, j)] = 1
            drive += R(i, j)
        assert len(b['flights']) == 2
        for d, trips in enumerate(b['flights']):
            last = 0
            path = [0]
            for a, c, b0 in trips:
                c += 6
                assert c in C and last <= a < b0 < len(p)
                path.extend(p[last + 1:a + 1] + [c, p[b0]])
                last = b0
                skips += int(b0 > a + 1)
                jobs[a].append((c, b0))
                flight += A(p[a], c) + A(p[b0], c)
                seen.append(c)
                load += x['grams'][c - 6]
            path += p[last + 1:]
            for a, i in enumerate(path):
                val['phi', (k, d, i)] = a
            for i, j in zip(path, path[1:]):
                val['beta', (k, d, i, j)] = 1
        for a, i in enumerate(p):
            val['delta', (k, i)] = t[a]
            if i == 5:
                break
            t[a + 1] = max(t[a + 1], t[a] + R(i, p[a + 1]))
            for c, b0 in jobs[a]:
                cur = t[a] + A(i, c)
                t[b0] = max(t[b0], cur + A(p[b0], c))
                val['delta', (k, c)] = cur
                val['late', (k, c)] = max(0, cur - due(c))
                val['early', (k, c)] = max(0, due(c) - cur)
                tardy += max(0, cur - due(c))
        loads.append(load)
    assert sorted(seen) == list(C)
    for k in K:
        fixed.update([('delta', (k, 0)), ('mu', (k, 0)), *(('mu', (k, c)) for c in C), *(('phi', (k, d, 0)) for d in D)])

        def inp(j):
            return sum((alpha[k, i, j] for i in Om))

        def out(i):
            return sum((alpha[k, i, j] for j in Op))
        row('truck_out', out(0), 1, True)
        row('truck_in', inp(5), 1, True)
        for j in Oo:
            row('truck_flow', inp(j), out(j), True)
            row('truck_visit', out(j), 1)
        row('start', T[k, 0], 0, True)
        for i, j in arcs:
            row('truck_time', T[k, i] + R(i, j) - T[k, j], m * (1 - alpha[k, i, j]))
            row('truck_rank', mu[k, i] - mu[k, j], 6 * (1 - alpha[k, i, j]) - 1)
        row('load', sum((x['grams'][c - 6] * beta[k, d, i, c] for d, i, c in P(D, Om, C))), x['Q'])
        row('activation', alpha[k, 0, 5], 1 - E[k], True)
        for d in D:

            def bi(j):
                return sum((beta[k, d, i, j] for i in [*Om, *C]))

            def bo(i):
                return sum((beta[k, d, i, j] for j in [*Op, *C]))
            row('drone_out', bo(0), 1, True)
            row('drone_in', bi(5), 1, True)
            for j in [*Oo, *C]:
                row('drone_flow', bi(j), bo(j), True)
                row('drone_visit', bo(j), 1)
            for i in Om:
                row('takeoff', sum((beta[k, d, i, c] for c in C)), 1)
            for j in Op:
                row('land', sum((beta[k, d, c, j] for c in C)), 1)
            for i, c in P(Om, C):
                row('air_out', T[k, i] + A(i, c) - T[k, c], m * (1 - beta[k, d, i, c]))
                row('launch_link', beta[k, d, i, c], out(i))
            for c, j in P(C, Op):
                row('air_in', T[k, c] + A(j, c) - T[k, j], m * (1 - beta[k, d, c, j]))
                row('return_link', beta[k, d, c, j], inp(j))
            for i, j in arcs:
                row('ride', T[k, i] + R(i, j) - T[k, j], m * (1 - beta[k, d, i, j]))
                row('ride_link', beta[k, d, i, j], alpha[k, i, j])
            for c, i, j in P(C, Om, Op):
                row('sync', T[k, i] - T[k, j], m * (2 - beta[k, d, i, c] - beta[k, d, c, j]))
            for c in C:
                row('enabled', bi(c), E[k])
            for i, j in da:
                row('air_rank', phi[k, d, i] - phi[k, d, j], 14 * (1 - beta[k, d, i, j]) - 1)
        for c in C:
            row('deviation', T[k, c] - due(c) * sum((beta[k, d, i, c] for d, i in P(D, Om))), plus[k, c] - minus[k, c], True)
    for c in C:
        row('served_in', sum((beta[k, d, i, c] for k, d, i in P(K, D, Om))), 1, True)
        row('served_out', sum((beta[k, d, c, j] for k, d, j in P(K, D, Op))), 1, True)
    assert sum((val['used', k] for k in K)) == 2
    assert drive == sum((R(i, j) * val['alpha', (k, i, j)] for k in K for i, j in arcs))
    assert flight == sum((A(i, j) * val['beta', (k, d, i, j)] for k, d in P(K, D) for i, j in da if i in C or j in C))
    assert tardy == sum((val['late', (k, c)] for k, c in P(K, C)))
    cost = 2 * g + drive + flight + w * tardy
    summary()
    return locals()

def g0189(x, d):
    tours = []
    for a in d['tours']:
        fl = []
        for b in pick(a, 'flights', 'drones'):
            if isinstance(b, dict):
                b = b['flights']
            fl.append([list(map(integer, v['flight'] if isinstance(v, dict) else v)) for v in b])
        tours.append(dict(road=list(map(integer, pick(a, 'road', 'truck'))), flights=fl))
    ck(len(tours) == 2, 'fleet')
    try:
        return _replay_math1(x=x, z=dict(tours=tours))['cost']
    except AssertionError as ex:
        raise Invalid('truck/drone constraint L' + 'violation' + ' ' + str(ex)[:33])
