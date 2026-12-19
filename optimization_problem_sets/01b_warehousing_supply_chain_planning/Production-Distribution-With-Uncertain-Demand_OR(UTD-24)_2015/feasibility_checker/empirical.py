"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0030-Iowa-Production-Dispatch') != 'P0030-Iowa-Production-Dispatch':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade30(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools, collections
from fractions import Fraction as F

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

def eq(x, y, tol=1e-06):
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def _replay_math1(x, a):

    def integer(v):
        return type(v) == int and v >= 0
    V = range(8)
    I = range(1, 8)
    T = range(2)
    K = range(2)
    assert len(a['plan']) == 2 and len(a['recourse']) == len(x['demand']) == 26
    L = x['L']
    Q = x['Q']
    C = x['C']
    fixed = 0
    vars = {}
    rows = collections.Counter()
    uniq = set()
    used = set()

    def add(key, val, fix=False):
        assert integer(val) and key not in vars
        vars[key] = (val, fix)
        return key

    def row(f, vec, rhs, eq=False):
        rows[f] += 1
        w = collections.Counter()
        cost = 0
        for u, k in vec:
            v, fix = vars[u]
            cost += k * v
            if not fix:
                w[u] += k
        assert cost == rhs if eq else cost <= rhs, (f, cost, rhs)
        rhs -= sum((vars[u][0] * k for u, k in vec if vars[u][1]))
        r = sorted(((u, k) for u, k in w.items() if k))
        if not r or (not eq and rhs >= 0 and all((k < 0 for u, k in r))):
            return
        g = math.gcd(rhs, *(k for u, k in r))
        if eq and r[0][1] < 0:
            g = -g
        used.update((u for u, k in r))
        uniq.add((eq, rhs // g, tuple(((u, k // g) for u, k in r))))

    def Z(t, k, i):
        return ('z', t, k, i)

    def X(t, k, i, j):
        return ('x', t, k, min(i, j), max(i, j))

    def y(t):
        return ('y', t)
    for t in T:
        act = a['plan'][t]
        assert act['setup'] <= 1 and len(act['routes']) == 2
        add(y(t), act['setup'])
        fixed += act['setup'] * x['setup_cost']
        for k, path in enumerate(act['routes']):
            assert len(set(path)) == len(path) and set(path) <= set(I)
            for i in V:
                add(Z(t, k, i), int(bool(path) if i == 0 else i in path), k == 1 and i == 1)
            walk = [0] + path + [0]
            tally = collections.Counter((tuple(sorted(e)) for e in zip(walk, walk[1:])))
            for i, j in itertools.combinations(V, 2):
                assert tally[i, j] <= (1 if i else 2)
                add(X(t, k, i, j), tally[i, j], k == 1 and 1 in (i, j))
                fixed += tally[i, j] * x['travel'][i][j]
            for i in V:
                row('degree', [(X(t, k, i, j), 1) for j in V if j != i] + [(Z(t, k, i), -2)], 0, True)
            for i in I:
                row('depot', [(Z(t, k, i), 1), (Z(t, k, 0), -1)], 0)
            for i, j in itertools.combinations(I, 2):
                for e in [i, j]:
                    row('endpoint', [(X(t, k, i, j), 1), (Z(t, k, e), -1)], 0)
            for l in range(2, 8):
                for subset in itertools.combinations(I, l):
                    for e in subset:
                        row('subtour', [(X(t, k, i, j), 1) for i, j in itertools.combinations(subset, 2)] + [(Z(t, k, i), -1) for i in subset if i != e], 0)
        for i in I:
            row('once', [(Z(t, k, i), 1) for k in K], 1)
            row('order', [(Z(t, k, j), (-1 if k == 0 else 1) * 2 ** (i - j)) for j in range(1, i + 1) for k in K], 0)
        row('use', [(Z(t, 1, 0), 1), (Z(t, 0, 0), -1)], 0)
    goal = 26 * fixed
    rec = cap_saving = load_saving = storage = lost = 0
    truck_hits = plant_hits = 0
    for s, dd in enumerate(x['demand']):
        val = 0
        prev = None
        assert len(a['recourse'][s]['plan']) == 2
        for t in T:
            g = a['recourse'][s]['plan'][t]
            u = [0] + dd[t]
            p = add(('p', s, t), g['production'])
            val += x['production_cost'] * g['production']
            row('activation', [(p, 1), (y(t), -min(C, sum(map(sum, dd[t:]))))], 0)
            plant_hits += int(g['production'] == C)
            stocks = []
            short = {}
            q = {}
            assert len(g['inventory']) == 8 and len(g['delivered']) == 2 and (len(g['shortage']) == 7)
            for i in V:
                v = g['inventory'][i]
                stocks.append(add(('I', s, t, i), v))
                val += v * x['holding'][i]
                row('storage', [(stocks[i], 1)], L[i] - u[i])
                storage += v
                if i:
                    v = g['shortage'][i - 1]
                    short[i] = add(('e', s, t, i), v)
                    val += v * x['shortage'][i - 1]
                    lost += v
            for k in K:
                assert len(g['delivered'][k]) == 7
                for i in I:
                    upper = min(Q, L[i], sum((a1[i - 1] for a1 in dd[t:])))
                    q[k, i] = add(('q', s, t, k, i), g['delivered'][k][i - 1], k == 1 and i == 1 or not upper)
                    row('visit', [(q[k, i], 1), (Z(t, k, i), -upper)], 0)
                row('vehicle', [(q[k, i], 1) for i in I] + [(Z(t, k, 0), -Q)], 0)
                truck_hits += int(sum(g['delivered'][k]) == Q)
            for i in V:
                side = [(p, 1)] + [(q[k, j], -1) for k in K for j in I] if i == 0 else [(short[i], 1)] + [(q[k, i], 1) for k in K]
                row('balance', side + [(stocks[i], -1)] + ([(prev[i], 1)] if t else []), u[i] - (0 if t else x['initial'][i]), True)
            prev = stocks
        goal += val
    return locals()

def grade30(x, d):

    def route(r):
        if isinstance(r, dict) and 'edges' in r and ('route_node_indices' not in r):
            edges = [(v['from'], v['to']) for v in r['edges'] for _ in range(integ(v['traversals']))]
            ret = [0]
            while edges:
                e = next((edge for edge in edges if ret[-1] in edge))
                ret.append(sum(e) - ret[-1])
                edges.remove(e)
            assert [int(i in ret) for i in range(8)] == r['visits']
            r = ret
        if isinstance(r, dict):
            r = r['route_node_indices']
        assert r[0] == r[-1] == 0
        return r[1:-1]

    def ar(v, s=1):
        if isinstance(v, dict):
            v = v.get('quantities', v)
            v = [v[k] for k in x['areas'][s:]]
        return list(map(integ, v))

    def week(w):
        return dict(production=integ(w['production']), inventory=ar(w['inventory'], 0), shortage=ar(w['shortage']), delivered=list(map(ar, w['delivered'])))
    a = dict(plan=[dict(setup=int(w['setup']) if type(w['setup']) == bool else integ(w['setup']), routes=list(map(route, by(w, 'vehicles', 'routes')))) for w in (d['plan']['weeks'] if isinstance(d['plan'], dict) else d['plan'])], recourse=[dict(plan=list(map(week, rec['weeks'] if isinstance(rec, dict) else rec))) for rec in d['scenarios']])
    ns = _replay_math1(x=x, a=a)
    return ns['goal'] / 26
