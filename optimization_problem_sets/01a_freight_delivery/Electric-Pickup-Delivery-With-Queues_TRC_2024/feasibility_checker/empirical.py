"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0011-SP-cargo-cycle-single-plug' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0011-SP-cargo-cycle-single-plug') != 'P0011-SP-cargo-cycle-single-plug':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade11(model, decisions)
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
from itertools import product

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def eq(x, y, tol=1e-06):
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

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
    n = 9
    K = range(2)
    P = range(1, 10)
    O = list(range(1, 19))
    F = [20, 21]
    A = O + F
    I = [0] + A
    J = A + [19]
    N = range(22)
    product = itertools.product
    B = x['battery']
    C = x['load_limit']
    M = x['M']
    D = x['distance']
    q = [0] + x['grams'] + [-i for i in x['grams']] + [0] * 3

    def ix(j):
        return min(j, 20)

    def r(i, j):
        return D[ix(i)][ix(j)]
    val, reg, row, fixed, summary = matrix()
    X = reg('x', product(I, J))
    W = reg('w', product(N, N))
    Z = reg('z', product(N, K))
    Y = reg('y', N, B)
    U = reg('u', N, 10 ** 15)
    T = reg('arr', N, 10 ** 15)
    G = reg('begin', N, 10 ** 15)
    assert x['vehicles'] == x['sessions'] == 2 and x['speed'] == 5 and (x['charge_rate'] == '200/27')
    assert x['lambda_distance'] == 1 and x['lambda_wait'] == x['speed']
    srv = x['service'] + [0]
    latest = x['latest'] + [x['latest'][-1]]
    val['y', 0] = B
    total = cnt = 0
    used = []
    charges = []
    for k, ls in enumerate(z['paths']):
        val['z', (0, k)] = val['z', (19, k)] = 1
        i = dur = load = 0
        y = B
        trace = []
        for j in [*ls, 19]:
            if j == 20:
                j = 20 + cnt
                cnt += 1
            assert j in J and i != j
            val['x', (i, j)] = 1
            dist = r(i, j)
            total += dist
            dur += 200 * dist
            y -= dist
            assert y >= 0
            trace.append([ix(j), dur, B - y, dur + (135 * (B - y) if j in F else 1000 * srv[j])])
            if j == 19:
                assert load == 0
                val['arr', 19] = val['begin', 19] = max(dur, val['arr', 19])
                break
            used.append(j)
            val['z', (j, k)] = 1
            val['u', j] = load
            val['y', j] = y
            val['arr', j] = val['begin', j] = dur
            load += q[j]
            if j in F:
                charges.append([dur, dur + 135 * (B - y)])
                dur += 135 * (B - y)
                y = B
            else:
                dur += 1000 * srv[j]
            i = j
    assert sorted(used) == sorted(A)
    for i, j in product(N, N):
        val['w', (i, j)] = int((val['arr', i], i) < (val['arr', j], j))

    def visit(i):
        return sum((X[i, j] for j in J))

    def enters(i):
        return sum((X[j, i] for j in I))
    for i in O:
        row(2, visit(i), 1, True)
        row(3, enters(i), 1, True)
    for i in F:
        row(4, visit(i), 1)
        row(5, enters(i), visit(i), True)
    for i, j in product(I, J):
        row(6, U[i] + q[i] - C * (1 - X[i, j]), U[j])
        row(10, 2 * X[i, j], sum((Z[i, k] + Z[j, k] for k in K)))
        if i in [0] + O:
            row(14, Y[j], Y[i] - r(i, j) + M * (1 - X[i, j]))
        if i in [0] + F:
            row(15, Y[j], B - r(i, j) + M * (1 - X[i, j]))
        v = G[i] + (135 * (B - Y[i]) if i in F else 1000 * srv[i]) + 200 * r(i, j)
        row(22 if i in F else 20, v, T[j] + 1000 * M * (1 - X[i, j]))
        if j in A:
            row(23 if i in F else 21, T[j], v + 1000 * M * (1 - X[i, j]))
    for i in A:
        row(7, U[i], C)
        row(12, sum((Z[i, k] for k in K)), 1)
        row(18, T[i], G[i])
        row('owner', sum((Z[i, k] for k in K)), visit(i), True)
        row('no_loop', X[i, i], 0, True)
        fixed.add(('x', (i, i)))
    for i in N:
        row(16, Y[i], B)
        row(19, 0, G[i])
        row(19, G[i], 1000 * latest[i])
        fixed.add(('w', (i, i)))
    for k in K:
        for i in O:
            row(8, Z[i, k], Z[0, k])
        for i, j in product(A, A):
            if i != j:
                row(9, Z[i, k] + Z[j, k], 3 - X[0, i] - X[0, j])
            row(11, Z[i, k] + X[i, j] - 1, Z[j, k])
        for i in P:
            row(13, Z[i, k], Z[i + n, k], True)
    for i in P:
        row(17, G[i] + 1000 * srv[i], T[i + n])
        fixed.update([('x', (i + n, i)), ('x', (0, i + n)), ('x', (i, 19))])
    for i, j in product(N, N):
        row(24, T[j] - T[i], 1000 * M * W[i, j])
        if i == j:
            continue
        row(25, W[i, j] + W[j, i], 1, True)
        if i in O and j in O and (x['site_ids'][i] == x['site_ids'][j]):
            row(26, 1000 * M * (W[i, j] - 1), G[j] - G[i] - 1000 * srv[i])
        if i in F and j in F:
            row(27, 1000 * M * (W[i, j] - 1), G[j] - G[i] - (135 * (B - Y[i])))
    obj = sum((r(i, j) * val['x', (i, j)] for i, j in product(I, J)))
    assert obj == total and sum((val['begin', i] - val['arr', i] for i in A)) == 0
    return locals()

def grade11(x, d):
    paths = [k['path'] for k in by(d, 'paths', 'vehicles')]
    assert all((r[0] == 0 and r[-1] == 19 for r in paths)) and len(paths) == 2
    z = {'paths': [[20 if i == 21 else i for i in r[1:-1]] for r in paths]}
    ns = _replay_math1(x=x, z=z)
    return ns['total']
