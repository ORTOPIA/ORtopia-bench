"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='I011' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I011') != 'I011':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter, defaultdict
import itertools

def verify(src, sol):
    n, k, L, M = map(src.get, ('n', 'k', 'L', 'M'))
    P = [0] + src['p']
    W = [0] + src['W']
    cost = [0] + src['c_idle']
    O = src['c_overtime']
    I = range(1, n + 1)
    B = range(1, n + 2)

    def var(f, *indices):
        return f + '_' + '_'.join(map(str, indices)) if indices else f
    col = {}
    bounds = {}

    def decl(f, axes=(), binary=False):
        for ix in itertools.product(*axes):
            v = var(f, *ix)
            col[v] = []
            bounds[v] = 'BV' if binary else 'NN'
    decl('U')
    decl('A', (B,))
    for f, axes in {'C': (B, range(n + 1)), 'D': (B, B), 'S': (B,), 'alpha': (I, I), 'ps': (I, I, I)}.items():
        decl(f, axes)
    for f, axes in {'pi': (I, I), 'lam': (B, I, I), 'w': (B, I, I), 'pc': (B, I, B), 'gam': (B, I, B), 'z': (B, I)}.items():
        decl(f, axes, binary=True)
    rows = []

    def row(kind, family, ids, seq, rhs=0):
        r = var(family, *ids)
        coeff = defaultdict(float)
        for a, v in seq:
            assert v in col, v
            coeff[v] += a
        for v, a in coeff.items():
            if a:
                col[v].append((r, a))
        rows.append((kind, r, rhs))

    def one(f, *ix):
        return (1, var(f, *ix))

    def neg(f, *ix):
        return (-1, var(f, *ix))

    def mul(a, f, *ix):
        return (a, var(f, *ix))

    def add(kind, group, *ix, expr, rhs=0):
        row(kind, group, ix, expr, rhs)
    for h in B:
        add('G', 'cost', h, expr=[one('U'), mul(-O, 'S', h)] + [mul(-cost[i], 'D', h, i) for i in range(2, h + 1)])
        for i in B:
            add('G', 'idle', h, i, expr=[one('D', h, i), neg('A', i), one('C', h, i - 1)])
        for i in I:
            load = [mul(-P[j], 'lam', h, i, j) for j in I]
            base = [one('C', h, i)]
            add('G', 'avail', h, i, expr=base + [neg('A', i)] + load)
            add('G', 'queue', h, i, expr=base + [neg('C', h, i - 1)] + load)
            add('L', 'maxa', h, i, expr=base + [neg('A', i), mul(-M, 'z', h, i)] + load)
            add('L', 'maxq', h, i, expr=base + [neg('C', h, i - 1), mul(M, 'z', h, i)] + load, rhs=M)
            for j in I:
                add('L', 'eligible', h, i, j, expr=[one('lam', h, i, j), neg('pi', i, j)])
        if h <= n:
            add('G', 'overtime', h, expr=[one('S', h), neg('A', h)] + [mul(-P[j], 'lam', h, i, j) for i in range(h, n + 1) for j in I], rhs=-L)
        add('E', 'showcount', h, expr=[one('lam', h, i, j) for i in I for j in I], rhs=k)
        if h >= n + 1 - k:
            for i in range(h, n + 1):
                add('E', 'suffix', h, i, expr=[one('lam', h, i, j) for j in I], rhs=1)
        if h <= n - k:
            for i in range(1, h):
                add('E', 'prefix', h, i, expr=[one('lam', h, i, j) for j in I])
        for a in I:
            for b in I:
                diff = [one('lam', h, i, b) for i in I] + [neg('lam', h, i, a) for i in I]
                add('L', 'wind', h, a, b, expr=diff + [neg('w', h, a, b)])
                add('L', 'wabs', h, a, b, expr=[one('w', h, a, b)] + [one('lam', h, i, a) for i in I], rhs=1)
                add('L', 'wpre', h, a, b, expr=[one('w', h, a, b)] + [neg('lam', h, i, b) for i in I])
                if h >= n + 1 - k:
                    add('L', 'costorder', h, a, b, expr=[mul(M, 'w', h, a, b)] + [mul(cost[l] * P[b], 'pc', h, b, l) for l in B] + [mul(-cost[l] * P[a], 'pc', h, a, l) for l in B], rhs=M)
                if h <= n - k:
                    add('L', 'timeorder', h, a, b, expr=[mul(M, 'w', h, a, b)], rhs=M - P[b] + P[a])
        for i in I:
            for l in I:
                add('L', 'breaksize', h, i, l, expr=[one('gam', h, i, l), mul(-M, 'D', h, l)])
                add('L', 'breakprior', h, i, l, expr=[mul(L, 'gam', h, i, l)] + [one('D', h, a) for a in range(i, l)], rhs=L)
            add('E', 'nobefore', h, i, expr=[one('gam', h, i, l) for l in range(1, i)])
            add('E', 'onebreak', h, i, expr=[one('gam', h, i, l) for l in range(i, n + 2)], rhs=1)
            for j in I:
                for l in B:
                    add('L', 'joinbreak', h, i, j, l, expr=[one('pi', i, j), one('gam', h, i, l), neg('pc', h, j, l)], rhs=1)
        for j in I:
            add('E', 'onecost', h, j, expr=[one('pc', h, j, l) for l in B], rhs=1)
        add('E', 'initend', h, expr=[one('C', h, 0)])
    for i in I:
        for l in range(1, i):
            common = [one('A', l), neg('A', i)] + [mul(-W[j], 'pi', i, j) for j in I]
            if i - l <= k - 1:
                add('L', 'wait', i, l, expr=common + [mul(P[j], 'pi', a, j) for a in range(l, i) for j in I])
            else:
                add('L', 'waitlong', i, l, expr=common + [mul(k - 1, 'alpha', i, l)] + [one('ps', i, l, a) for a in range(l, i)])
        for l in I:
            for a in I:
                add('G', 'sortaux', i, l, a, expr=[one('alpha', i, l), one('ps', i, l, a)] + [mul(-P[j], 'pi', a, j) for j in I])
        add('E', 'onepatient', i, expr=[one('pi', i, j) for j in I], rhs=1)
    for j in I:
        add('E', 'oneposition', j, expr=[one('pi', i, j) for i in I], rhs=1)
    add('E', 'start', expr=[one('A', 1)])
    add('E', 'end', expr=[one('A', n + 1)], rhs=L)
    values = sol['variables_nonzero']
    assert set(values) <= set(col)
    assert all((type(v) in (int, float) and math.isfinite(v) and (v >= 0) and (bounds[k] != 'BV' or v in (0, 1)) for k, v in values.items()))
    lhs = Counter()
    for k, v in values.items():
        for name, a in col[k]:
            lhs[name] += v * a
    for sense, name, rhs in rows:
        diff = lhs[name] - rhs
        assert diff <= 1e-07 if sense == 'L' else diff >= -1e-07 if sense == 'G' else abs(diff) <= 1e-07, name
    assert [next((j for j in I if values.get(var('pi', i, j)))) for i in I] == sol['patient_order']
    assert [values.get(var('A', i), 0) for i in I] == sol['appointment_offsets_minutes']
    return values.get('U', 0)
