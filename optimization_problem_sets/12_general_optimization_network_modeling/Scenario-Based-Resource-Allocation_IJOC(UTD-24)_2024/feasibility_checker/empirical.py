"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0060-MARKVEND-TRIO-28837-199-5902-7120') != 'P0060-MARKVEND-TRIO-28837-199-5902-7120':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade60(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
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

def eq(x, y, tol=1e-06):
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def _replay_math1():
    """Sparse, rational source transcription of subproblem (24); each native row is A y >= k + a.x + t beta."""
    from fractions import Fraction as Q

    def subproblem(center, lower, upper, revenue, S):
        n = len(center)
        I = range(n)
        names = []
        nonnegative = set()

        def key(name, *ids):
            return '.'.join(map(str, (name,) + ids))

        def var(name, *ids):
            k = key(name, *ids)
            if k not in names:
                names.append(k)
            if name.startswith('eta'):
                nonnegative.add(k)
            return k
        rows = []

        def add(fam, ids, coeff, k=0, x=None, beta=0):
            rows.append((key(fam, *ids), {a: Q(b) for a, b in coeff.items() if b}, Q(k), [Q(int(x == j)) for j in I], Q(beta)))
        u = list(map(Q, center))
        hi = list(map(Q, upper))
        lo = list(map(Q, lower))
        b = list(map(Q, revenue))
        alpha = var('alpha')
        w1 = var('w1')
        y0 = [var('y0', i) for i in I]
        yv = [var('yv', i) for i in I]
        yu = [[var('yu', i, j) for j in I] for i in I]
        eta = [[var(f'eta{k}', j) for j in I] for k in (1, 2)]
        etab = {k: [[var(f'eta{k}', i, j) for j in I] for i in I] for k in (3, 4, 5, 6)}
        w2 = [var('w2', i) for i in I]
        w3 = [var('w3', i) for i in I]
        row = {alpha: 1}
        for i in I:
            row[y0[i]] = -b[i]
            row[eta[0][i]] = u[i] - hi[i]
            row[eta[1][i]] = lo[i] - u[i]
            for j in I:
                row[yu[i][j]] = -b[i] * u[j]
        add('b', (), row)
        add('c', (), {w1: -1, **{yv[i]: -b[i] for i in I}}, beta=-1)
        for j in I:
            for fam, sg in [('d', 1), ('e', -1)]:
                add(fam, (j,), {w1: 1, eta[0][j]: sg, eta[1][j]: -sg, **{yu[i][j]: -sg * b[i] for i in I}})
        for i in I:
            for use_q, e1, e2, w in [(True, 3, 4, w2[i]), (False, 5, 6, w3[i])]:
                family = ('f', 'g', 'h', 'i') if use_q else ('j', 'k', 'l', 'm')
                row = {y0[i]: 1}
                for j in I:
                    row[yu[i][j]] = u[j]
                    row[etab[e1][i][j]] = u[j] - hi[j]
                    row[etab[e2][i][j]] = lo[j] - u[j]
                add(family[0], (i,), row, k=-u[i] if use_q else 0, x=i if use_q else None)
                add(family[1], (i,), {yv[i]: 1, w: -1})
                for j in I:
                    delta = int(use_q and i == j)
                    for fam, sg in [(family[2], 1), (family[3], -1)]:
                        add(fam, (i, j), {w: 1, yu[i][j]: sg, etab[e1][i][j]: sg, etab[e2][i][j]: -sg}, k=-sg * delta)
        return (names, nonnegative, rows, {alpha: Q(1, S)})
    return locals()

def grade60(ins, d):
    from scipy.optimize import linprog
    x = list(map(num, d['x']))
    beta = num(d['beta'])
    rho = list(map(num, d['rho']))
    m = len(ins['u'])
    assert len(x) == len(ins['c']) and len(rho) == m
    req(min(x + [beta]) >= -1e-07 and eq(sum((num(c) * w for c, w in zip(ins['c'], x))), num(ins['d'])), 'budget')
    model = _replay_math1()['subproblem']
    cache = {}
    for u, v in zip(ins['u'], rho):
        k = tuple(u)
        if k not in cache:
            keys, nonneg, rows, obj = model(u, ins['lower'], ins['upper'], ins['b'], m)
            A = [[-float(coef.get(a, 0)) for a in keys] for _, coef, *_ in rows]
            B = [-float(c + sum((i * j for i, j in zip(x, f))) + b * beta) for _, _, c, f, b in rows]
            sol = linprog([float(obj.get(a, 0)) for a in keys], A_ub=A, b_ub=B, bounds=[(0 if key in nonneg else None, None) for key in keys], method='highs', options={'threads': 1})
            assert sol.success
            cache[k] = sol.fun
        req(v >= cache[k] - 1e-07, 'recourse row')
    return -sum((num(c) * w for c, w in zip(ins['b'], x))) + beta * num(ins['theta']) + sum(rho)
