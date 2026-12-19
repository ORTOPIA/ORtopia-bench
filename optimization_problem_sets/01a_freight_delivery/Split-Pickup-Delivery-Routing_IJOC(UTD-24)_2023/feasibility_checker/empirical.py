"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I014') != 'I014':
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
from collections import Counter

def verify(a, s):

    def entries(a, s, mode):
        V = range(len(a['q']))
        N = range(1, a['end'])
        K = range(a['fleet'])
        q = a['q']
        Q = a['capacity']
        end = a['end']
        M = Q + 1
        arcs = [(i, j) for i in V for j in V if i != j]
        X = lambda k, i, j: f'x_{k}_{i}_{j}'
        Y = lambda k, i: f'y_{k}_{i}'
        Z = lambda k, i: f'z_{k}_{i}'
        if mode in ('columns', 'primal'):
            for k in K:
                used = set(zip(s['fleet_routes'][k], s['fleet_routes'][k][1:])) if mode == 'primal' else set()
                for i, j in arcs:
                    yield ([X(k, i, j), int((i, j) in used)] if mode == 'primal' else [X(k, i, j), 'binary', a['cost'][i][j]])
                for i in V:
                    yield ([Y(k, i), s['y'][k][i]] if mode == 'primal' else [Y(k, i), 'continuous', 0])
                    yield ([Z(k, i), s['z'][k][i]] if mode == 'primal' else [Z(k, i), 'continuous', 0])
            return

        def row(f, k, idx, terms, op, rhs):
            coef = {}
            for name, val in terms:
                coef[name] = coef.get(name, 0) + val
            return [f, k, idx, op, rhs, {v: c for v, c in coef.items() if c}]
        for k in K:
            yield row('b', k, [], [(X(k, 0, j), 1) for j in V if j != 0] + [(X(k, i, end), -1) for i in V if i != end], '=', 0)
            for i in V:
                yield row('c', k, [i], [(X(k, i, j), 1) for j in V if j != i] + [(X(k, j, i), -1) for j in V if j != i], '=', 0)
        for i in V:
            yield row('d', None, [i], [(Y(k, i), 1) for k in K], '=', q[i])
        for k in K:
            for j in N:
                positive = q[j] > 0
                bound = min(q[j], Q) if positive else max(q[j], -Q)
                yield row('e' if positive else 'f', k, [j], [(Y(k, j), 1)] + [(X(k, j, i), -bound) for i in V if i != j], '<=' if positive else '>=', 0)
                for i in V:
                    if i != j:
                        yield row('g' if positive else 'h', k, [i, j], [(Z(k, j), 1), (Z(k, i), -1), (Y(k, j), -1), (X(k, i, j), -M if positive else M)], '>=' if positive else '<=', -M if positive else M)
            for i in V:
                yield row('i', k, [i], [(Z(k, i), 1)], '<=', Q)
            yield row('j', k, [], [(X(k, i, j), a['stop'][i][j]) for i, j in arcs], '<=', a['max_stops'])
            for i in [0, end]:
                yield row('l', k, [i], [(Y(k, i), 1)], '=', 0)
            for i in N:
                yield row('n' if q[i] > 0 else 'o', k, [i], [(Y(k, i), 1)], '>=' if q[i] > 0 else '<=', 0)
            for i in V:
                yield row('p', k, [i], [(Z(k, i), 1)], '>=', 0)
    q = a['q']
    Q = a['capacity']
    n = a['end']
    assert all((type(i) is int for v in s['fleet_routes'] for i in v))
    assert len(s['fleet_routes']) == len(s['y']) == len(s['z']) == 8 and all((len(r) == len(q) for r in s['y'] + s['z']))
    for k, steps in enumerate(s['fleet_routes']):
        if not steps:
            assert not any(s['y'][k]) and (not any(s['z'][k]))
            continue
        assert steps[0] == steps[-1] == 0 and steps[-2] == n
        assert len(set(steps[1:-2])) == len(steps[1:-2]) and all((0 < i < n for i in steps[1:-2]))
        inventory = s['z'][k][0]
        assert 0 <= inventory <= Q
        for j in steps[1:-2]:
            inventory += s['y'][k][j]
            assert inventory == s['z'][k][j] and 0 <= inventory <= Q
        assert inventory == s['z'][k][n]
    val = dict(entries(a, s, 'primal'))
    cols = list(entries(a, s, 'columns'))
    assert len(cols) == len(val) == len(set((r[0] for r in cols))) == 1920
    objective = 0
    for name, kind, c in cols:
        if kind == 'binary':
            assert val[name] in (0, 1)
        objective += c * val[name]
    families = Counter()
    for family, k, idx, op, rhs, terms in entries(a, s, 'rows'):
        lhs = sum((val[name] * coef for name, coef in terms.items()))
        assert lhs == rhs if op == '=' else lhs <= rhs if op == '<=' else lhs >= rhs, (family, k, idx)
        assert terms
        families[family] += 1
    return objective
