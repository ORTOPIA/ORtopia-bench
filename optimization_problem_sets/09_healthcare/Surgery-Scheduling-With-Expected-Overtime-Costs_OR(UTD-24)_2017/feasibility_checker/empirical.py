"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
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
    return {'passed': True, 'category': 'verified', 'scope': 'Resource eligibility, precedence and reconstructed overtime across all 168 scenarios', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from itertools import permutations
import itertools

def verify(d, w):
    Fraction = F
    sc = d['scenarios_seconds']
    N = len(sc)
    assert N == 168 and d['nominal_weight'] == '1/168'
    assert d['room_open_dollars'] == [900] * 4 and d['anes_activation_dollars'] == [1000] * 3 and (d['room_overtime_dollars_per_hour'] == [450] * 4) and (d['anes_overtime_dollars_per_hour'] == [150] * 3)
    assert d['regular'] == [1, 1, 0] and d['on_call'] == [0, 0, 1]
    assert d['shift_start_seconds'] == [0] * 3 and d['shift_end_seconds'] == [28800] * 3 and (d['room_regular_end_seconds'] == 28800)
    assert d['anes_eligibility'] == [[1] * 3] * 5 and d['room_eligibility'] == [[1, 1, 0, 0]] + [[0, 0, 1, 1]] * 4
    I = range(5)
    A = range(3)
    R = range(4)
    P = list(permutations(I, 2))
    order = w['topological_order']
    room = w['room']
    anes = w['anes']
    assert len(order) == len(room) == len(anes) == len(I) and set(order) == set(I)
    assert all((type(q) is int for q in order + room + anes))
    assert set(room) <= set(R) and set(anes) <= set(A)
    M = d['big_m_seconds']
    x = [[int(a == q) for a in A] for q in anes]
    z = [[int(r == q) for r in R] for q in room]
    v = [int(r in room) for r in R]
    y = [int(a in anes and (not d['regular'][a])) for a in A]
    s = [d['shift_start_seconds'][anes[i]] for i in I]
    u = [[int(order.index(i) < order.index(j) and (room[i] == room[j] or anes[i] == anes[j])) for j in I] for i in I]
    for k, i, j in itertools.product(I, I, I):
        if u[i][k] and u[k][j]:
            u[i][j] = 1

    def relation(assignment, resources):
        return [[[u[i][j] * int(assignment[i] == assignment[j] == k) for j in I] for i in I] for k in resources]
    alpha = relation(anes, A)
    beta = relation(room, R)
    for i in I:
        assert sum(x[i]) == sum(z[i]) == 1 and all((b in (0, 1) for b in x[i] + z[i]))
        for a in A:
            assert x[i][a] <= d['anes_eligibility'][i][a] and x[i][a] <= d['regular'][a] + y[a] and (s[i] >= d['shift_start_seconds'][a] - M * (1 - x[i][a]))
        for r in R:
            assert z[i][r] <= v[r] and z[i][r] <= d['room_eligibility'][i][r]
    assert all((y[a] in (0, 1) and y[a] <= d['on_call'][a] for a in A)) and all((t in (0, 1) for t in v))
    for i, j in P:
        assert u[i][j] in (0, 1) and u[i][j] + u[j][i] <= 1
        for family, assignment, res in [(alpha, x, A), (beta, z, R)]:
            for k in res:
                a = family[k][i][j]
                opposite = family[k][j][i]
                assert a in (0, 1) and a <= u[i][j] and (max(0, assignment[i][k] + assignment[j][k] - 1) <= a + opposite <= min(assignment[i][k], assignment[j][k]))
        for a in A:
            for r in R:
                assert alpha[a][i][j] >= x[i][a] + x[j][a] + beta[r][i][j] - 2 and beta[r][i][j] >= z[i][r] + z[j][r] + alpha[a][i][j] - 2
    for i, j, k in permutations(I, 3):
        assert u[i][k] >= u[i][j] + u[j][k] - 1
    assert all((not tab[i][i] for tab in [u, *alpha, *beta] for i in I))
    total = (sum((1000 * t for t in y)) + sum((900 * t for t in v))) * N * 24
    for ds in sc:
        st = s[:]
        for j in order:
            st[j] = max([st[j]] + [st[i] + ds[i] for i in I if u[i][j]])
        aa = [max([0] + [st[i] + ds[i] - 28800 - M * (1 - x[i][a] + y[a]) for i in I]) for a in A]
        rr = [max([0] + [st[i] + ds[i] - 28800 - M * (1 - z[i][r]) for i in I]) for r in R]
        assert len(st) == 5 and len(aa) == 3 and (len(rr) == 4) and (min(st + aa + rr) >= 0)
        for i, j in P:
            assert st[j] >= st[i] + ds[i] - M * (1 - u[i][j])
        for i in I:
            assert st[i] >= s[i]
            for a in A:
                assert aa[a] >= st[i] + ds[i] - 28800 - M * (1 - x[i][a] + y[a])
            for r in R:
                assert rr[r] >= st[i] + ds[i] - 28800 - M * (1 - z[i][r])
        total += sum(aa) + 3 * sum(rr)
    return F(total, 24 * N)
