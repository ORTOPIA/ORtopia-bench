"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0004-LaDe-Shanghai-peak-robust' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0004-LaDe-Shanghai-peak-robust') != 'P0004-LaDe-Shanghai-peak-robust':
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
from fractions import Fraction as F

def verify(x, candidate):

    def moment(t):
        n, b, c = t
        return (F(b, n), F(n * c - b * b, n * n))
    N, m, q = (x['N'], x['m'], x['q'])
    alpha = x['target_seconds']
    assert x['orders'] == m * q and m == N * x['tau']
    A = {i: moment(x['arrival'][str(h)]) for i, (h, t) in enumerate(x['position'], 1)}
    S = {i: moment(x['service'][t]) for i, (h, t) in enumerate(x['position'], 1)}
    assert all((a > 0 and b > 0 for a, b in A.values())) and sum((u[0] for u in A.values())) == F(x['calibration']['fitted_span'])
    B = {j: list(range((j - 1) * q + 1, j * q + 1)) for j in range(1, m + 1)}
    T = {j: F(x['beta_m'], x['speed_mps'][j - 1]) for j in B}

    def sumrow(row, indices):
        return tuple((sum((row[i][c] for i in indices)) for c in [0, 1]))

    def rt(v):
        return math.sqrt(float(v))

    def mul(x, y):
        return x * y

    def add(*args):
        return sum(args)

    def div(x, y):
        return x / y

    def route(js):
        return mul(sum((T[j] for j in js)), rt(q + 1))

    def stop(js):
        return sumrow(S, [i for j in js for i in B[j]])
    C0 = add(sum((a for a, b in S.values())), route(B))
    R = div(C0, N * sum((a for a, b in A.values())))
    eps = F(*x['epsilon'])
    assert sorted(sum(x['J'], [])) == list(range(m))
    penalty = add(*[rt(stop([i + 1 for i in seq])[1]) for seq in x['J']])
    ga, gs, gk = [F(*x['gamma_' + c]) for c in 'ask']
    C = div(add(C0, mul(gs, penalty)), m * q)
    K = div(add(sum(sorted(x['opportunity_fen_hour'])[:N]), mul(rt(N), gk * x['sigma_fen_hour'])), 3600 * N)
    table = {}
    keys = set()

    def insert(label, ar, jobs, sign):
        am, av = sumrow(A, ar)
        sm, sv = stop(jobs)
        trips = sum((T[j] for j in jobs))
        keys.add((sign * am, av, sm, sv, trips))
        table[label] = (add(sign * am, mul(ga, rt(av))), add(sm, mul(gs, rt(sv)), route(jobs)))
    for j in range(1, m + 1):
        insert(f'G{j}', B[j][1:], [j], 1)
        for i in range(1, (j - 1) // N + 1):
            insert(f'F{j}_{i}', range((j - i * N) * q + 1, (j - 1) * q + 2), [j - h * N for h in range(i + 1)], -1)
    p = candidate['P']
    w = candidate['busy_fen_hour']
    assert 0 < p <= 1 and w >= 0 and (p * R <= 1 - eps + 1e-08)
    assert p * w * R / 3600 >= K - 1e-08
    for extra, base in table.values():
        assert extra / p + base <= alpha + 1e-06
    return p * w * C / 3600 + (1 - p) * x['third_party_fen']
