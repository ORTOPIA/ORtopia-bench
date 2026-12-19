"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0190-CityArtery-Intersection') != 'P0190-CityArtery-Intersection':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0190(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections
from fractions import Fraction as F

class Invalid(Exception):
    pass

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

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

def between(v, l, h, msg='range', eps=1e-06):
    ck(num(l) - eps <= num(v) <= num(h) + eps, msg)

def _replay_math1(D, P, L, N):
    I = range(N)
    ep = D['elapsed']
    M = P['M']
    H = F(9, 5)
    ff = []
    vobs = []
    opts = []
    gaps = collections.defaultdict(list)
    W = F(167, 10)
    for a, v in enumerate(L):
        i, j = (v['i'], v['j'])
        s = F(v['v'], 100)
        z = F(v['D'], 100)
        if 10 * z >= 2 * W ** 2 - s ** 2 - 81:
            dt = z / W + ((W - s) ** 2 + (W - 9) ** 2) / (10 * W)
        elif v['cav']:
            dt = z / 8
        else:
            dt = z / max(7, s)
        ff.append(z / W)
        vobs.append(max(dt, z / W))
        valid = []
        for u in [1, 2, 3, 4]:
            if abs(u - j) > 1:
                continue
            if u != j:
                lane = [b for b in L if b['i'] == i and b['j'] == u]
                fwd = [b for b in lane if b['D'] < v['D']]
                aft = [b for b in lane if b['D'] > v['D']]
                gaps[i, u, len(fwd)].append(a)
                if z <= 28:
                    continue
            if v['cav']:
                dist = lambda k: min((abs(k - x) for x in v['target']))
                if u != j:
                    if s < 3 or (dist(u) > 0 and dist(u) >= dist(j)):
                        continue
                    out = []
                    for near, sign in [(fwd, 1), (aft, -1)]:
                        if not near:
                            continue
                        b = min(near, key=lambda q: abs(v['D'] - q['D']))
                        dv = F(b['v'], 100)
                        out.append(F(abs(b['D'] - v['D']), 100) - 8 >= max(H * s, sign * (s * s - dv * dv) / 10))
                    if not all(out):
                        continue
            elif u != j + (int(v['lat'] >= 20 and v['vl'] > 0) - int(v['lat'] <= -20 and v['vl'] < 0)):
                continue
            valid.append(u)
        assert valid and (not v['cav'] or j in v['target'] or valid == [j])
        opts.append(valid)
    assert all((len({D['signal'][v['i']][u - 1] for u in opts[a]}) == 1 for a, v in enumerate(L)))
    phase = [D['signal'][x['i']][opts[a][0] - 1] for a, x in enumerate(L)]
    assert set(phase) == set(range(1, 9))

    def phase1(p):
        return p in (1, 5)
    force = [x['red_entry'] and x['D'] <= 1200 for x in L]

    def possible(J, variant):
        if variant == 'stay' and any((j != v['j'] and v['cav'] for j, v in zip(J, L))):
            return False
        return variant == 'relax_gap' or all((sum((J[a] == j for a in ids)) <= 1 for (_, j, _), ids in gaps.items()))
    return locals()

def g0190(x, d):
    a = d.get('original', d)
    q = a.get('plan', a)
    U = num(a['units'])
    ck(U > 0, 'time units')
    L = x['vehicles']
    N = len(L)
    z = _replay_math1(D=x, P=x['params'], L=L, N=N)
    parse = lambda k: [num(v) / U for v in q[k]]
    J = list(map(integer, q['lane']))
    A = list(map(integer, q['alpha']))
    T = parse('t')
    B = [int(z['phase'][i] not in (1, 5)) for i in range(N)]
    ck(len(J) == len(A) == len(T) == N and set(A) <= {0, 1}, 'vehicle coverage')
    ck(all((j in z['opts'][i] for i, j in enumerate(J))) and z['possible'](J, 'original'), 'unsafe lane choice')
    if 'beta' in q:
        ck(list(map(integer, q['beta'])) == B, 'phase indicator')
    C = num(q['cycle']) / U
    th = [None] + parse('theta')
    ck(len(th) == 9, 'phases')
    eq(sum(th[1:5]), C)
    eq(sum(th[5:]), C)
    eq(th[1] + th[2], th[5] + th[6])
    eq(th[3] + th[4], th[7] + th[8])
    for v in th[1:]:
        between(v, 6, 100)
    G = [0] * 9
    R = [0] * 9
    for k in [1, 5]:
        G[k] = th[k] - 4 - x['elapsed']
        for b in range(k + 1, k + 4):
            R[b] = G[k] + 4 + sum(th[k + 1:b])
    ck(min(G + R) >= -1e-06 and len(q['red']) == 8, 'red/green phases')
    for v, w in zip(R[1:], parse('red')):
        eq(v, w, 'red times')
    cost = 0
    M = z['M']
    for i, v in enumerate(L):
        t = T[i]
        u = J[i]
        p = z['phase'][i]
        lead = [b for b, r in enumerate(L) if r['i'] == v['i'] and r['D'] < v['D'] and (J[b] == u)]
        dis = 1.8 * sum((1 - A[b] if p in (1, 5) else B[b] for b in lead))
        ck(all((t >= T[b] + 1.8 - 1e-06 for b in lead)) and t >= z['vobs'][i] - 1e-06 and (not z['force'][i] or A[i]), 'release or headway')
        if p in (1, 5):
            between(t - G[p], -M * A[i], M * (1 - A[i]), 'green bound')
            between(G[p] + 4 + C - th[p] + dis - t, -M * (1 - A[i]), M * A[i], 'discharge bound')
        else:
            between(R[p] + th[p] - t, 0, M, 'green interval')
            ck(t >= R[p] + dis - 1e-06, 'discharge')
        cost += t - z['ff'][i] + abs(u - v['j'])
    return cost
