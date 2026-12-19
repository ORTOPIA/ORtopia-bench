"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0112-GIHP-M09-synchronized-routing') != 'P0112-GIHP-M09-synchronized-routing':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade112(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter
import itertools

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

def run(d, src, ignore_sync=False):
    nn = [x['id'] for x in d['network']['nodes']]
    N = set(nn)
    K = {q['id']: q for q in d['vehicles']}
    R = {q['id']: q for q in d['requests']}
    A = {(i, j) for i in N for j in N if i != j}
    T = d['network']['t_ij']
    C = d['network']['c_ij']
    M = d['parameters']['M']
    dm = d['parameters']['d_max']
    rows = Counter()
    domains = Counter()
    ranges = {'X': {(i, j, k) for i, j in A for k in K}, 'Y': {(i, j, k, r) for i, j in A for k in K for r in R}, 'TV': set(itertools.product(N, K)), 'TP': set(itertools.product(N, R)), 'U': set(itertools.product(N, K)), 'S': {(i, j, k) for i, j in A for k in K}, 'Z': {(i, j, k) for i, j in A for k in K}, 'F': {(r, i, k, l) for r in R for i in N for k in K for l in K if k != l}, 'V': set(itertools.product(K, R)), 'W': set(itertools.product(K, R))}
    vs = {k: {tuple(map(int, key.split(','))): q for key, q in vals.items()} for k, vals in src['nonzero_variables'].items()}
    assert set(vs) == set(ranges) and src['omitted_variable_value'] == 0

    def g(k, *a):
        return vs[k].get(a, 0)

    def check(name, test):
        assert test, name
        rows[name] += 1
    for k, ran in ranges.items():
        assert set(vs[k]) <= ran
        for a in ran:
            v = g(k, *a)
            assert isinstance(v, int) and v >= 0
            if k in ('X', 'Y', 'F', 'V'):
                assert v in (0, 1)
            if k in ('U', 'S'):
                assert v <= dm
            domains[k] += 1

    def inc(k, v, i, r=None):
        return sum((g(k, j, i, v, *(() if r is None else (r,))) for j in N if j != i))

    def out(k, v, i, r=None):
        return sum((g(k, i, j, v, *(() if r is None else (r,))) for j in N if j != i))
    for v, veh in K.items():
        a, b = (veh['O_k'], veh['D_k'])
        check('vehicle start', out('X', v, a) == 1)
        check('vehicle end', inc('X', v, b) == 1)
        for i in N - {a, b}:
            check('vehicle balance', inc('X', v, i) == out('X', v, i))
        check('empty at terminal', sum((inc('Y', v, b, r) for r in R)) == 0)
        check('origin time', g('TV', a, v) == 0)
        for i in N:
            check('visit time', g('TV', i, v) <= (inc('X', v, i) + out('X', v, i)) * M)
            check('dwell only at transfer', g('U', i, v) <= sum((g('F', r, i, k, v) + g('F', r, i, v, k) for r in R for k in K if k != v)) * M)
        for i, j in A:
            x, y = (g('X', i, j, v), g('X', j, i, v))
            ss = g('S', i, j, v)
            u = g('U', i, v)
            check('load', sum((q['q_r'] * g('Y', i, j, v, r) for r, q in R.items())) <= veh['u_k'] * x)
            check('Z symmetry', g('Z', i, j, v) == g('Z', j, i, v))
            for a, b in ((i, j), (j, i)):
                z = g('Z', a, b, v)
                ref = g('TV', a, v) + T[a][b] * g('X', a, b, v) + g('S', a, b, v)
                check('Z arc', z <= (x + y) * M)
                check('Z upper', z <= ref)
                check('Z lower', z >= ref - (1 - x - y) * M)
            check('S arc', ss <= x * M)
            check('S upper', ss <= u)
            check('S lower', ss >= u - (1 - x) * M)
    for r, q in R.items():
        a, b = (q['p_r'], q['d_r'])
        check('pickup flow', sum((out('Y', k, a, r) for k in K)) == 1)
        check('delivery flow', sum((inc('Y', k, b, r) for k in K)) == 1)
        for i in N - {a, b}:
            check('passenger balance', sum((out('Y', k, i, r) - inc('Y', k, i, r) for k in K)) == 0)
        for i, j in A:
            use = sum((g('Y', i, j, k, r) for k in K))
            check('single carrier per arc', use <= 1)
            check('passenger time', g('TP', i, r) + T[i][j] <= g('TP', j, r) + (1 - use) * M)
        check('pickup before delivery', g('TP', a, r) <= g('TP', b, r))
        check('pickup time', g('TP', a, r) == sum((g('W', k, r) for k in K)))
        for k in K:
            v = g('V', k, r)
            w = g('W', k, r)
            tv = g('TV', a, k)
            check('pickup vehicle', v == out('Y', k, a, r))
            check('W gated', w <= v * M)
            check('W upper', w <= tv)
            check('W lower', w >= tv - (1 - v) * M)
            for l in K.keys() - {k}:
                for i in N:
                    f = g('F', r, i, k, l)
                    a1 = inc('Y', k, i, r)
                    b1 = out('Y', l, i, r)
                    check('F AND lower', a1 + b1 <= f + 1)
                    check('F inbound', f <= a1)
                    check('F outbound', f <= b1)
                    if ignore_sync:
                        continue
                    check('first interval overlap', g('TV', i, k) - g('TV', i, l) - g('U', i, l) <= (1 - f) * M)
                    check('second interval overlap', g('TV', i, l) - g('TV', i, k) - g('U', i, k) <= (1 - f) * M)
    veh = sum((C[i][j] * g('X', i, j, k) for i, j in A for k in K))
    pas = sum((C[i][j] * q['q_r'] * g('Y', i, j, k, r) for i, j in A for k in K for r, q in R.items()))
    delay = sum((q['q_r'] * g('TP', q['p_r'], r) for r, q in R.items()))
    dwell = sum((g('U', i, k) for i in N for k in K))
    co = {'vehicle_metres': veh, 'passenger_pickup_seconds': delay, 'passenger_metres': pas, 'vehicle_dwell_seconds': dwell}
    actual_times = {str(k): g('TV', v['D_k'], k) for k, v in K.items()}
    return {'passed': True, 'objective': sum(co.values()), 'variables_by_family': dict(domains), 'variables': sum(domains.values()), 'explicit_rows_including_TeX_reverse_Z_repetitions': sum(rows.values()), 'unique_family_counts': dict(rows), 'terminal_at_seconds': actual_times}

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def grade112(x, d):
    X, Y, TV, TP, U, S, Z, H, V, W = [{} for _ in range(10)]
    K = range(len(x['vehicles']))
    N = range(len(x['network']['nodes']))
    y = d['vehicle_routes']
    T = x['network']['t_ij']
    if len(y) > len(K):
        for i, k, j in y:
            X[i, j, k] = 1
    else:
        for k, r in enumerate([y[str(k)] for k in K] if type(y) == dict else y):
            if type(r) == dict:
                r = by(r, 'route', 'nodes')
            for i, j in zip(r, r[1:]):
                X[i, j, k] = 1

    def ix(a, k):
        return a[str(k)] if isinstance(a, dict) else a[k]
    for k in K:
        if 'vehicle_node_times' in d:
            q = d['vehicle_node_times'][k]
            a = q['arrival_times_sec']
            b = q['dwell_times_sec']
        else:
            a = ix(by(d, 'vehicle_arrival_seconds', 'arrival_times_seconds', 'arrival_times', 'vehicle_arrival_times'), k)
            b = ix(by(d, 'vehicle_dwell_seconds', 'dwelling_seconds', 'dwell_times', 'vehicle_dwell_times'), k)
            if type(a) == dict:
                a = a.get('seconds_by_node', a)
                b = b.get('seconds_by_node', b)
        for i in N:
            TV[i, k] = integ(ix(a, i))
            U[i, k] = integ(ix(b, i))
    for i, j, k in X:
        S[i, j, k] = U[i, k]
        Z[i, j, k] = Z[j, i, k] = TV[j, k]
    for q in x['requests']:
        r = q['id']
        p = q['p_r']
        ps = d['passenger_arcs']
        a = next((v['passenger_arcs'] for v in ps if v['request_id'] == r)) if type(ps) == list else ps[str(r)]
        if isinstance(a, dict):
            a = a['arcs']
        for i, k, j in a:
            Y[i, j, k, r] = 1
            if i == p:
                V[k, r] = 1
                W[k, r] = TV[i, k]
                TP[p, r] = TV[i, k]
            for h, l, t in a:
                if t == i and l != k:
                    H[r, i, l, k] = 1
        for _ in N:
            for i, k, j in a:
                TP[j, r] = max(TP.get((j, r), 0), TP.get((i, r), 0) + T[i][j])
    if 'request_times' in d:
        for q in x['requests']:
            r = q['id']
            for i in N:
                TP[i, r] = integ(d['request_times'][str(r)][str(i)])
    src = {'omitted_variable_value': 0, 'nonzero_variables': {name: {','.join(map(str, ix)): v for ix, v in ar.items()} for name, ar in zip('X Y TV TP U S Z F V W'.split(), [X, Y, TV, TP, U, S, Z, H, V, W])}}
    return run(x, src)['objective']
