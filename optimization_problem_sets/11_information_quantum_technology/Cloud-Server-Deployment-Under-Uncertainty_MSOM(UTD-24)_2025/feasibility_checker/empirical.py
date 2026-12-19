"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0058-TOP500-cluster-portfolio-CVaR') != 'P0058-TOP500-cluster-portfolio-CVaR':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade58(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections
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

def _replay_math1(inp):
    sup = inp['inventory']
    markets = inp['orders']
    L = inp['sites']
    H = inp['throughput']
    future = inp['future']
    a = inp['first']
    B = sorted(set(markets) - {a})
    assert a == '51' and B == list(map(str, range(52, 59))) and (len(B) == 7) and (F(inp['alpha']) == F(1, 2))
    assert future == list(range(4, 12))

    def getvariables(t):
        key = t['id']
        return ({'z:' + key + ':' + l + ':' + j: (l, int(j)) for j in t['dock'] for l in t['sites']}, {'w:' + key + ':' + m: m for m in t['shipping']})

    def verify(obj, mode, compare=None):
        assert obj['mode'] == mode
        P = obj['primal']
        x = P['selected'].copy()
        assert all((type(v) == int and v > 0 for v in x.values()))
        new = {l: x.pop('x:' + l, 0) for l in L}
        for l in L:
            assert new[l] + L[l]['initial'] <= L[l]['limit'] and (not new[l] or mode != 'no_build')
        cost = {}
        cnt = {}
        stock = {}
        crew = {}
        early = collections.Counter()
        rej = {}
        late = {}
        for o in markets:
            cnt[o] = collections.Counter()
            stock[o] = collections.Counter()
            crew[o] = collections.Counter()
            cost[o] = 0
            rej[o] = []
            late[o] = 0
            for t in markets[o]:
                z, w = getvariables(t)
                alloc = [y for k, y in z.items() for _ in range(x.pop(k, 0))]
                bought = [y for k, y in w.items() for _ in range(x.pop(k, 0))]
                assert len(alloc) == len(bought) <= 1
                if not alloc:
                    cost[o] += t['reject']
                    rej[o].append(t['id'])
                    continue
                (l, j), = alloc
                m, = bought
                cost[o] += t['dock'][str(j)] + t['shipping'][m]
                cnt[o][l] += 1
                stock[o][m] += 1
                if j < 4:
                    assert o == a
                    early[l] += 1
                elif o == a:
                    late[o] += 1
                for ix, g in enumerate(H):
                    if l in g['sites']:
                        crew[o][ix, j] += 1
        assert not x
        rho = {l: v['initial'] + new[l] - cnt[a][l] for l, v in L.items()}
        sigma = {m: v - stock[a][m] for m, v in sup.items()}
        delta = {str(i): {str(j): g['per_week'] - crew[a][i, j] for j in future} for i, g in enumerate(H)}
        maxover = {'throughput': 0, 'supply': 0}
        for l in L:
            assert early[l] <= L[l]['initial'] and rho[l] >= 0
        for o in B:
            for l in L:
                assert cnt[o][l] <= rho[l]
            for m in sup:
                maxover['supply'] = max(maxover['supply'], stock[o][m] - sigma[m])
            for i, g in enumerate(H):
                for j in range(12):
                    maxover['throughput'] = max(maxover['throughput'], crew[o][i, j] + crew[a][i, j] - g['per_week'])
        assert not maxover['throughput'] or mode == 'no_shift'
        assert not maxover['supply'] or mode == 'no_stock'
        f = cost[a] + sum((L[l]['build'] * new[l] for l in L))
        q = {o: cost[o] for o in B}
        eta = sorted(q.values())[3]
        return f + eta + F(2 * sum((max(0, v - eta) for v in q.values())), 7)
    return locals()

def grade58(x, d):
    sel = {k: integ(v) for k, v in d['primal']['selected'].items() if abs(num(v)) > 1e-07}
    assert all((0 < v <= sum((q['limit'] for q in x['sites'].values())) for v in sel.values()))
    ns = _replay_math1(inp=x)
    return ns['verify']({'mode': 'full', 'primal': {'selected': sel}}, 'full')
