"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0024-Syria-five-market-grain-quality-2020' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0024-Syria-five-market-grain-quality-2020') != 'P0024-Syria-five-market-grain-quality-2020':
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

def verify(x, submission):

    def convert(v):
        if type(v) == list:
            return list(map(convert, v))
        if type(v) == dict:
            return {k: convert(t) for k, t in v.items()}
        return F(str(v)) if type(v) in (int, float) else v
    i = convert(x)
    v = convert(submission)
    Q = F
    assert v['food_order'] == i['foods'] and [(r['from'], r['to']) for r in v['edge_order']] == [(r['from'], r['to']) for r in i['edges']]
    net = v['network_intermediate']
    v.update(binary=net['active_indicator'], pre=net['raw_responses'], activation=net['activations'], solver_score=v['palatability_score'])
    assert set(v['basket_g']) == set(i['foods'])
    assert len(v['binary']) == len(v['pre']) == len(v['activation']) == len(i['network']['weights'])
    ks = i['foods']
    es = i['edges']
    xs = v['basket_g']
    fl = v['flows_t']
    tolerance = Q(1, 1000000)
    assert len(fl) == len(es) and all((len(f) == len(ks) for f in fl))
    eqs = []
    K = len(ks)
    eidx = lambda e, k: K + e * K + k
    arr = [xs[k] for k in ks] + sum(fl, [])
    cost = [Q(0)] * K + [e['cost'] + i['procurement_price'].get(e['from'], {}).get(k, 0) for e in es for k in ks]
    lo = [i['food_min_g'][k] for k in ks] + [Q(0)] * (len(es) * K)
    hi = [i['food_max_g'][k] for k in ks] + [e['cap'] for e in es for k in ks]
    assert all((l - tolerance <= x <= u + tolerance for x, l, u in zip(arr, lo, hi)))
    bound = Q(0)
    red = cost[:]
    n = 0
    max_violation = Q(0)
    native_rows = []

    def row(coeff, l, u):
        nonlocal n, max_violation
        native_rows.append((coeff, l, u))
        val = sum((a * arr[j] for j, a in coeff))
        violation = max(Q(0), l - val if l is not None else Q(0), val - u if u is not None else Q(0))
        max_violation = max(max_violation, violation)
        assert violation <= tolerance, (n, float(violation))
        n += 1
    for r in i['transshipment']:
        for j, k in enumerate(ks):
            row([(eidx(m, j), Q((e['to'] == r) - (e['from'] == r))) for m, e in enumerate(es) if r in (e['from'], e['to'])], 0, 0)
    for r, people in i['demand'].items():
        for j in range(K):
            row([(j, -people * i['days'] / i['gamma_g_per_t'])] + [(eidx(m, j), 1) for m, e in enumerate(es) if e['to'] == r], 0, 0)
    for nu, minimum in i['requirement_per_day'].items():
        row([(j, i['nutrition_per_g'][k][nu]) for j, k in enumerate(ks)], minimum, None)
    for k, value in i['fixed_g'].items():
        row([(ks.index(k), 1)], value, value)
    for s in i['sources']:
        for j, k in enumerate(ks):
            row([(eidx(m, j), 1) for m, e in enumerate(es) if e['from'] == s], None, i['procurement_cap_t'][s][k])
    for m, e in enumerate(es):
        row([(eidx(m, j), 1) for j in range(K)], None, e['cap'])
    for d in i['groups'].values():
        c = [(ks.index(k), 1) for k in d['foods']]
        row(c, d['min'], None)
        row(c, None, d['max'])
    net = i['network']
    a = []
    for t, w in enumerate(net['weights']):
        z = net['bias'][t] + sum((co * xs[k] for co, k in zip(w, ks)))
        delta = v['binary'][t]
        act = v['activation'][t]
        pre = v['pre'][t]
        assert min(abs(delta), abs(1 - delta)) <= tolerance
        assert abs(pre - z) < tolerance and abs(act - max(0, z)) < tolerance
        zlo = net['bias'][t] + sum((min(co * l, co * u) for co, l, u in zip(w, lo[:K], hi[:K])))
        zhi = net['bias'][t] + sum((max(co * l, co * u) for co, l, u in zip(w, lo[:K], hi[:K])))
        assert net['pre_lo'][t] <= zlo <= zhi <= net['pre_hi'][t]
        assert act <= pre - net['pre_lo'][t] * (1 - delta) + tolerance and act <= net['pre_hi'][t] * delta + tolerance
        a.append(max(0, z))
    score = net['output_bias'] + sum((x * y for x, y in zip(net['output_weights'], a)))
    assert score >= i['minimum_score'] - tolerance and abs(score - v['solver_score']) < tolerance
    obj = sum((c * x for c, x in zip(cost, arr)))
    for j, food in enumerate(ks):
        for origin in i['sources']:
            bought = sum((m[j] for m, e in zip(v['flows_t'], es) if e['from'] == origin))
            assert abs(v['procurement_t'][origin][food] - bought) <= tolerance
    return obj
