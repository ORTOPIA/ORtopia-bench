"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0039-R2-ACT-RINGS') != 'P0039-R2-ACT-RINGS':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def need(ok, why):
    if not ok:
        raise ValueError(why)

def arithmetic(d, v):
    n = v['scale']
    a = v['arc']
    s = v['speed']
    Y = []
    B = []
    terms = []
    W = 0
    op = [[0, 0] for _ in range(7)]
    for i, (_, _, _, w, j) in enumerate(d['points']):
        b = n[i] * a[i] / math.pi
        y = n[i] * math.sqrt(a[i] * s[i]) / math.pi
        need(b <= 1 + 3e-06, 'circle')
        B.append(b)
        Y.append(y)
        op[j][0] += w * n[i]
        op[j][1] += w * y
        A, E, K = d['profiles'][i]
        terms.append(w * (A * y - E * n[i] * math.sqrt(a[i] ** 3 * s[i] ** 5) / math.pi ** 4 - K * n[i] ** 2))
        W += w
    tight = 0
    par = 0
    for i, j, g in d['gates']:
        need(B[i] + B[j] <= g + 3e-06, 'shared airspace')
        need(abs(Y[i] - Y[j]) <= 0.018003, 'throughput fairness')
        tight += B[i] + B[j] >= g - 1e-05
        par += abs(Y[i] - Y[j]) >= 0.01799
    for pair, lim in zip(op, d['budgets']):
        for x, u in zip(pair, lim):
            need(x <= u + 1e-05, 'area budget')
    return (math.fsum(terms) / W, dict(tight_airspace=tight, tight_neighbor=par, zonal_utilization=[[x / u for x, u in zip(pair, lim)] for pair, lim in zip(op, d['budgets'])]))

def _candidate_score(d, v):
    need(type(v) is dict and set(v) == set(d['fields']), 'Wrong decisions')
    for key, count in d['fields'].items():
        values = v[key]
        need(type(values) is list and len(values) == count, 'length ' + key)
        rule = d['domain'].get(key, [0, 1000000000.0])
        for t in values:
            need(type(t) in (int, float) and (len(rule) < 3 or type(t) == int), 'type ' + key)
            need(rule[0] <= t <= rule[1] and math.isfinite(t), 'domain ' + key)
    return arithmetic(d, v)[0]
