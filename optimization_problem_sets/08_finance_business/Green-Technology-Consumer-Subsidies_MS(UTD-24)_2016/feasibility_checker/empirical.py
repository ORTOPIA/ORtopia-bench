"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0473-R2-MASS-LINK') != 'P0473-R2-MASS-LINK':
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
from collections import defaultdict, Counter

def resp(r, row):
    c, b, m, a = row[-4:]
    lo = c
    hi = min(32300, r + c + (m - a) / b)
    for _ in range(43):
        p = (lo + hi) * 0.5
        if m + b * r - 2 * b * (p - c) - a * (c / p) ** 2 > 0:
            lo = p
        else:
            hi = p
    p = (lo + hi) * 0.5
    mu = m + b * (r + c - p)
    return (p, mu + a - 2 * a * c / p, mu - a * (c / p) ** 2)

def need(ok, why):
    if not ok:
        raise ValueError(why)

def arithmetic(d, v):
    X = v['rebate']
    Y = v['price']
    Q = v['quantity']
    tight = 0
    for i, j, k in d['edges']:
        need(abs(X[i] - X[j]) <= k + 1e-06, 'rebate linkage')
        tight += abs(X[i] - X[j]) > k - 0.001
    groups = defaultdict(list)
    nums = Counter()
    out = []
    capped = 0
    profit = 0
    for i, row in enumerate(d['markets']):
        p, q, s = resp(X[i], row)
        need(abs(Y[i] - p) <= 1e-05 and abs(Q[i] - q) <= 1e-08, 'not lower optimum ' + str(i))
        n = row[6]
        z = row[0] // 4
        groups[z].append(n * s)
        nums[z] += n
        out.append(X[i] * n * s)
        capped += int(p > 32299.99999)
        profit += n * (p * s - row[7] * q)
    for g, u in groups.items():
        need(math.fsum(u) >= d['period_floor'] * nums[g] - 1e-06, 'period sales')
    N = math.fsum((math.fsum(u) for u in groups.values()))
    need(N >= d['target'] - 1e-06, 'total sales')
    return (math.fsum(out), dict(tight_edges=tight, interior=len(X) - capped, capped=capped, sales=N, profit=profit))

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
