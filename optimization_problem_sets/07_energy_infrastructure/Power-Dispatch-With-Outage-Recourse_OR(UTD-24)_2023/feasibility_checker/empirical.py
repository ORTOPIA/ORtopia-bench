"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0210-R2-TX-SECURITY') != 'P0210-R2-TX-SECURITY':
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
    n = len(d['pv'])
    m = len(d['battery'])
    T = 3
    eps = 2e-06
    p = v['pv']
    b = v['battery']
    s = v['shortage']
    a = v['post']
    for t in range(T):
        need(abs(math.fsum(p[t * n:t * n + n] + b[t * m:t * m + m]) - d['load'][t]) <= eps, 'base balance')
        for i, x in enumerate(d['pv_cap']):
            need(p[t * n + i] <= x * d['solar'][t] + eps, 'solar')
    response_tight = 0
    down = 0
    binding = 0
    for i in range(-1, n):
        B = b if i < 0 else a[i * T * m:(i + 1) * T * m]
        for j, c in enumerate(d['battery_cap']):
            path = B[j::m]
            need(max(path) <= c + eps, 'power limit')
            need(max((abs(a1 - b1) for a1, b1 in zip(path, path[1:]))) <= d['ramp'][j] + eps, 'ramp')
            need(math.fsum(path) / 3 <= d['energy'][j] + eps, 'energy')
            binding += int(abs(math.fsum(path) / 3 - d['energy'][j]) < 1e-05)
        if i < 0:
            continue
        for t in range(T):
            delta = [x - y for x, y in zip(B[t * m:(t + 1) * m], b[t * m:(t + 1) * m])]
            for q, cap in zip(delta, d['response'][i]):
                need(abs(q) <= cap + eps, 'fast response')
                response_tight += int(abs(abs(q) - cap) < 1e-05)
                down += int(q < -1e-05)
            need(abs(math.fsum(delta) + s[i * T + t] - p[t * n + i]) <= eps, 'post balance')
    val = (math.fsum((x * x for x in p + b)) + 400 * math.fsum(b) + math.fsum((10 * x * x + 600 * x for x in s)) / n) / 120000
    return (val, dict(response_tight=response_tight, negative_moves=down, binding_energy=binding, positive_shortages=sum((x > 1e-06 for x in s))))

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
