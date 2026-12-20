"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0540-REAL45-R3') != 'P0540-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value, optimum = check0540(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': True, 'optimality_passed': value == optimum, 'value': score}
from fractions import Fraction as Q

def close(a, b, tol=1e-07):
    a = float(a)
    b = float(b)
    assert math.isfinite(a) and math.isfinite(b) and (abs(a - b) <= tol), (a, b, tol)

def check0540(x, dec):
    dates = x['date_states']
    maxq = x['max_queries']
    fee = Q(str(x['query_cost']))
    states = dec['policy']
    assert len(states) == math.comb(maxq + 3, 3) and len(dates) == 31
    assert all((sum(d['query_weights']) == 1000 and min(d['query_weights']) > 0 for d in dates))
    obs = [d['query_weights'] for d in dates]
    costs = {k: [Q(d['flight_costs'][k]) for d in dates] for k in ('B6', 'DL')}
    vals = {}
    minimum = {}
    for i, j, k, action, cost in sorted(states, key=lambda a: -sum(a[:3])):
        assert all(type(a) is int for a in (i, j, k))
        assert min(i, j, k) >= 0 and (i, j, k) not in vals and (i + j + k <= maxq)
        w = [v[0] ** i * v[1] ** j * v[2] ** k for v in obs]
        M = sum(w)
        alternatives = {key: sum((c * u for c, u in zip(row, w))) / M for key, row in costs.items()}
        best = min(alternatives.values())
        if i + j + k < maxq:
            children = [(i + 1, j, k), (i, j + 1, k), (i, j, k + 1)]
            weights = [sum(r[y] * u for r, u in zip(obs, w)) for y in range(3)]
            def query_cost(table):
                return fee + sum(p * table[c] for p, c in zip(weights, children)) / (1000 * M)
            alternatives['query'] = query_cost(vals)
            best = min(best, query_cost(minimum))
        minimum[i, j, k] = best
        v = alternatives[action]
        assert type(cost) in (float, int, str)
        close(v, cost, 1e-11)
        vals[i, j, k] = v
    return vals[0, 0, 0], minimum[0, 0, 0]
