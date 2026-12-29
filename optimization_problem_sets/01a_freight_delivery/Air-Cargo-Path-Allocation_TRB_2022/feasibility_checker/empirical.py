"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0411-REAL45-R3') != 'P0411-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify411(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections

def verify411(x, d):
    orders = x['orders']
    paths = x['paths']
    cap = x['capacity']
    pen = x['unserved_penalty_usd']
    use = collections.Counter()
    shipped = collections.Counter()
    revenue = 0
    dest = []
    src = []
    when = []
    for p in paths:
        assert len(p) == len(set(p)) > 0 and set(p) <= cap.keys()
        src.append(p[0].split('.')[1])
        dest.append(p[-1].split('.')[2])
        when.append(int(p[-1].split('.')[0]))
    for i, j, q in d['shipped']:
        assert all((type(k) == int for k in (i, j, q))) and q > 0 and (0 <= i < len(orders)) and (0 <= j < len(paths))
        _, _, a, b, vol, price, t, h, f = orders[i]
        assert h >= 0 and f >= 0
        cost = int(x['cost_formula'].split(' = ')[1].split(' *')[0]) * len(paths[j]) + f * ((a != src[j]) + (b != dest[j])) + h * abs(t - when[j])
        revenue += q * (price - cost)
        shipped[i] += q
        use.update({e: q for e in paths[j]})
    assert all((use[k] <= lim for k, lim in cap.items()))
    assert all((shipped[i] <= o[4] for i, o in enumerate(orders)))
    value = revenue - pen * sum((o[4] - shipped[i] for i, o in enumerate(orders)))
    assert type(value) == int
    return value
