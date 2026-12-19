"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0071-REAL45-R3') != 'P0071-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = atc(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections

def atc(x, d):
    ft = {i: (p, t) for i, p, t in x['flights']}
    events = dict(d['event_times'])
    assert len(events) == len(d['event_times']) == len(ft) and events.keys() == ft.keys()
    by = collections.Counter()
    val = 0
    for i, (p, base) in ft.items():
        t = events[i]
        assert len(t) == len(base)
        delta = [u - v for u, v in zip(t, base)]
        assert all((type(a) is int for a in delta)) and t[-1] <= x['H'] and (t[0] >= 1)
        assert delta == sorted(delta) and 0 <= delta[0] <= delta[-1] <= x['recovery_minutes']
        by['D/' + p[0], t[0]] += 1
        by['A/' + p[-1], t[-1]] += 1
        for j in range(1, len(p) - 1):
            for u in range(t[j], t[j + 1]):
                by['S/' + p[j], u] += 1
        val += x['cost_ground_per_minute'] * delta[0] + x['cost_air_per_minute'] * (delta[-1] - delta[0])
    for a, b, k in x['connections']:
        assert events[a][-1] + k <= events[b][0]
    for (h, t), qty in by.items():
        assert qty <= x['capacity_by_utc_hour'][h][(t - 1) // 60 % 24]
    return val
