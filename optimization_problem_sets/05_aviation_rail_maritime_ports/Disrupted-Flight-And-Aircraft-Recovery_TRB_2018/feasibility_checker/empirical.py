"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I012') != 'I012':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Flight coverage, service continuity, and tail constraints', 'optimality_checked': False, 'value': score}

def verify(d, s):
    legs = d['legs']
    fleet = d['tails']
    p = d['parameters']
    assert s['all_other_route_variables'] == 0 and (not d['closed_airports'])
    assert len(s['routes']) == len(fleet)
    visited = set(s['cancelled'])
    assert len(visited) == len(s['cancelled']) and all((type(i) is int and 0 <= i < len(legs) for i in visited))
    cost = sum((d['original_parameters']['weightCancelMaintenance'] if legs[i]['maintenance'] else p['weightCancelFlight'] for i in visited))
    for a, (tail, path) in enumerate(zip(fleet, s['routes'])):
        stop = tail['origin']
        clock = tail['start']
        prior = None
        for i, t, end in path:
            assert all((type(q) is int for q in (i, t, end))) and 0 <= i < len(legs) and (i not in visited)
            leg = legs[i]
            assert stop == leg['origin'] and clock <= t and (end - t == leg['end'] - leg['start'])
            if prior is not None:
                assert i in d['successors'][prior]
                if not leg['maintenance'] and (not legs[prior]['maintenance']):
                    assert t >= clock + p['turn']
            lag = t - leg['start']
            if leg['maintenance']:
                assert a == leg['tail'] and lag == 0
            else:
                assert 0 <= lag <= p['max_delay']
                cost += lag * p['weightFlightDelay'] + (a != leg['tail']) * p['weightFlightSwap']
            visited.add(i)
            prior = i
            clock = end
            stop = leg['dest']
        assert clock <= tail['end'] and stop == tail['dest']
    assert len(visited) == len(legs)
    return cost
