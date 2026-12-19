"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0278-ICAPS3000-1-FULL-FIRST-DISPATCH') != 'P0278-ICAPS3000-1-FULL-FIRST-DISPATCH':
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
from collections import defaultdict

def verify(case, sol):
    Fraction = F
    orders = case['orders']
    fleet = case['vehicles']
    e = case['epoch']
    d = case['distances_metres']
    s = case['travel_seconds']
    docks = case['docks']
    for tour in sol['used']:
        assert type(tour['vehicle']) == int and 0 <= tour['vehicle'] < len(fleet)
        assert tour['line'] == [i for v in tour['visits'] for i in v['events']]
        assert all((type(i) is int and 0 < abs(i) <= len(orders) for i in tour['line']))
        assert all((type(v['site']) is int and 0 <= v['site'] < len(s) and (type(v['start']) is int) for v in tour['visits']))
    dist = 0
    late = 0
    occupied = defaultdict(list)
    used = set()
    completed = set()
    peak_load = 0
    for tour in sol['used']:
        v = tour['vehicle']
        assert v not in used
        used.add(v)
        loc = fleet[v]['start']
        end = e
        stack = []
        picked = set()
        for j, stop in enumerate(tour['visits']):
            site, t = (stop['site'], stop['start'])
            assert t >= end + s[loc][site]
            dist += d[loc][site]
            loc = site
            end = t + case['setup']
            delivered = []
            for event in stop['events']:
                i = abs(event) - 1
                x = orders[i]
                if event > 0:
                    assert i not in picked | completed and t >= max(x['release'], e) and (site == x['pickup'])
                    picked.add(i)
                    stack.append(i)
                    end += x['load']
                else:
                    assert stack.pop() == i and site == x['delivery']
                    completed.add(i)
                    delivered.append(i)
                    end += x['unload']
                load = sum((orders[z]['quarters'] for z in stack))
                assert load <= fleet[v]['capacity_quarters']
                peak_load = max(peak_load, load)
            late += sum((max(0, end - orders[i]['due']) for i in delivered))
            occupied[site].extend([(t, 1), (end, -1)])
        assert not stack
    peaks = {}
    for site, events in occupied.items():
        on = mx = 0
        for t, delta in sorted(events):
            on += delta
            mx = max(mx, on)
            assert on <= docks[site]
        assert on == 0
        peaks[site] = mx
    assert completed == set(range(len(orders)))
    cost = Fraction(dist, 1000 * len(fleet)) + Fraction(late * case['lateness_per_hour'], 3600)
    return cost
