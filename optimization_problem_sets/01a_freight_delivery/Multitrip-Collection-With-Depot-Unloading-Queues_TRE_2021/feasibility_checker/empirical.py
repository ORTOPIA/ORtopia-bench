"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0094-REAL45-R3') != 'P0094-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    from decimal import Decimal
    model = json.loads(instance.read_bytes(), parse_float=Decimal)
    decisions = json.loads(solution.read_bytes(), parse_float=Decimal)['decisions']
    try:
        value = audit94(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter, defaultdict
from decimal import Decimal as D

def sequence(v, label, count=None):
    require(type(v) is list and (count is None or len(v) == count), label)
    return v

def require(test, label, *detail):
    if not test:
        raise ValueError(label + (' ' + repr(detail) if detail else ''))

def number(v, lo, hi, label):
    require(type(v) in (int, D) and lo <= v <= hi, label, v)
    return v

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def audit94(x, d):
    trips = sequence(d['trips'], 'Trip list')
    n, T, L = (len(x['grams']), x['T'], x['L'])
    P = (T + L - 1) // L
    slots, visits, vehicle = (Counter(), Counter(), defaultdict(list))
    events, mileage, maxload = ([], 0, 0)
    for idx, trip in enumerate(trips):
        k = integer(trip['vehicle'], 0, x['K'] - 1, 'Vehicle ID')
        u, v = sequence(trip['slots'], 'Unloading slots', 2)
        integer(u, 1, P, 'First slot')
        integer(v, u, P, 'Last slot')
        begin, finish = ((u - 1) * L, min(v * L, T))
        dep = number(trip['depart'], 0, T, 'Trip departure')
        back = number(trip['back'], dep, begin, 'Depot return before unload')
        stops = sequence(trip['stops'], 'Trip stops')
        require(len(stops) > 0, 'Empty trip', idx)
        times = sequence(trip['service_starts'], 'Customer service times', len(stops))
        for j, b in zip(stops, times):
            integer(j, 1, n, 'Customer ID')
            number(b, x['early'][j - 1], x['late'][j - 1], 'Customer start window')
        visits.update(stops)
        q = sum((x['grams'][j - 1] for j in stops))
        require(q <= x['Q'], 'Trip capacity', idx, q)
        maxload = max(maxload, q)
        require(q * L <= x['grams_per_slot'] * (finish - begin), 'Unloading duration', idx)
        slots.update(range(u, v + 1))
        vehicle[k].append((dep, finish, idx))
        events.extend([(dep, 1), (finish, -1)])
        path = [0] + stops + [0]
        times = [dep] + times + [back]
        for pos, (i, j) in enumerate(zip(path, path[1:])):
            elapsed = times[pos + 1] - times[pos]
            needed = x['road'][i][j] + (x['service'][i - 1] if i else 0)
            require(elapsed >= needed if j else elapsed == needed, 'Trip leg time', idx, i, j)
            mileage += x['d_m'][i][j]
    require(visits == Counter(range(1, n + 1)), 'Exact customer partition')
    require(max(slots.values()) <= x['C'], 'Simultaneous unloading')
    for k, spans in vehicle.items():
        ordered = sorted(spans)
        for prev, nxt in zip(ordered, ordered[1:]):
            require(prev[1] <= nxt[0], 'Overlapping vehicle trips', k, prev, nxt)
    active = peak = 0
    for t, delta in sorted(events):
        active += delta
        require(0 <= active <= x['K'], 'Simultaneous fleet occupation', t, active)
        peak = max(peak, active)
    require(active == 0, 'Unreleased vehicle')
    return mileage
