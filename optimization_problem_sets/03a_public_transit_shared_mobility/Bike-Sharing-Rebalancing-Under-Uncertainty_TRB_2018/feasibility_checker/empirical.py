"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0068-REAL45-R3') != 'P0068-REAL45-R3':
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
        value = audit68(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter
from decimal import Decimal as D
from fractions import Fraction as F
from itertools import combinations
from math import ceil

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

def dec(v):
    if isinstance(v, F):
        return D(v.numerator) / v.denominator
    return D(v)

def audit68(x, d):
    dep = x['depot_vertex']
    stations = [i for i in x['vertices'] if i != dep]
    n = len(stations)
    routes = sequence(d['routes'], 'Route collection')
    total = 0
    arcs = set()
    for route in routes:
        require(len(sequence(route, 'Route')) > 0, 'Empty tour')
        for i in route:
            integer(i, 1, n, 'Station ID')
        for i, j in zip([dep] + route, route + [dep]):
            require(i != j and (i, j) not in arcs, 'Self-loop or repeated arc')
            total += x['directed_distances_m'][i][j]
            arcs.add((i, j))
    require(Counter((i for i, j in arcs if i != dep)) == Counter(stations) and Counter((j for i, j in arcs if j != dep)) == Counter(stations), 'Station visits')
    cuts = 0
    for l in range(2, n + 1):
        for membership in combinations(stations, l):
            S = set(membership)
            require(sum((i in S and j in S for i, j in arcs)) < l, 'Station subtour', membership)
            cuts += 1
    cap, delta = (x['vehicle_capacity_bikes'], F(x['delta']))
    requests, prob = (x['scenario_station_requests'], x['probability_numerators'])
    scale = x['probability_denominator']
    require(sum(prob) == scale and len(prob) == len(requests), 'Probability mass')
    flows = sequence(d['flows'], 'Scenario flows', len(requests))
    devs = sequence(d['deviations'], 'Scenario deviations', len(requests))
    penalty = F(0)
    peak = 0
    for w, req in enumerate(requests):
        net = Counter()
        for route, loads in zip(routes, sequence(flows[w], 'Route flows', len(routes))):
            sequence(loads, 'Arc loads', len(route) + 1)
            for i, j, f in zip([dep] + route, route + [dep], loads):
                number(f, 0, cap, 'Bicycle vehicle load')
                net[i] += f
                net[j] -= f
                peak = max(peak, f)
        for j, pair in enumerate(sequence(devs[w], 'Station adjustments', n)):
            plus, minus = sequence(pair, 'Two deviations', 2)
            slots = x['station_capacities'][j]
            initial = x['station_targets'][j]
            tol = ceil(delta * slots)
            number(plus, 0, min(tol, initial), 'Collection excess')
            number(minus, 0, min(tol, slots - initial), 'Collection shortfall')
            require(net[j + 1] == req[j] + plus - minus, 'Net flow sign or quantity', w, j + 1)
            penalty += F(plus + minus) * prob[w] / scale
    extra = F(x['epsilon']) * x['c_min_m'] * penalty
    return dec(total + extra)
