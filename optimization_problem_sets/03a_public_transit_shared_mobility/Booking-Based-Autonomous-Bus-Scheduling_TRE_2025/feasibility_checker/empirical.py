"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0110-REAL45-R3') != 'P0110-REAL45-R3':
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
        value = audit110(model, decisions)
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
EPS = D('1e-8')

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

def close(a, b, tag, *extra):
    require(type(a) in (int, D) and abs(a - b) <= EPS, tag, a, b, *extra)

def audit110(x, d):
    data, route, op, params = (x[key] for key in ('completed_operating_data', 'route_parameters', 'operational_parameters', 'optimization_model_parameters'))
    n = op['total_number_of_trips_n']
    fleet = params['vehicle_parameters']['initial_fleet_size']
    cap = op['vehicle_load_capacity_threshold_pax']
    h = params['initial_timetable']['planned_headway_peak_min']
    horizon, start = (data['operation_duration_min'], data['planning_start_absolute_min'])
    legs = list(range(route['number_of_stops']))
    visits = legs + legs[::-1]
    people = {p['id']: p for p in data['passengers']}
    require(len(people) == len(data['passengers']), 'Nonunique passenger IDs')
    require(all((p['origin'] < p['destination'] for p in people.values())), 'Expected outbound records')
    trips = sequence(d['trips'], 'Timetable', n)
    tail, board, alight = ({}, set(), set())
    wait, deviations, maxload, links = (0, 0, 0, 0)
    prev = None
    for i, tr in enumerate(trips):
        require(integer(tr['trip'], 0, n - 1, 'Trip ID') == i, 'Trip order')
        k = integer(tr['vehicle'], 0, fleet - 1, 'Vehicle ID')
        dep = integer(tr['departure'], -start, horizon, 'Integer departure')
        if prev is not None:
            deviations += abs(dep - trips[i - 1]['departure'] - h)
        require(tail.get(k) == tr['predecessor'], 'Vehicle chain', i, k)
        if k in tail:
            before = trips[tail[k]]['stops'][-1]
            waitprev = dep - before['arrival']
            require(op['minimum_layover_time_min'] - EPS <= waitprev <= op['maximum_layover_time_min'] + EPS and dep >= before['departure'] - EPS, 'Connection layover or overlap', i, k)
            links += 1
        tail[k] = i
        aboard = set()
        rows = sequence(tr['stops'], 'Trip visits', len(visits))
        for j, (node, r) in enumerate(zip(visits, rows)):
            require((r['visit'], r['stop']) == (j, node), 'Stop index', i, j)
            a = number(r['arrival'], -start - EPS, horizon + EPS, 'Arrival')
            t = number(r['departure'], a, horizon + EPS, 'Departure')
            if j:
                prev_node = visits[j - 1]
                travel = data['terminal_turnaround_min'] if node == prev_node else route['stops'][min(prev_node, node)]['running_time_to_next_min']
                close(a, rows[j - 1]['departure'] + travel, 'Road time', i, j)
            else:
                close(t, dep, 'Initial departure')
            if prev:
                require(a >= prev[j]['departure'] + h - EPS, 'Visit separation', i, j)
            off = {z for z in aboard if people[z]['destination'] == node}
            require(Counter(r['alighting']) == Counter(off), 'Destination alighting', i, j)
            aboard -= off
            alight.update(off)
            queue = [z for z, p in people.items() if z not in board and j == p['origin'] and (p['arrival_min'] <= t + EPS)]
            queue.sort(key=lambda z: (not people[z]['booked'], people[z]['arrival_min'], z))
            offer = queue[:cap - len(aboard)]
            require(offer == r['boarding'], 'Departure-dependent passenger priority', i, j)
            aboard.update(offer)
            board.update(offer)
            wait += sum((t - people[z]['arrival_min'] for z in offer))
            maxload = max(maxload, len(aboard))
            require((r['n_boarding'], r['n_alighting'], r['load']) == (len(offer), len(off), len(aboard)) and len(aboard) <= cap, 'Passenger counts', i, j)
            dw = route['stops'][node]['dwell_time_min'] + max(D(op['boarding_time_per_passenger_s']) * len(offer), D(op['alighting_time_per_passenger_s']) * len(off)) / 60
            close(r['dwell'], dw, 'Door dwell', i, j)
            close(a + dw, t, 'Station time balance', i, j)
        require(not aboard, 'Nonempty trip finish', i)
        prev = rows
    require(board == set(people) == alight, 'Passenger service completeness')
    w, (n1, n2, n3) = (params['objective_weights'], data['objective_normalization'])
    val = D(w['w1']) * wait / n1 + D(w['w2']) * deviations / n2 - D(w['w3']) * links / n3
    return val
