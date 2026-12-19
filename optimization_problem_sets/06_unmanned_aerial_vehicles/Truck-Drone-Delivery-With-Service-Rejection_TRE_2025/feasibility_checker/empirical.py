"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0145-REAL45-R3') != 'P0145-REAL45-R3':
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
        value = audit145(model, decisions)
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

def audit145(x, d):
    require(x['vehicles'] == [0], 'Expected single truck in P0145')
    src, sink, C = (x['origin'], x['destination'], x['customers'])
    E, F = (x['truck_time'], x['drone_time'])
    H, M = (x['horizon'], x['M'])
    nodes = [src] + C + [sink]
    n = len(nodes)
    require(nodes == list(range(n)), 'Node IDs')

    def param(field, i):
        return x[field][str(i)]
    route = sequence(d['route'], 'Truck path')
    require(integer(d['used'], 0, 1, 'Vehicle use') == 1, 'Expected used route')
    seq = sequence(d['times'], 'Truck times', len(route))
    for i, t in zip(route, seq):
        integer(i, src, sink, 'Truck node')
        number(t, 0, H, 'Truck time')
    require(route[0] == src and route[-1] == sink and (seq[0] == 0), 'Route endpoints')
    require(len(route) == len(set(route)), 'Repeated truck node')
    require(set(route[1:-1]).issubset(x['truck_accessible']), 'Truck access')
    order = {i: 0 for i in nodes}
    order.update({i: u for u, i in enumerate(route)})
    truck = dict.fromkeys(nodes, 0)
    truck.update(zip(route, seq))
    air = dict.fromkeys(C, 0)
    arcs = set(zip(route, route[1:]))
    incoming = Counter((j for i, j in arcs))
    outgoing = Counter((i for i, j in arcs))
    expected = dict.fromkeys(nodes, 0)
    expected.update({src: 1, sink: -1})
    require(all((outgoing[i] - incoming[i] == expected[i] for i in nodes)), 'Truck flow')
    require(set(d['waiting']) == {str(j) for j in route[1:]}, 'Waiting time IDs')
    for i, j in arcs:
        wait = number(d['waiting'][str(j)], 0, H, 'Truck waiting')
        require(truck[j] == truck[i] + E[i][j] + wait, 'Travel time and wait mismatch', i, j)
    for i in nodes[:-1]:
        for j in nodes[1:]:
            if i == j:
                continue
            off = int((i, j) not in arcs)
            require(truck[j] >= truck[i] + E[i][j] - M * off, 'Truck arc allowance', i, j)
            require(order[j] >= order[i] + 1 - n * off, 'Truck arc order', i, j)
    flights, launched, recovered = (set(), Counter(), Counter())
    airborne, deliveries = (Counter(), Counter())
    for f in sequence(d['flights'], 'Drone flights'):
        i = integer(f['launch'], src, sink - 1, 'Drone launch node')
        j = integer(f['customer'], src + 1, sink - 1, 'Drone customer')
        k = integer(f['recover'], src + 1, sink, 'Drone recovery node')
        require(i in route and k in route, 'Drone launch/recovery off route', i, k)
        require(order[i] < order[k], 'Drone event order', i, k)
        require((i, j, k) not in flights, 'Repeated flight')
        flights.add((i, j, k))
        launched[i] += 1
        recovered[k] += 1
        deliveries[j] += 1
        airborne.update(range(order[i], order[k]))
        air[j] = number(f['delivery_time'], 0, H, 'Drone service time')
    require(max(launched.values(), default=0) <= 1 and max(recovered.values(), default=0) <= 1, 'Concurrent launch or recovery')
    require(max(airborne.values(), default=0) <= 1, 'Overlapping flights')
    carried = {(i, j) for i, j in arcs if not airborne[order[i]]}
    drone_out = Counter((i for i, j in carried)) + launched
    drone_in = Counter((j for i, j in carried)) + recovered
    require(all((drone_out[i] - drone_in[i] == expected[i] for i in nodes)), 'Drone flow')
    rejected = sequence(d['rejected'], 'Rejected customers')
    for i in rejected:
        integer(i, src + 1, sink - 1, 'Rejected customer')
    require(Counter(route[1:-1]) + deliveries + Counter(rejected) == Counter(C), 'Missing or duplicate customer')
    count = used = seconds = 0
    for j in x['drone_eligible']:
        if param('demand', j) > x['drone_capacity']:
            continue
        for i in nodes[:-1]:
            if i == j or F[i][j] > x['endurance']:
                continue
            for k in nodes[1:]:
                if k in (i, j) or F[i][j] + F[j][k] > x['endurance']:
                    continue
                count += 1
                off = int((i, j, k) not in flights)
                require(air[j] >= truck[i] + F[i][j] - M * off, 'Outbound flight time', i, j, k)
                require(truck[k] >= air[j] + F[j][k] - M * off, 'Recovery time', i, j, k)
                require(order[k] >= order[i] + 1 - n * off, 'Flight order', i, j, k)
                if not off:
                    used += 1
                    seconds += F[i][j] + F[j][k]
    require(used == len(flights), 'Ineligible flight or payload/endurance violation')
    for i in C:
        require(truck[i] <= H * incoming[i] and air[i] <= H * deliveries[i], 'Inactive service time', i)
    load = sum((param('demand', j) * (incoming[j] + deliveries[j]) for j in C))
    require(number(d['load'], 0, x['truck_capacity'], 'Truck load') == load, 'Load mismatch')
    late = {j: max(0, truck[j] - param('deadline', j), air[j] - param('deadline', j)) for j in C}
    costs = dict(road=x['truck_cost'] * sum((E[i][j] for i, j in arcs)), air=x['drone_cost'] * seconds, late=sum((param('alpha', j) * late[j] for j in C)), refusal=sum((param('beta', j) for j in rejected)))
    return sum(costs.values())
