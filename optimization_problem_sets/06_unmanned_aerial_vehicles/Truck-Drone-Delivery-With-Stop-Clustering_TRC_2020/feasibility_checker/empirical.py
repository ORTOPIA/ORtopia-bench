"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0085-REAL45-R3' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0085-REAL45-R3') != 'P0085-REAL45-R3':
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
        value = audit85(model, decisions)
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

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def audit85(x, d):
    loc = x['locations']
    n, K = (len(loc), x['K'])
    require([r['id'] for r in loc] == list(range(n)), 'Location ID order')
    g = integer(d['drone_count'], 0, x['G'], 'Drone count')
    a = sequence(d['assigned_focal_point'], 'Assignment length', n)
    u = [0] + sequence(d['nondepot_order'], 'Order length', n - 1)
    t = sequence(d['truck_tour'], 'Truck tour')
    require(3 <= len(t) <= K + 1 and t[0] == t[-1] == 0, 'Closed depot tour / stop count')
    for i in a + t:
        integer(i, 0, n - 1, 'Location ID')
    for v in u[1:]:
        integer(v, 1, K - 1, 'Nondepot order')
    selected = {i for i in range(n) if a[i] == i}
    require(0 in selected and set(a) == selected, 'Depot and self-assignments')
    require(Counter(t[1:]) == Counter(t[:-1]) == Counter(selected), 'In/out degrees')
    require(max(Counter(a).values()) <= g + 1, 'Drone occupancy')
    arcs = set(zip(t, t[1:]))
    require(all((i != j for i, j in arcs)), 'Truck self-loop')
    for i in range(1, n):
        for j in range(1, n):
            if i != j:
                lhs = u[i] - u[j] + (K - 1) * ((i, j) in arcs) + (K - 3) * ((j, i) in arcs)
                require(lhs <= K - 2, 'Directed lifting inequality', i, j, lhs)

    def legs(i, j):
        return [abs(loc[i][s] - loc[j][s]) * x['coordinate_unit_m'] for s in ('east_100m', 'north_100m')]
    mile = D(x['metres_per_mile'])
    flight_m = D(0)
    for i, j in enumerate(a):
        mass, r = (loc[i]['product_mass_g'], loc[i]['one_way_range_miles'])
        if i:
            ref = x['aircraft_reference']
            payload = D(ref['load_g'])
            km = D(ref['empty_km']) - D(ref['empty_km']-ref['loaded_km'])*D(mass)/payload
            expected = int(km * 500000000 / mile)
            require(0 <= mass <= payload and abs(float(r)*1000000-expected) < 1.e-6, 'Mass range', i)
        squared = sum((D(h) ** 2 for h in legs(i, j)))
        require(squared <= (r * mile) ** 2, 'Flight range', i, j)
        flight_m += 2 * squared.sqrt()
    road_m = sum((sum(legs(i, j)) for i, j in arcs))
    c = {k: D(v) for k, v in x['design_cost_USD'].items()}
    value = c['fixed_per_drone'] * g + (c['drone_per_mile'] * flight_m + c['truck_per_mile'] * road_m) / mile
    return value
