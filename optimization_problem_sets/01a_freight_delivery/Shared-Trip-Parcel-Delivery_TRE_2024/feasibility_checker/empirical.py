"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0193-SP-Friday-co-delivery') != 'P0193-SP-Friday-co-delivery':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0193(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise KeyError(keys)

def integer(v):
    t = num(v)
    ck(abs(round(t) - t) < 1e-06, 'nonintegral control')
    return round(t)

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

class Invalid(Exception):
    pass

def _replay_math1(x, trips, name):
    counts = Counter()
    seen = []
    total = 0
    pairs = 0
    n = len(x['postal'])
    m = len(x['drivers'])
    k = x['van_count']
    assert (n, m)==(24,118) and k>0
    assert all(x[k]>0 for k in ('van_slots','private_slots','extension','van_limit','stop_seconds','travel_speed_kmh'))
    assert [x[key] for key in ('detour_rate', 'parcel_fee', 'vehicle_metre', 'vehicle_fixed')] == [abs(x[k]) for k in ('detour_rate','parcel_fee','vehicle_metre','vehicle_fixed')]

    def sec(d):
        return math.ceil(18*d/(5*x['travel_speed_kmh']))
    for who, seq in trips:
        assert 0 <= who <= m and len(seq) == len(set(seq)) and all((0 < i <= n for i in seq))
        counts[who] += 1
        seen.extend(seq)
        assert 1 <= len(seq) <= (x['van_slots'] if who == m else 1 if name=='one_parcel' else x['private_slots'])
        t = max((60 * x['ready'][j - 1] for j in seq))
        if who == m:
            tail = x['metres'][seq[-1]][0]
            deadline = x['van_limit']*60
        else:
            g = x['drivers'][who]
            t = max(t, g['start_min'] * 60 + sec(g['to_hub']))
            tail = g['terminal'][seq[-1]]
            deadline = (g['finish_min'] + x['extension']) * 60
            pairs += int(len(seq) > 1)
        dist = tail
        for u, b in zip([0] + seq, seq):
            d = x['metres'][u][b]
            dist += d
            t += sec(d)
            assert t <= 60 * x['due'][b - 1]
            t += x['stop_seconds']
        assert t + sec(tail) <= deadline
        cost = x['vehicle_fixed']+x['vehicle_metre']*dist if who==m else x['detour_rate']*(dist+g['to_hub']-g['direct'])+x['parcel_fee']*len(seq)
        total += cost
    assert sorted(seen) == list(range(1, n + 1)) and counts[m] <= k and all((counts[i] <= 1 for i in range(m)))
    return locals()

def g0193(x, d):
    if 'solution' in d:
        m = len(x['drivers'])
        trips = []
        for who, mask, cost, seq in d['solution']:
            assert type(who) is int and 0 <= who <= m
            assert type(mask) is int and all((type(j) is int and 1 <= j <= len(x['postal']) for j in seq))
            assert sum((1 << j - 1 for j in seq)) == mask
            trips.append((who, seq))
        return _replay_math1(x=x, trips=trips, name='primary')['total']
    cars = d.get('routes', d.get('vehicles', d.get('private', d.get('private_cars', [])) + d.get('dedicated', d.get('dedicated_vehicles', []))))
    m = len(x['drivers'])
    n = len(x['postal'])
    base = int('index_basis' in d)
    covered = []
    known = set()
    trips = []
    for a in cars:
        van = a['type'] == 'dedicated'
        ck(van or a['type'] == 'private', 'vehicle type')
        i = integer(pick(a, 'vehicle', 'vehicle_index', 'vehicle_id'))
        who = m if van else i
        ck(0 <= i < (x['van_count'] if van else m) and (van, i) not in known, 'driver id')
        known.add((van, i))
        seq = [integer(v) - base + 1 for v in a['orders']]
        if seq:
            trips.append((who, seq))
    try:
        return _replay_math1(x=x, trips=trips, name='primary')['total']
    except AssertionError as ex:
        raise Invalid('delivery coverage/time/load L' + 'violation')
