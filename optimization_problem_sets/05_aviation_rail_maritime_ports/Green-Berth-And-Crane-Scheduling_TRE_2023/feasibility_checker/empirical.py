"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0204-BTP-2024-MRV-RETROFIT') != 'P0204-BTP-2024-MRV-RETROFIT':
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
from collections import Counter
import collections

def verify(a, r):

    def eq(a, b):
        assert math.isclose(a, b, abs_tol=1e-05, rel_tol=1e-11), (a, b)
    d = a['model_data']
    v = d['ships']
    res = r['vessel_responses']
    H = d['H']
    N = len(v)
    B = len(d['berths'])
    Q = d['cranes']
    assert len(v) == len(res) and [x['ship'] for x in res] == list(range(N))
    pairs = Counter()
    used = Counter()
    markers = set()
    occupancy = set()
    obj = [0.0, 0.0, 0.0]
    peak_berths = Counter()
    for sh, x in zip(v, res):
        assert type(x['berth']) == type(x['start']) == type(x['departure']) == int
        assert all((type(j['t']) == type(j['q']) == int for j in x['x_itq']))
        start, end, b = (x['start'], x['departure'], x['berth'])
        assert 0 <= start <= end <= H and 0 <= b < B and (sh['length'] <= d['berths'][b]['length'])
        yy = x['y_itb']
        assert len(yy) == 1 and yy[0]['value'] == 1 and (yy[0]['b'] == b) and (yy[0]['t'] == start) and ((start, b) not in markers)
        markers.add((start, b))
        for t in range(start, end):
            assert (t, b) not in occupancy
            occupancy.add((t, b))
            peak_berths[t] += 1
        xv = x['x_itq']
        loc = collections.Counter()
        for row in xv:
            t, q, val = (row['t'], row['q'], row['value'])
            assert val == 1 and start <= t < end and (sh['qmin'] <= q <= sh['qmax'])
            loc[t] += 1
            assert loc[t] == 1
            pairs[t, q] += 1
            used[t] += q
            assert pairs[t, q] <= 1 and used[t] <= Q
        eq(d['eta'] * sum((z['q'] for z in xv)), sh['cargo'])
        assert start + len(xv) <= end
        V = x['speed']
        w = sh['distance']
        orig = sh['ETA'] - w / sh['v0']
        lo = max(w / sh['vmax'], -orig)
        hi = min(w / sh['vmin'], start - orig)
        assert 0 < lo <= hi + 1e-09
        pa = sh['port_aux'] * sh['port_fuel_price']
        ps = sh['fuel_price']
        D = ps * sh['aux'] - pa
        K = ps * sh['main'] * (w / sh['design']) ** 3
        tgood = hi if D <= 0 else max(lo, min(hi, (2 * K / D) ** (1 / 3)))
        eq(w / V, tgood)
        arrival = orig + tgood
        eq(arrival, x['arrival'])
        assert -1e-08 <= arrival <= start + 1e-08
        sailing = tgood * ps * (sh['main'] * (V / sh['design']) ** 3 + sh['aux'])
        eq(sailing, x['sailing_cost'])
        eligible = list(range(start, end)) if sh['SSE'] and d['berths'][b]['SSE'] else []
        gamma = x['gamma_it']
        assert len(gamma) == H and all((i in (0, 1) for i in gamma))
        chosen = [t for t, f in enumerate(gamma) if f]
        assert len(chosen) == x['SSE_hours'] and chosen == x['SSE_periods'] and (set(chosen) <= set(eligible))
        costs = [0.0]
        for t in eligible:
            delta = d['tariff'][t] * sh['power'] - pa
            new = costs + [math.inf]
            for k, val in enumerate(costs):
                new[k + 1] = min(new[k + 1], val + delta)
            costs = new
        fee = lambda k: sh['port_fee'] * (d['rebate'] if k >= d['rebate_threshold'] else 1.0)
        optimum = min((val + fee(k) for k, val in enumerate(costs)))
        actual = sailing + (end - arrival) * pa + sum((d['tariff'][t] * sh['power'] - pa for t in chosen)) + fee(len(chosen))
        eq(actual, sailing + (end - arrival) * pa + optimum)
        eq(actual, x['total_cost'])
        eq(sum((d['tariff'][t] * sh['power'] for t in chosen)), x['SSE_cost'])
        eq((start - arrival) * pa, x['anchoring_cost'])
        eq((end - start - len(chosen)) * pa, x['berthing_fuel_cost'])
        eq(fee(len(chosen)), x['port_fee'])
        late = sh['penalty'] * max(0, end - sh['due'])
        obj[0] += sh['SSE'] * late
        obj[1] += sh['scrubber'] * late
        obj[2] += late
    return 2 * obj[0] + obj[1] + obj[2]
