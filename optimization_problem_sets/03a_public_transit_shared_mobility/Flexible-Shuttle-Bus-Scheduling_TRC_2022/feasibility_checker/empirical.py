"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0270-SP-Westbound-shuttle') != 'P0270-SP-Westbound-shuttle':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0270(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
EPS = 1e-07

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def vec(a):
    return [n(k) for k in a]

def req(test, why):
    if not test:
        raise Violated(why)

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise Unknown('missing ' + str(keys[0]))

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def close(a, b, k='equality', tol=EPS):
    req(abs(n(a) - n(b)) <= tol + 1e-10 * abs(n(b)), k)

def c0270(x, d):
    ts = pick(d, 'trips', 'vehicles', 'vehicle_trips')
    if 'vehicles' in d:
        ts = [t for a in ts for t in a['trips']]
    if isinstance(ts[0], list):
        ts = [a for v in ts for a in v]
    groups = x['groups']
    clock = pick(d, 'group_times', 'groups')
    psi = n(pick(d, 'Psi', 'psi', 'waiting_record', 'waiting_upper_record', 'waiting_record_psi'))
    req(len(ts) == 6 and psi >= 0 and (len(clock) == len(groups)), 'trip or passenger count')
    car = x['vehicles']
    now = x['now']
    M = x['big_M']
    turn = x['turnaround']
    fast = n(x['max_mps'])
    slow = n(x['min_mps'])
    req(0<slow<=fast and all(v>0 for v in x['segment_metres']), 'speed bounds')
    req(len(x['segment_metres'])==6 and x['stops']==7 and x['trips']==2, 'fixed dimension')
    req([(z['mode'],z['index']) for z in car]==[('travelling',2),('dwelling',0),('idle',0)], 'initial positions')
    req(all(v['boarded']==([i,0,v['desired']] if i<2 else None) for i,v in enumerate(groups)),'initial riders')
    wait,ride,fee=map(n,x['weights'])
    req(min(wait,ride,fee,x['boarding'],x['alighting'],x['max_dwell'])>0,'positive coefficients')
    cost = 0
    assigned = {}
    routes = []
    for l, t in enumerate(ts):
        k = l // 2
        rr = l % 2
        veh = car[k]
        first = 2 if l == 0 else 0
        req(t.get('vehicle', k) == k and t.get('trip', rr) == rr, 'trip index')
        ps = ints(t['passengers'])
        active = bool(ps)
        req(t['used'] == int(active) and (l not in (0, 2) or active), 'trip activation')
        if 'stops' in t:
            a = {r['stop']: n(r['arrival']) for r in t['stops']}
            b = {r['stop']: n(r['departure']) for r in t['stops']}
        else:
            a = dict(enumerate(vec(t['arrival'])))
            b = dict(enumerate(vec(t['departure'])))
        if rr:
            req(a[0] >= routes[-1][1][6] + turn - EPS and (not active or ts[l - 1]['used']), 'turnaround or trip ordering')
        if l not in (0, 2):
            req(now - M * (not active) - EPS <= a[0] <= now + x['start_window'] + M * (not active) + EPS, 'trip start window')
        if l == 4:
            req(a[0] >= max(now, veh['last_terminal'] + turn) - EPS, 'idle vehicle')
        if l == 0:
            req(now + veh['remaining'] / fast - EPS <= a[2] <= now + veh['remaining'] / slow + EPS, 'remaining distance')
        for p in ps:
            req(0 <= p < len(groups) and p not in assigned, 'passenger service')
            z = groups[p]
            req(l == 2 * p if p < 2 else z['origin'] >= first, 'passenger history or stop')
            assigned[p] = l
        for i in range(first, 7):
            riders = sum((groups[p]['count'] for p in ps if groups[p]['origin'] <= i < groups[p]['destination']))
            req(a[i] >= 0 and b[i] >= 0 and (riders <= veh['capacity']), 'time or capacity')
            for key in ('load_after_stop', 'loads', 'load'):
                if key in t and isinstance(t[key], list):
                    close(t[key][i], riders, 'on-board count')
            park = l == 2 and i == 0
            board = sum((groups[p]['count'] for p in ps if groups[p]['origin'] == i and (park or p >= 2)))
            leave = sum((groups[p]['count'] for p in ps if groups[p]['destination'] == i))
            if park:
                close(a[i], veh['arrived'], 'park arrival')
                req(b[i] >= now - EPS, 'park departure')
            dwell = b[i] - a[i]
            req(max(x['boarding'] * board, x['alighting'] * leave) - EPS <= dwell <= (x['max_dwell'] if park or board + leave else 0) + EPS, 'dwell')
            if i < 6:
                req(x['segment_metres'][i] / fast - EPS <= a[i + 1] - b[i] <= x['segment_metres'][i] / slow + EPS, 'leg speed')
        cost += fee * veh['vehicle_trip_cost'] * active
        routes.append((a, b, first))
    req(len(assigned) == len(groups), 'unserved passenger')
    for i, z in enumerate(groups):
        l = assigned[i]
        a = routes[l][0]
        e = z['desired']
        o = z['origin']
        j = z['destination']
        b = e if i < 2 else a[o]
        h = a[j]
        r = clock[i]
        close(b, pick(r, 'pickup_time', 'origin_arrival', 'pickup'), 'origin time')
        close(h, pick(r, 'dropoff_time', 'destination_arrival', 'dropoff'), 'destination time')
        req(h >= now - EPS if i < 2 else e - EPS <= b <= e + psi + EPS, 'wait or request')
        for r0, (a0, b0, start) in enumerate(routes):
            for k in range(start, 7):
                for v, stop in [(h, j)] + ([(b, o)] if i >= 2 else []):
                    req(abs(v - a0[k]) <= M * (2 - (l == r0) - (stop == k)) + EPS, 'finite timing link')
        cost += z['count'] * (ride * (h - b) + wait * (b - e))
    return cost
