"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0348-Goettingen-Saturday-Optimal') != 'P0348-Goettingen-Saturday-Optimal':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0348(model, decisions)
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

def close(a, b, k='equality', tol=EPS):
    req(abs(n(a) - n(b)) <= tol + 1e-10 * abs(n(b)), k)

def c0348(x, d):
    roads = x['road']
    trips = x['trips']
    q = x['usable_wh']
    g = x['charge_wh_per_sec']
    fees = x['hourly_eurocent_per_mwh']
    seen = set()
    cost = 0
    fleet = pick(d, 'vehicles', 'routes')
    req(len(fleet) <= x['available_buses'], 'fleet size')
    for bus in fleet:
        a = bus.get('events', [])
        events = bus.get('charging_events', [z for z in a if z['type'] == 'charge'])
        seq = bus.get('trips', bus.get('trip_sequence', [z for z in a if z['type'] == 'trip']))
        charges = {z['after_trip']: z for z in events}
        last = None
        soc = q
        station = x['depot']
        t = 0
        req(len(charges) == len(events) and seq, 'duplicate charge or empty route')
        for v in seq:
            j = v['trip'] if isinstance(v, dict) else v
            req(j not in seen and 0 <= j < len(trips), 'trip coverage')
            seen.add(j)
            trip = trips[j]
            if last in charges:
                z = charges.pop(last)
                req(pick(z, 'site', 'station') == 'L' and z.get('before_trip', j) == j, 'charge position')
                edge = roads[station]['L']
                t += edge['seconds']
                soc -= edge['wh']
                req(soc >= 0, 'energy at charge site')
                leave = t + (q - soc) / g
                station = 'L'
                req(leave <= 3600 * len(fees), 'out of tariff range')
                for i, rate in enumerate(fees):
                    cost += rate * g * max(0, min((i + 1) * 3600, leave) - max(t, i * 3600))
                for key in ('charge_start_s', 'charge_start_sec', 'station_arrival_seconds'):
                    if key in z:
                        close(z[key], t, 'charge start')
                for key in ('charge_end_s', 'charge_end_sec'):
                    if key in z:
                        close(z[key], leave, 'charge end')
                t = leave
                soc = q
            edge = roads[station][trip['origin']]
            soc -= edge['wh']
            t += edge['seconds']
            req(t <= trip['start'] + EPS, 'trip start missed')
            if isinstance(v, dict) and 'arrival_wh' in v:
                close(soc, v['arrival_wh'], 'arrival charge')
            soc -= trip['wh']
            req(soc >= trip['safe_wh'], 'unsafe trip reserve')
            station = trip['dest']
            last = j
            t = trip['end']
        req(not charges and soc >= roads[station][x['depot']]['wh'], 'return or extra charging')
    req(len(seen) == len(trips), 'missing trips')
    return cost * n(x['cny_per_eur']) / 100000000.0 + len(fleet) * x['fixed_daily_cny']
