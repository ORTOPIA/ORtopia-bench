"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0161-REAL45-R3') != 'P0161-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0161(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter, defaultdict

def rng(a, b, c):
    less(a, b)
    less(b, c)

def less(a, b):
    assert math.isfinite(a - b) and a - b <= 1e-06

def eq(a, b):
    less(a, b)
    less(b, a)

def P0161(x, z):
    d = x['completed_model_data']
    P = d['passengers']
    T = round(d['horizon_minutes'] / d['tick_minutes'])
    turn = round(d['turnaround_minutes'] / d['tick_minutes'])
    val = 0.0
    record = defaultdict(list)
    flights = Counter()
    delta = defaultdict(Counter)
    for k, seq in enumerate(z['aircraft']):
        a = d['base'][k]
        prev = 0
        tank = d['battery_capacity']
        assert 1 <= len(seq) <= d['route_slots']
        for j, e in enumerate(seq):
            assert a == e['origin'] and a != e['destination']
            b = e['destination']
            s = e['departure_tick']
            t = e['arrival_tick']
            c = e['charge']
            groups = e['groups']
            r = f'{a}_{b}'
            eq(t - s, round(d['flight_minutes'][r] / d['tick_minutes']))
            assert type(s) == type(t) == int
            rng(prev + turn, s, T)
            less(t, T)
            rng(0, c, 0 if not j or a not in d['vertiports'] else d['charge_per_minute'] * (s - prev) * d['tick_minutes'])
            tank += c
            less(tank, d['battery_capacity'])
            tank -= d['energy'][r]
            eq(tank, e['battery_after'])
            less(d['minimum_battery'], tank)
            assert len(groups) <= 2 and sum((P[i]['q_a'] for i in groups)) <= d['seat_capacity']
            for i in groups:
                record[i].append((k, j + 1, prev, s, t, a, b))
            for h in range(s + 1, t + 1):
                flights[r, h] += 1
            delta[s][a] -= 1
            delta[t][b] += 1
            val -= d['cost'][r]
            prev = t
            a = b
        assert a == d['base'][k]
    pos = Counter(d['base'])
    assert max(flights.values()) <= d['corridor_capacity']
    for h in range(T + 1):
        for i in d['nodes']:
            rng(0, pos[i], d['pad_capacity'][str(i)])
        pos.update(delta[h])
    for i, p in enumerate(P):
        serv = z['group_service'][i]
        r = record[i]
        assert serv['accepted'] == bool(r) and serv['transfer'] == (len(r) > 1) and (len(r) <= 1 + p['so_a'])
        if not r:
            val -= p['p_a']
            continue
        val += p['fs'] if p['so_a'] else p['fd']
        k, j, h, s, t, a, b = r[0]
        assert serv['aircraft_and_first_position'] == [k, j]
        assert p['op_a'] == a and p['dp_a'] == r[-1][-1]
        less(h, p['dt_a'] * 10)
        rng(p['dt_a'] * 10, s, 10 * min(p['latest_dep'], p['dt_a'] + d['max_wait_minutes']))
        if len(r) == 2:
            assert r[1][:3] == (k, j + 1, t) and r[1][3] == t + turn
    return val
