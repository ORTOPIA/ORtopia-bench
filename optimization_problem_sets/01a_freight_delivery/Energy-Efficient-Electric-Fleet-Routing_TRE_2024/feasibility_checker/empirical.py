"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0160-Rio-cargo-bike-full-shift') != 'P0160-Rio-cargo-bike-full-shift':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0160(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections, itertools
from fractions import Fraction as F

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

def integer(v):
    t = num(v)
    ck(abs(round(t) - t) < 1e-06, 'nonintegral control')
    return round(t)

class Invalid(Exception):
    pass

def _replay_math1(Fr, x, z):
    fleet = x['fleet']
    n = len(x['orders'])
    weights = [t[1] for t in x['orders']]
    s = x['service']
    d = x['metres']
    pow = x['charging_power']
    assert list(map(len, d)) == [22] * 22 and all((d[i][i] == 0 and all((d[i][j] == d[j][i] > 0 for j in range(22) if i != j)) for i in range(22)))
    assert all((d[i][k] <= d[i][j] + d[j][k] for i, j, k in itertools.product(range(22), repeat=3)))
    assert n == 19 and len(fleet) == 3 and (sum(weights) > sum((a['capacity'] for a in fleet)) - min((a['capacity'] for a in fleet)))
    assert x['period_begin'][0]==0<x['period_begin'][1] and len(x['period_begin'])==len(x['speed_mps'])==len(x['mWh_per_m'])==2 and min(x['speed_mps']+x['mWh_per_m']+[x['preparation']])>0
    assert min((v for v in pow if v)) > 0 and min((v for v in pow if v)) >= max((v['charger'] for v in fleet))
    assert all((a['initial'] == a['battery'] and a['reserve'] < a['terminal'] < a['battery'] for a in fleet))
    v = [n, *weights, *s, *pow, *itertools.chain(*d)]
    hits = []
    e = 0
    table = []
    times = collections.Counter()
    assert len(z['paths']) == 3
    for car, trip in zip(fleet, z['paths']):
        v.extend((car[key] for key in ['start', 'back', 'off', 'capacity', 'initial', 'reserve', 'terminal', 'charger']))
        route = trip['visit']
        top = trip['replenish']
        w = car['charger']
        assert len(top) == len(route) and route[0] == route[-1] == top[-1] == 0
        assert all((type(i) == int and 0 <= i < 22 for i in route))
        assert all((i >= 0 for i in top))
        count = collections.Counter(route[1:-1])
        assert all((count[j] <= cap for j, cap in zip([0, 20, 21], x['copies'])))
        T = Fr(car['start'])
        B = car['initial']
        Q = D = L = A = 0
        unused = []
        for a, b, c in zip(route, route[1:], top):
            assert a != b and (not c or pow[a] > 0)
            if 1 <= a <= 19:
                hits.append(a)
                Q += weights[a - 1]
            assert Q <= car['capacity'] and B + c <= car['battery']
            h = int(T >= x['period_begin'][1])
            times[h] += 1
            tau = math.ceil(d[a][b] / x['speed_mps'][h])
            work = s[a] + tau
            cost = d[a][b] * x['mWh_per_m'][h]
            D += d[a][b]
            L += cost
            A += work
            B += c - cost
            assert car['reserve'] <= B <= car['battery']
            T += work + int(c > 0) * x['preparation'] + Fr(18 * c, 5 * w)
            assert T <= car['back']
        assert Fr((car['terminal'] - B) * 18, 5 * w) <= car['off'] - T
        for j, c in enumerate(top):
            if c:
                others = sum((Fr(18 * a, 5 * w) + x['preparation'] for i, a in enumerate(top) if i != j and a))
                assert Fr(18 * c, 5 * w) <= car['back'] - car['start'] - A - others
                assert c <= max(0, car['terminal'] - car['initial'] + L - sum(top) + c)
        assert car['initial'] - B + sum(top) == L
        table.append(dict(load=Q, metres=D, cost=L, seconds=str(T - car['start']), added=sum(top)))
        e += L
    assert sorted(hits) == list(range(1, n + 1))
    return locals()

def g0160(x, d):
    trips = d['paths']
    if type(trips) == dict:
        trips = [trips[str(k)] for k in range(3)]
    z = {'paths': [dict(visit=list(map(integer, t['visit'])), replenish=[F(str(a)) for a in t['replenish']]) for t in trips]}
    try:
        return _replay_math1(Fr=F, x=x, z=z)['e']
    except AssertionError as ex:
        raise Invalid('route/charger/time/energy constraint L' + 'violation')
