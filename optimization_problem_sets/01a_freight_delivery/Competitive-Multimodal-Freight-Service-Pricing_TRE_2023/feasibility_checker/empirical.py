"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0028-Guarulhos-Frequencies') != 'P0028-Guarulhos-Frequencies':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade28(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def _replay_math1(x, z):
    assert x['T'] == 720
    F0 = x['feeder']
    psi = x['Psi']
    W = x['W']
    M = x['markets']
    assert len(z['markets']) == len(M)

    def charge(e, y, n):
        assert y in e['grid'] and 0 <= n <= e['J'] * y
        return e['F'] * y + psi * (e['J'] * y - n)
    price_effect = covered = 0
    air = road = outside = competitor = nc = no = paths = active = 0
    earned = 0
    for m, k in zip(M, z['markets']):
        r = m['road']
        a = m['air']
        t = 360 // k['air']
        assert len(k['flow']) == len(m['orders'])
        ra = aa = 0
        for o, (q, u, v) in zip(m['orders'], k['flow']):
            assert q + u + v == o['q'] and min(q, u, v) >= 0
            no += 1
            nc += int(o['C'] is not None)
            lim = o['U'] if o['C'] == None else min(o['C'], o['U'])
            bo = int(q > 0 and lim == o['U'])
            bc = int(q > 0 and (not bo))
            assert 0 <= lim <= o['U'] and o['U'] - lim <= o['U'] * (1 - bo)
            if o['C'] != None:
                assert 0 <= o['C'] - lim <= o['C'] * (1 - bc)
            else:
                assert not bc
            outside += bo * q
            competitor += bc * q
            ra += u
            aa += v
            net = lim * o['q'] - q * (bo * o['U'] + bc * (o['C'] or 0))
            alt = 0
            for e, n, wait, bar in [(r, u, 0, 0), (a, v, t, 360 // min(a['grid']))]:
                flag = int(n > 0)
                T = e['t'] + wait
                G = o['v'] * T + o['r'] * e['u']
                price = lim - G if flag else o['U']
                big = o['U'] + o['v'] * (e['t'] + bar) + o['r'] * e['u']
                assert 0 <= price <= o['U'] and 0 <= price + G - lim <= big * (1 - flag)
                assert n <= o['q'] * flag and T <= o['D'] + (e['t'] + bar) * (1 - flag)
                net -= n * (e['c'] + o['v'] * e['t'] + o['r'] * e['u'])
                alt += n * (price - e['c'] - wait * W)
            for i in a['grid']:
                assert 360 % i == 0
                B = int(k['air'] == i)
                g = v * B
                assert max(0, v - o['q'] * (1 - B)) <= g <= min(v, o['q'] * B)
                net -= (W + o['v']) * (360 // i) * g
            assert net == alt
            earned += net
            eligible = 0
            for e, wait, arcs in [(r, 0, 1)] + [(a, 360 // i, 2) for i in a['grid']]:
                tm = e['t'] + wait
                quote = lim - o['v'] * tm - o['r'] * e['u']
                if tm <= o['D'] and quote >= 0 and (quote - e['c'] - W * wait + arcs * psi > 0):
                    paths += 1
                    eligible += 1
                    active += arcs == 2
            covered += int(eligible > 0)
            price_effect += (o['U'] - lim) * (u + v)
        assert [ra, aa] == k['loads']
        earned -= charge(r, k['road'], ra) + charge(a, k['air'], aa)
        air += aa
        road += ra
    earned -= charge(F0, z['feeder'], air)
    return locals()

def grade28(x, d):

    def freq(t):
        return integ(t['frequency'] if isinstance(t, dict) else t)
    z = dict(feeder=freq(by(d, 'feeder_frequency', 'feeder')), markets=[])
    for i, m in enumerate(d['markets']):
        if 'flow' in m:
            flows = m['flow']
        else:
            o = m['orders'] if 'orders' in m else [e for e in d['orders'] if e['market_index'] == i]
            flows = [r['flow'] for r in o]
        flows = [[integ(v) for v in a] for a in flows]
        z['markets'].append(dict(road=freq(by(m, 'road_frequency', 'road')), air=freq(by(m, 'air_frequency', 'air')), flow=flows, loads=[sum((j[k] for j in flows)) for k in (1, 2)]))
    return _replay_math1(x=x, z=z)['earned']
