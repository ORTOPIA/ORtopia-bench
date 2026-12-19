"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0416-REAL45-R3') != 'P0416-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0416(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import defaultdict
import itertools

def ck(v):
    assert math.isfinite(v) and v <= 2e-06, 'constraint violation'

def integer(v, b=None):
    box(v, 0, b)
    eq(v, round(v))

def eq(a, b):
    ck(abs(a - b))

def box(v, a=0, b=None):
    ck(a - v)
    if b != None:
        ck(v - b)

def P0416(x, z):
    H = int(x['horizon'])
    hd = x['headways']
    o = 0
    tracks = defaultdict(list)

    def add(i, st, d, a):
        assert len(st) == len(d) + 1 == len(a) + 1
        for s, t, b, c in zip(st, st[1:], d, a):
            integer(b, H)
            integer(c, H)
            tracks['/'.join(sorted([s, t]))].append((i, s, b, c))
    for t in x['passenger']:
        d, a = zip(*t['scheduled'])
        add(t['train'], t['route'], d, a)
    for t in x['freight']:
        i = t['train']
        s = z['freight'][str(i)]
        if not s['accepted']:
            continue
        r = t['routes'][s['route_index']]
        d = s['departures']
        a = s['arrivals']
        add(i, r['route'], d, a)
        E = 0
        for j, l in enumerate(r['running']):
            eq(a[j] - d[j], l)
            if j:
                L = r['min_dwell'][j - 1]
                W = d[j] - a[j - 1]
                box(W, L, L + int(x['extra_hold_minutes']))
                eq(W, s['dwell'][j - 1])
                E += W - L
        box(s['delta'], abs(t['ideal'] - d[0]), int(x['departure_flex_minutes']))
        o += int(x['reward_per_accepted']) - int(x['departure_penalty_per_minute']) * s['delta'] - int(x['dwell_penalty_per_extra_minute']) * E - int(x['route_penalty_per_minute']) * (sum(r['running']) - t['ideal_running'])
    for k, v in tracks.items():
        v.sort(key=lambda l: l[2])
        assert [a[0] for a in v] == z['precedence'][k]
        for (i, s, b, c), (j, t, d, a) in itertools.combinations(v, 2):
            if i == j:
                continue
            if s == t:
                box(d - b, hd['departure'])
                box(a - c, hd['arrival'])
            else:
                box(d - c, hd['opposing'])
    return o
