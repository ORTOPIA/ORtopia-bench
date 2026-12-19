"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0461-REAL45-R3') != 'P0461-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check0461(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import numpy as np
import itertools, collections
from fractions import Fraction as Q

def check0461(x, dec):
    paths = list(itertools.product(*x['draw_template_index']))
    plans = dec['schedules']
    t = x['order_templates']
    rel = x['release']
    assert np.shape(plans) == (128, 10, 3) and len(paths) == 128
    go = Q(str(x['travel_seconds_by_node'][0][1])) / 60
    rt = go + Q(str(x['travel_seconds_by_node'][1][0])) / 60
    delay = [(go - x['promised_minutes'] - v) * go.denominator for v in rel]
    unit = go.denominator
    total = 0
    events = collections.defaultdict(dict)
    clair = 0
    indiv = []
    for path, plan in zip(paths, plans):
        p = [t[q]['prep_minutes'] for q in path]
        cooks = [x['brands'].index(t[q]['brand']) for q in path]
        jobs = collections.defaultdict(list)
        trips = collections.defaultdict(list)
        for j, (s, v, d) in enumerate(plan):
            assert all((type(q) == int for q in [s, v, d]))
            assert s > rel[j] and s + p[j] <= d and (d + go <= s + p[j] + x['fresh_limit_minutes'])
            assert v in (0, 1) and d + rt <= x['horizon']
            jobs[cooks[j]].append((s, s + p[j]))
            trips[v, d].append(j)
            total += max(0, d * unit + int(delay[j]))
        for lane in jobs.values():
            lane.sort()
            assert all((a[1] <= b[0] for a, b in zip(lane, lane[1:])))
        assert max(map(len, trips.values())) <= x['vehicle_capacity']
        for v in range(2):
            times = sorted((d for a, d in trips if a == v))
            assert all((a + rt <= b for a, b in zip(times, times[1:])))
        for j, nextt in enumerate(rel):
            signature = tuple(sorted([('s', s, k) for k, (s, v, d) in enumerate(plan) if s < nextt] + [('d', d, k, v) for k, (s, v, d) in enumerate(plan) if d < nextt]))
            assert events[j].setdefault(path[:j], signature) == signature
        slack = math.floor(x['fresh_limit_minutes'] - go)
        assert min(p) > slack and x['vehicles'] == 2 and (x['vehicle_capacity'] == 2)
        adv = sum((max(0, d * unit + int(delay[k])) for k, (_, _, d) in enumerate(plan)))
        turn = math.ceil(rt)

        def walk(rem, until, moving, busy, z):
            nonlocal adv
            if z >= adv:
                return
            if not rem:
                adv = z
                return
            ready = {k: max(rel[k] + 1, busy[cooks[k]]) + p[k] for k in rem}
            e = {k: max(ready[k], until, moving[0]) for k in rem}
            if z + sum((max(0, unit * e[k] + int(delay[k])) for k in rem)) >= adv:
                return
            for r in (2, 1):
                for pack in itertools.combinations(rem, r):
                    if r == 2 and cooks[pack[0]] == cooks[pack[1]]:
                        continue
                    d = max((e[k] for k in pack))
                    if d + turn > x['horizon']:
                        continue
                    cost = z + sum((max(0, d * unit + int(delay[k])) for k in pack))
                    if cost >= adv:
                        continue
                    ns = busy.copy()
                    for k in pack:
                        ns[cooks[k]] = max(ready[k], d - slack)
                    walk(rem.difference(pack), d, sorted([moving[1], d + turn]), ns, cost)
        walk(set(range(10)), 0, [0, 0], [0] * len(x['brands']), 0)
        clair += adv
        indiv.append(adv)
    return total / (128 * unit)
