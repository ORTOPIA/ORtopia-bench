"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0154-Beijing-Batong-Line1-westbound-operator-2018') != 'P0154-Beijing-Batong-Line1-westbound-operator-2018':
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
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, permutations

def verify(d, sol):
    sc = d['sections']
    routes = d['routes']
    trains = sol['trains']
    assert len({k['train_id'] for k in trains}) == len(trains)
    assert Counter((x['service'] for x in trains)) == d['counts']
    assert set(sol['profiles']) == set(sc) == set().union(*map(set, routes.values()))
    data = {}
    duration = {}
    occurrences = 0
    for k in trains:
        typ = k['service']
        evs = k['events']
        ident = k['train_id']
        assert [v[0] for v in evs] == routes[typ]
        assert len(evs) == len(set((r[0] for r in evs)))
        assert evs[0][1] == k['origin_departure'] >= 0 and evs[-1][-1] == k['terminal_arrival']
        for i, row in enumerate(evs):
            key, t0, t1, t2, t3 = row
            assert all((type(v) is int for v in row[1:])) and t0 <= t1 <= t2 <= t3
            assert t3 - t0 == sc[key]['duration_s']
            if i:
                assert evs[i - 1][4] == t0
            prof = sol['profiles'][key]
            a, b, v = map(F, (prof['a'], prof['b'], prof['v_cruise']))
            assert [t1 - t0, t2 - t1, t3 - t2] == [prof['accelerate_s'], prof['coast_s'], prof['decelerate_s']]
            assert 0 <= a <= F(d['traction']) and -F(d['service_braking']) <= b <= 0 and (0 <= v <= F(sc[key]['vmax']))
            assert (t1 - t0) * a == v and v + (t3 - t2) * b == 0
            assert v * (t1 - t0) / 2 + v * (t2 - t1) + v * (t3 - t2) / 2 == sc[key]['length_m']
            flags = (0 <= v, 0 == v, 0 >= v, v <= 0, v == 0, v >= 0)
            data[ident, key] = (t0, t3, v, flags)
            occurrences += 1
        duration[typ] = sum((sc[k]['duration_s'] for k in routes[typ]))
    ids = [x['train_id'] for x in trains]
    kinds = {x['train_id']: x['service'] for x in trains}
    tstart = {x['train_id']: x['origin_departure'] for x in trains}
    seq = sorted(ids, key=tstart.get)
    arcs = list(map(tuple, sol['successor_arcs']))
    assert len(arcs) == len(set(arcs)) and set(arcs) == set(zip(seq, seq[1:]))
    assert all((i != j and tstart[i] < tstart[j] for i, j in arcs))
    for i, k in enumerate(seq):
        twos = sum((kinds[j] == 'through' for j in seq[i + 1:i + 3]))
        assert twos == int(i < len(seq) - 1) if kinds[k] == 'common' else twos <= 1
    for i, j in combinations(seq, 2):
        assert tstart[j] - tstart[i] >= d['headway_min']
    for i, j in arcs:
        assert tstart[j] - tstart[i] <= d['headway_max']
    n = len(seq)
    horizon = max(duration.values()) + (n + 1) * d['headway_max']
    M = 2 * horizon + sum((s['duration_s'] for s in sc.values())) + d['setup'] + 600
    assert max((e[-1] for k in trains for e in k['events'])) <= horizon
    order_pairs = exclusive = 0
    for i, j in combinations(seq, 2):
        shared = set(routes[kinds[i]]) & set(routes[kinds[j]])
        for s in shared:
            it, ie, *_ = data[i, s]
            jt, je, *_ = data[j, s]
            assert it < jt
            if sc[s]['kind'] != 'moving':
                assert jt >= ie + d['setup'] and it >= je + d['setup'] - M
                exclusive += 1
            order_pairs += 1
    qa = Counter()
    min_margin = None
    for lead, follow in permutations(seq, 2):
        li = routes[kinds[lead]]
        fj = routes[kinds[follow]]
        for idx, s in enumerate(fj):
            if sc[s]['kind'] == 'moving':
                if s not in li:
                    continue
                sprime = s
            else:
                if idx + 1 >= len(fj):
                    continue
                sprime = fj[idx + 1]
                if sc[sprime]['kind'] == 'moving' or sprime not in li:
                    continue
            lead_entry, le, *_ = data[lead, sprime]
            ft, fe, v, flags = data[follow, s]
            lam = lead_entry < data[follow, sprime][0]
            chk = int(le >= ft)
            hat = int(le <= fe)
            z = int(chk and hat and lam)
            assert ft - le <= M * (1 - chk) and ft - le >= 1 - (M + 1) * chk
            assert le - fe <= M * (1 - hat) and le - fe >= 1 - (M + 1) * hat
            assert z >= chk + hat + int(lam) - 2 and z <= min(chk, hat, int(lam))
            for aa, bb in ((0, 3), (2, 5), (1, 4), (0, 4), (1, 5), (0, 5)):
                assert fe - le >= v / F(d['emergency_braking']) + d['setup'] - (3 - int(flags[aa]) - int(flags[bb]) - z) * M
            qa['ordered_Q'] += 1
            if z:
                margin = F(fe - le) - v / F(d['emergency_braking']) - d['setup']
                assert margin >= 0
                min_margin = margin if min_margin is None else min(margin, min_margin)
                qa['active_Q'] += 1
                qa['active_' + ('moving' if s == sprime else 'adjacent_fixed')] += 1
    return sum((x['terminal_arrival'] for x in trains))
