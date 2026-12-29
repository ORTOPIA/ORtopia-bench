"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0027-Manhattan-five-hub-peak' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0027-Manhattan-five-hub-peak') != 'P0027-Manhattan-five-hub-peak':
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
from itertools import permutations, product

def verify(c, d):
    from functools import lru_cache
    N = c['nodes']
    H = c['hubs']
    R = c['riders']
    arcs = c['arcs']
    fare = c['weighted_fare']
    links = d['open_bus_links']
    assert len(links) == len(set(links))
    picks = {}
    for r in d['rider_assignment']:
        j = r['rider_index']
        assert type(j) is int and j not in picks and (0 <= j < len(R))
        assert r['o'] == R[j]['o'] and r['d'] == R[j]['d']
        picks[j] = r['path']
    assert len(picks) == len(R)
    sol = {'links': links}
    bus = sorted((k for k, v in arcs.items() if 'tau' in v))
    assert len(bus) == 20 and len(N) == 10 and (len(H) == 5) and (fare == round(29000*(1-F(c['time_calibration']['theta'])))) and (c['transfer_limit'] == 2) and (len(c['may_od_seconds'])==90)

    def edge(a, b):
        return str(a) + '-' + str(b)

    def uv(e):
        return tuple(map(int, e.split('-')))

    def cost(k):
        return arcs[k[1:]]['gamma' if k[0] == 'S' else 'tau']

    def length(k):
        return arcs[k[1:]]['shuttle_time_micro_min' if k[0] == 'S' else 'bus_time_micro_min']
    allkeys = ['B' + b for b in bus] + ['S' + a for a in arcs]
    assert min(map(cost, allkeys)) > fare
    assert all((length(k) > 0 for k in allkeys))
    M = sum(map(cost, allkeys))

    def sig(path):
        return frozenset((x[1:] for x in path if x[0] == 'B'))

    @lru_cache(None)
    def allowed(o, d):
        ways = []
        for n in range(3):
            for mids in permutations([h for h in H if h not in (o, d)], n):
                nodes = (o, *mids, d)
                for modes in product('BS', repeat=n + 1):
                    if n and ('B' not in modes or 'S' in modes[1:-1]):
                        continue
                    leg = tuple((mode + edge(x, y) for x, y, mode in zip(nodes, nodes[1:], modes)))
                    if any((x[0] == 'B' and x[1:] not in bus for x in leg)):
                        continue
                    ways.append((sum((length(x) for x in leg)), sum((cost(x) for x in leg)), sig(leg)))
        assert len(ways) == len(set((x for t, g, x in ways)))
        return sorted(ways, key=lambda x: x[:2])

    def feasible():
        z = set(sol['links'])
        assert all((a in bus for a in z))
        assert Counter((uv(a)[0] for a in z)) == Counter((uv(a)[1] for a in z))
        base = sum((arcs[b]['beta'] for b in z)) * 10000
        lat = 0
        cnt = 0
        legs = Counter()
        profiles = set()
        paid = route = 0
        via = 0
        active = set()
        for rid, voter in enumerate(R):
            o, d = (voter['o'], voter['d'])
            p = F(voter['passengers']) * 10000
            assert p.denominator == 1 and p > 0
            path = picks[rid]
            x = sig(path)
            g = sum((cost(k) for k in path))
            assert x <= z
            assert len(set(path)) == len(path) and set(path) <= set(allkeys)
            bal = Counter()
            for k in path:
                a, b = uv(k[1:])
                bal[a] += 1
                bal[b] -= 1
            assert all((bal[a] == (a == o) - (a == d) for a in N))
            if voter['kind'] == 'core':
                base += g * int(p)
                profiles.add((o, d, -1))
                continue
            s = F(voter['limit_seconds'])
            k = 0
            count = 0
            for t, pg, X in allowed(o, d):
                if 60 * t > s * 1000000:
                    continue
                k += 1
                cnt += 1
                f = int(X <= z)
                lam = int(x == X)
                assert all((f <= int(a in z) for a in X))
                assert len(X & z) - len(X) + 1 <= f and g <= pg + M * (1 - f)
                assert lam <= f and all((lam <= 1 - int(b in x) for b in bus if b not in X))
                assert lam >= len(X & x) - len(X) - len(x - X) + 1
                count += lam
                lat += int(p) * lam * (pg - fare)
                if lam and x:
                    route += 1
                    active.update(x)
                    via += int(len(path) > 1)
            assert count <= 1
            paid += count
            profiles.add((o, d, k))
            legs[o, d] += 1
        return (base + lat) / 10 ** 8
    return feasible()
