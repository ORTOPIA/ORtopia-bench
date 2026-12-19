"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I016') != 'I016':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        digests = {'vertices': ('54b74873aa0655acef7b7999cf59b578', '5cd341a0fee36501161fed13afdf1ffc'), 'arcs': ('cffec5d2571fa1da7b749694f883a09a', '3dadfc2469780106072f0853f1407a42'), 'od': ('39c5b3812cad9492d0a80e683142a66c', 'be82ff5aaf2de05fec765ba35e1ba215')}
        for table, parts in digests.items():
            raw = instance.with_name(table + '.tsv').read_bytes()
            if hashlib.sha256(raw).hexdigest() != ''.join(parts):
                return {'passed': None, 'reason': 'Wrong registered graph table ' + table}
            model['_' + table] = [tuple(map(int, line.split())) for line in raw.splitlines()]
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
from fractions import Fraction as F

def verify(i, d):
    vertices, arcs, od = (i['_vertices'], i['_arcs'], set(i['_od']))
    assert len(od) == i['od'] and len(vertices) == i['nodes'] and (len(arcs) == i['physical_arcs'])
    opened = set(d['projects'])
    assert all((type(j) is int for j in opened)) and len(opened) == len(d['projects'])
    costs = Counter()
    for _, _, t, p in arcs:
        if p >= 0:
            costs[p] += t
    assert opened <= set(costs) and sum((costs[j] for j in opened)) <= i['edge_budget_ticks']
    assert len(d['routes_tsv']) == len(od)
    T = 10 ** 15
    MAX = 30 * T
    score = 0
    seen = set()
    for line in d['routes_tsv']:
        u, v, t, walk = line.strip().split('\t')
        u, v, t = (int(u), int(v), int(t))
        assert (u, v) in od and (u, v) not in seen
        seen.add((u, v))
        if walk == '-':
            assert t == MAX
            continue
        assert t <= MAX
        a = u
        elapsed = 0
        visited = {u}
        for key in walk.split(','):
            index = int(key)
            assert 0 <= index < len(arcs)
            start, end, duration, p = arcs[index]
            assert a == start and end not in visited and (p < 0 or p in opened)
            visited.add(end)
            a = end
            elapsed += duration
        assert a == v and t == elapsed
        score += vertices[v][2] * min(1000 * T - t, 14580 * T - 486 * t)
    return F(score, 1000 * T)
