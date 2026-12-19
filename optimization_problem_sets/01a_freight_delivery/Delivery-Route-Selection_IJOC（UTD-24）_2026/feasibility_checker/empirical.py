"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0433-REAL45-R3') != 'P0433-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        table = instance.with_name('columns.tsv.gz')
        if not table.is_file():
            return {'passed': None, 'reason': 'Missing the registered columns.tsv.gz table'}
        raw = table.read_bytes()
        if hashlib.sha256(raw).hexdigest() != model['columns_sha256']:
            return {'passed': None, 'reason': 'Unrecognized column table'}
        model['_columns'] = raw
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

def verify(i, d):
    import gzip
    import collections
    x = i
    n = len(i['requests'])
    chosen = d['selected_columns']
    assert isinstance(chosen, list) and all((type(n) is int and 0 <= n < i['variables'] for n in chosen))
    used = set(chosen)
    assert len(used) == len(chosen)
    counts = Counter()
    fee = 0
    stream = iter(gzip.decompress(i['_columns']).splitlines())
    next(stream)
    for j, row in enumerate(stream):
        if j in used:
            c, a = row.decode().split()
            ids = list(map(int, a.split(',')))
            counts.update(ids)
            fee += int(c)
            used.remove(j)
            assert sum((x['requests'][i][3] for i in ids)) <= x['capacity_cm3'] + 1e-06
            points = [x['depot_xy_m']] + [x['coordinates_xy_m'][i] for i in ids] + [x['depot_xy_m']]
            dist = [round(1.4 * math.dist(a, b)) for a, b in zip(points, points[1:])]
            assert sum(dist) == int(c)
            tm = 0
            for i, z in zip(ids, dist):
                row = x['requests'][i]
                tm = max(tm + z / 10, row[6] or 0) + row[4]
                assert row[7] is None or tm <= row[7] + 1e-06
            assert tm + dist[-1] / 10 <= 32400 + 1e-06
    assert not used and j + 1 == x['variables'] and (counts == Counter(range(n)))
    return fee
