"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I011') != 'I011':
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
from itertools import combinations

def verify(j, s):
    N = len(j['jobs'])
    K = len(j['robots'])
    robots = j['robots']
    Z = j['zones']
    conflicts = set(map(tuple, j['conflicts']))

    def zone(i):
        return j['jobs'][i]['zone']

    def large(i):
        return j['jobs'][i]['oversize']

    def near(a, b):
        return tuple(sorted((a, b))) not in conflicts
    assert all((type(i) is int and 0 <= i < N for i in s['truck_job_indices']))
    assert all((type(i) is int and 0 <= i < N for groups in s['robots_by_zone'].values() for group in groups for i in group))
    values = [0] * (N + N * K + K + 1)
    truck = set(s['truck_job_indices'])
    assert len(truck) == len(s['truck_job_indices']) and truck <= set(range(N))
    for i in truck:
        values[i] = 1
    assigned = set(truck)
    ng = 0
    for z, groups in s['robots_by_zone'].items():
        assert z in Z and len(groups) <= 15
        for k, group in enumerate(groups, start=robots.index(z)):
            assert 1 <= len(group) <= 8 and len(set(group)) == len(group)
            assert all((i not in assigned and zone(i) == z and (not large(i)) for i in group))
            assert all((near(a, b) for a, b in combinations(group, 2)))
            ng += 1
            values[N + N * K + k] = 1
            for i in group:
                values[N + i * K + k] = 1
            assigned.update(group)
    vans = s['vans']
    values[-1] = vans
    assert assigned == set(range(N)) and isinstance(vans, int) and (vans >= 1) and (60 * vans >= len(truck) + ng)
    assert s['robot_jobs'] == N - len(truck) and s['used_robots'] == ng
    return sum((c * v for c, v in zip(j['objective_coefficients'], values)))
