"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I002') != 'I002':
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
from itertools import permutations

def verify(x, d):

    def distance_table():
        """OSRM directed metric in decimetres in the registered depot and stop order."""
        return [[0, 44796, 19266, 27721, 30931, 30705, 22278, 21046, 12969], [43462, 0, 34753, 34748, 23382, 27292, 25566, 30057, 52128], [19067, 34795, 0, 11130, 16726, 18736, 9187, 6372, 21967], [27522, 34805, 11130, 0, 11366, 16104, 17676, 14861, 30422], [29522, 23439, 16726, 11366, 0, 7152, 9775, 14266, 36019], [29295, 27350, 18736, 16104, 7152, 0, 9549, 14040, 35556], [20869, 25608, 9187, 17676, 9775, 9549, 0, 4491, 26562], [20847, 30099, 6372, 14861, 14266, 14040, 4491, 0, 23747], [12137, 52170, 21967, 30422, 35782, 35556, 26562, 23747, 0]]
    distances = distance_table()
    q = {s['point']: s['centivisits'] for s in x['stops']}
    sites = sorted(q)

    def distance(seq):
        return sum((distances[i][j] for i, j in zip([0] + list(seq), list(seq) + [0])))
    mileage = distance(sites)
    limit = x['Q_centivisits']
    access = F(x['range_decimetres_exact'])
    eligible = {j for j in sites if distances[0][j] <= access}
    paths = []
    visited = []
    cost = 0
    for mode, *details in d['routes']:
        if mode == 'direct':
            i, = details
            assert type(i) is int and i in eligible
            visited.append(i)
            cost += distances[0][i]
        else:
            assert mode == 'route'
            ident, sequence = details
            assert all((type(i) is int and i in sites for i in sequence))
            assert type(ident) is int and ident > 0 and sequence
            visited.extend(sequence)
            paths.append((ident, sequence))
            assert distance(sequence) <= mileage and sum((q[i] for i in sequence)) <= limit
            cost += distance(sequence)
    assert sorted(visited) == sites and sum(q.values()) <= x['C_centivisits']
    assert len(paths) * limit >= sum((q[i] for i in sites if i not in eligible))
    remaining = {i: tuple(s) for i, s in paths}
    rank = 0
    for k in range(1, len(sites) + 1):
        if not remaining:
            break
        for seq in permutations(sites, k):
            if distance(seq) > mileage or sum((q[i] for i in seq)) > limit:
                continue
            rank += 1
            if rank in remaining:
                assert remaining.pop(rank) == seq
            if not remaining:
                break
    assert not remaining
    return cost
