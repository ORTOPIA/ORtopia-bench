"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I012') != 'I012':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        raw = instance.with_name('histogram.json').read_bytes()
        if hashlib.sha256(raw).hexdigest() != model['histogram_sha256']:
            return {'passed': None, 'reason': 'Unrecognized empirical histogram'}
        model['_histogram'] = json.loads(raw)
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Contiguous clusters, group probabilities and residuals for the histogram partition', 'optimality_checked': False, 'value': score}
from collections import Counter
from fractions import Fraction as F

def verify(i, d):
    Fraction = F

    def require(ok, reason):
        if not ok:
            raise ValueError(reason)
    inst = i
    hist = i['_histogram']
    sol = d
    assert sol['scale'] == hist['scale']
    bins = hist['bins']
    depth = inst['D']
    scale = hist['scale']
    centers = [Fraction(x) for x in sol['representatives']]
    used_segments = min(len(bins), depth)
    require(len(centers) == depth and all((x >= 0 for x in centers)), 'Feasible representatives')
    require(len(sol['clusters']) == used_segments, 'Primal cluster count')
    labels = {}
    nonempty = []
    total_cost = Fraction()
    left = 0
    for label, cluster in enumerate(sol['clusters']):
        right = cluster['stop_index']
        require(cluster['low_index'] == left and left < right <= len(bins), 'Disjoint/exhaustive bins')
        used = bins[left:right]
        count = sum((w for _, w in used))
        first = sum((v * w for v, w in used))
        second = sum((v * v * w for v, w in used))
        center = Fraction(max(0, first), scale * count)
        cost = (second - Fraction(max(0, first) ** 2, count)) / (scale * scale)
        require((cluster['low_value'], cluster['high_value'], cluster['observations'], cluster['sum_units'], cluster['square_sum_units']) == (used[0][0], used[-1][0], count, first, second), 'Cluster moments')
        require(Fraction(cluster['center']) == center == centers[label] and Fraction(cluster['exact_cost']) == cost, 'Cluster exact center/cost')
        total_cost += cost
        nonempty.append(count)
        for value, _ in used:
            x = Fraction(value, scale)
            distance = abs(x - center)
            require(all((distance <= abs(x - other) for other in centers)), 'Value not assigned to a nearest center')
            labels[value] = label
        left = right
    require(left == len(bins) and all((x == 0 for x in centers[len(nonempty):])), 'Unassigned tail or undeclared empty center')
    require(set(sol['groups']) == set(hist['groups']), 'All group probabilities')
    tally = Counter()
    overall = 0
    for g, local in hist['groups'].items():
        counts = [0] * depth
        for value, freq in local:
            counts[labels[value]] += freq
        n = sum(counts)
        data = sol['groups'][g]
        p = [Fraction(x) for x in data['probabilities']]
        require(p == [Fraction(c, n) for c in counts] and sum(p, Fraction()) == 1, 'Empirical probabilities ' + g)
        require(data['assignments_by_representative'] == counts and data['observations'] == n == inst['group_counts'][g], 'One-hot totals ' + g)
        overall += n
        tally.update(dict(enumerate(counts)))
    require([tally[i] for i in range(depth)] == nonempty + [0] * (depth - len(nonempty)) and overall == inst['observations'], 'Global assignments')
    assert F(sol['t']) == total_cost
    return total_cost
