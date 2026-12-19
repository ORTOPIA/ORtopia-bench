"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0519-MARKVEND-SEASONAL-PIL-v2') != 'P0519-MARKVEND-SEASONAL-PIL-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import defaultdict, Counter
from itertools import combinations

def expected_left(i, hist):
    z = 2 * i
    cdf = {0: 1.0}
    mass = math.exp(-z)
    cumulative = 0.0
    for k in range(1, 2 * max(hist) + 2):
        cumulative += mass
        cdf[k] = max(0.0, 1.0 - cumulative)
        mass *= z / k
    return max(0.0, math.fsum((n * (i * cdf[2 * m] - m * cdf[2 * m + 1]) for m, n in hist.items())) / sum(hist.values()))

def size(d):
    return len(d['profiles'])

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def evaluate(d, x):
    lanes = defaultdict(list)
    used = Counter()
    for i, (key, season, penalty, sales) in enumerate(d['profiles']):
        lanes[tuple(key)].append(i)
        used[str(season)] += x[i]
    rows = 0
    for nodes in lanes.values():
        for i, j in combinations(nodes, 2):
            require(abs(x[i] - x[j]) <= d['season_span'], f'season spread {i},{j}')
            rows += 1
    for s, lim in d['pool_ticks'].items():
        require(used[s] <= lim, 'season pool ' + s)
    losses = []
    for nodes in lanes.values():
        inv = 0.0
        hist = [Counter(d['profiles'][i][3]) for i in nodes]
        for cycle in range(d['cycles']):
            for k, i in enumerate(nodes):
                j = nodes[(k + 1) % len(nodes)]
                target = x[j] / d['ticks_per_pack']
                order = max(0.0, target - expected_left(inv, hist[k]))
                y = d['draws_micropacks'][i][cycle] / 10 ** 6
                if cycle >= d['warmup']:
                    loss = d['profiles'][i][2] / 100
                    losses.append(d['holding_cents'] * max(inv - y, 0) + loss * max(y - inv, 0))
                inv = max(0.0, inv - y) + order
    return (math.fsum(losses) / len(losses), dict(season_pairs=rows, pool_limits=len(used)))

def _candidate_score(d, x):
    require(type(x) is list and len(x) == size(d), 'decision vector length')
    require(all((type(v) is int and 0 <= v <= d['max_tick'] for v in x)), 'integer decision range')
    score, rows = evaluate(d, x)
    require(math.isfinite(score), 'non-finite score')
    return score
