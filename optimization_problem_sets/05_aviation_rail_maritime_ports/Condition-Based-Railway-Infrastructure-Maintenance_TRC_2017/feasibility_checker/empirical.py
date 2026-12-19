"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0478-Geo047A-integrated-track-v2') != 'P0478-Geo047A-integrated-track-v2':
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
from fractions import Fraction as F

def net(z, n):
    if n == 0:
        return 0
    p = 40 + 12 * z
    return 36 + (p * n if n <= 3 else 210 + p * (n - 3))

def transition(x, h, z, r):
    if z == 0:
        return (x + r, h)
    if z == 1:
        return (350 + x // 4 + 80 * h + r // 4, h + 1)
    return (200 + r // 5, 0)

def layout(d, a, slots, row):
    fail_if(type(slots) != list or len(slots) > 2, f'possessions row {row}')
    seen = [0] * 19
    available = [0] * 3
    old = -1
    last = -10
    cost = 0
    for b, slot in enumerate(slots):
        array(slot, 4, 'slot')
        t, e, z, pieces = slot
        array([t, e, z], 3, 'clock', 0, 440)
        fail_if(z not in (1, 2), 'job type')
        window = 0 if e <= 213 else 1
        fail_if(e - t < 65 or window <= old or t < last + 10 or (window == 1 and t < 227), 'access window')
        old = window
        last = e
        fail_if(type(pieces) != list or not 1 <= len(pieces) <= 4, 'piece count')
        active = 0
        end = None
        work = 250
        for pair in pieces:
            array(pair, 2, 'stretch', 0, 71)
            l, r = pair
            fail_if(not 1 <= r - l <= 6 or (end is not None and l <= end), 'stretch geometry')
            if end is not None:
                work += 12 * (l - end)
            work += 25 * (40 + 12 * z * (r - l))
            end = r
            hits = [j for j, u in enumerate(d['units']) if 2 * l <= 2 * u['id'] - 1 <= 2 * r]
            fail_if(not hits, 'empty stretch')
            for j in hits:
                fail_if(seen[j] or a[j] != z, f'wrong coverage {row}')
                active += 1
                seen[j] = z
        fail_if(active > 3, 'crew batch')
        work += 12 * (72 - end)
        fail_if(work > 25 * (e - t), 'machine clock')
        cost += 25 * (18 + (1 + window) * (e - t) + len(pieces)) + work
        available[z] += e - t - 10
    fail_if(seen != a, f'uncovered action row {row}')
    for z in (1, 2):
        fail_if(available[z] < net(z, a.count(z)), 'forecast reserve')
    return cost

def fail_if(bad, msg):
    if bad:
        raise ValueError(msg)

def array(xs, n, msg, lo=None, hi=None):
    fail_if(type(xs) != list or len(xs) != n, msg + ' length')
    if lo is not None:
        fail_if(any((type(x) != int or not lo <= x <= hi for x in xs)), msg + ' integer domain')

def evaluate(d, s):
    A = s['actions']
    U = d['units']
    slots = s['possessions']
    n = len(U)
    off = d['stage_offsets']
    array(A, off[-1], 'actions')
    array(slots, off[-1], 'possessions')
    for k, a in enumerate(A):
        array(a, n, f'actions row {k}', 0, 2)
    last = [[0] * n, [0] * n, [0] * n]
    frontier = [([(u['con'], u['aux']) for u in U], True, last)]
    charges = [layout(d, a, slots[row], row) for row, a in enumerate(A)]
    cost = 0
    fee = 0
    good = 0
    for stage in range(6):
        next_nodes = []
        for k, (state, ok, (prev, tamps, renewals)) in enumerate(frontier):
            if stage < 5:
                row = off[stage] + k
                a = A[row]
                fee += charges[row] * 5 ** (6 - stage)
                fail_if(sum((d['work'][z] for z in a)) > d['available'], f'crew row {row}')
                fail_if(any((p == z == 1 for p, z in zip(prev, a))), f'spacing row {row}')
                counts = [v + int(z == 1) for v, z in zip(tamps, a)]
                full = [v + int(z == 2) for v, z in zip(renewals, a)]
                fail_if(max(counts) > 2, f'tamping count row {row}')
                fail_if(max(full) > 1, f'renewal count row {row}')
            else:
                a = [0] * n
            price = 4 * sum((d['gamma'][z] for z in a))
            for r in range(5):
                nxt = [transition(v, h, a[j], U[j]['drift'][r]) for j, (v, h) in enumerate(state)]
                cost += (sum((v for v, h in nxt)) + price) * 5 ** (5 - stage)
                safe = ok and all((v <= d['limit'] for v, h in nxt))
                if stage == 5:
                    good += int(safe)
                else:
                    next_nodes.append((nxt, safe, (a, counts, full)))
        frontier = next_nodes
    prob = F(good, 5 ** 6)
    fail_if(prob < F(d['eta']), f'joint risk {prob}')
    expected = F(cost * 25 + fee, 5 ** 6 * 25000)
    return dict(objective=round(float(expected), 9))

def _candidate_score(d, v):
    return evaluate(d, v)['objective']
