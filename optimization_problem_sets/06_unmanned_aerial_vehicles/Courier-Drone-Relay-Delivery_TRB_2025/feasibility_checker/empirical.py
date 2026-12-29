"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0010-Meituan-courier-drone-relays' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0010-Meituan-courier-drone-relays') != 'P0010-Meituan-courier-drone-relays':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade10(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def _replay_math1(x, tr, v, name):
    w = x['job']
    f = x['fly']
    e = x['launch']
    I = x['initial']
    g = x['ground']
    l = x['latest']
    H = max(l)
    P = list((i for i in range(72) if i % 4 < 2))
    Y = list((i for i in range(72) if i % 4 >= 2))
    jobs = P + Y
    R = range(3)
    D = range(4)
    F = [(i, j) for i in P for j in Y if i // 4 == j // 4]

    def leg(i, j):
        return f[i // 4][i % 4][j % 2]

    def init(d, i):
        return e[d][2 * (i // 4) + i % 2]

    def flight(d, i, j):
        return leg(i, j) + init(d, i)
    tr = v['ground']
    air = v['flights']
    k = len(air)
    assert len(tr) == 3 and 0 <= k <= 4 and (len({a[0] for a in air}) == len({a[3] for a in air}) == k)
    assert all((0 <= o < 18 and 0 <= a <= 1 and (0 <= q <= 1) and (0 <= d <= 3) for o, a, q, d in air))
    assert name != 'nearest_only' or all((not a + q for _, a, q, _ in air))
    acts = [(4 * o + a, 4 * o + 2 + q, d) for o, a, q, d in air]
    assert sorted(sum(tr, [])) == sorted([y for i, j, d in acts for y in (i, j)])
    duty = [sum((w[u] + (g[r[j - 1]][u] if j else I[i][u]) for j, u in enumerate(r))) for i, r in enumerate(tr)]
    power = [0] * 4
    for i, j, d in acts:
        power[d] = flight(d, i, j)
    assert (max(duty) <= x['ground_budget'] or name == 'unlimited_duty') and (max(power) <= x['battery'] or name == 'unlimited_battery')
    ct = [0] * 72
    dt = [0] * 72
    for _ in range(20):
        old = ct[:]
        for i, r in enumerate(tr):
            y = 0
            for m, u in enumerate(r):
                ct[u] = max(ct[u], y + (I[i][u] if m == 0 else g[r[m - 1]][u]))
                y = ct[u] + w[u]
        for i, j, d in acts:
            dt[i] = max(init(d, i), ct[i] + w[i])
            dt[j] = dt[i] + leg(i, j)
            if name != 'removed_handoff':
                ct[j] = max(ct[j], dt[j])
        if old == ct:
            break
    assert old == ct and all((0 <= ct[u] <= l[u] and 0 <= dt[u] <= H for u in jobs))
    viol = max([dt[j] - ct[j] for j in Y],default=0)
    obj = sum(x['reward'][o] for o,a,q,d in air) - x['costC']*sum(duty) - x['costD']*sum(power)
    return locals()

def grade10(x, d):
    ns = _replay_math1(x=x, tr=d['ground'], v=d, name='native')
    req(ns['viol'] <= 0, 'handoff')
    return ns['obj']
