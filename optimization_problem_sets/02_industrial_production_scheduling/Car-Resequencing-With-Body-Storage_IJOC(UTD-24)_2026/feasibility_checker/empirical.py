"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='I012' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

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

def verify(native, sol):

    def check(test, reason):
        if not test:
            raise ValueError(reason)
    alpha, beta, gamma = native['weights']
    demand = native['demand']
    nb, nm, nj = (len(demand), len(demand[0]), len(demand[0][0]))
    quota = {(b + 1, m + 1, j + 1): t for b, items in enumerate(demand) for m, qty in enumerate(items) for j, t in enumerate(qty)}
    n = sum(quota.values())
    nl = native['lanes']
    q = native['lane_capacity']
    c = native['max_color_run']
    opt = {(j + 1, w + 1): flag for j, v in enumerate(native['requirements']) for w, flag in enumerate(v)}
    opcounts = [F(*a) * n for a in native['rates']]
    u = sol['upstream']
    l = sol['lanes']
    p = sol['positions']
    exits = sol['exit_at']
    check(all((len(x) == n for x in (u, l, p, exits))), 'length')
    check(all((isinstance(t, list) and len(t) == 3 and all((type(v) is int for v in t)) and (tuple(t) in quota) for t in u)), 'upstream types')
    check(all((type(v) is int and 1 <= v <= nl for v in l)), 'lane indices')
    check(all((type(v) is int and 1 <= v <= n for v in p)), 'positions')
    check(all((type(v) is int and 0 <= v <= i + 1 for i, v in enumerate(exits))), 'exit encoding')
    rows = Counter()

    def row(group, ok):
        check(ok, 'CF failed: ' + group)
        rows[group] += 1
    body = [v[0] for v in u]
    color = [v[1] for v in u]
    cfg = [v[2] for v in u]
    f = [int(a != b) for a, b in zip(body, body[1:])]
    g = [int(a != b) for a, b in zip(color, color[1:])]
    counts = Counter(map(tuple, u))
    for triplet in u:
        row('2', sum((tuple(triplet) == k for k in quota)) == 1)
    for k, v in quota.items():
        row('3', counts[k] == v)
    for i in range(n - c):
        for m in range(1, nm + 1):
            row('4', color[i:i + c + 1].count(m) <= c)
    for i in range(n - 1):
        for b in range(1, nb + 1):
            row('5', f[i] >= int(body[i] == b) - int(body[i + 1] == b))
        for m in range(1, nm + 1):
            row('6', g[i] >= int(color[i] == m) - int(color[i + 1] == m))
    I = range(n)
    L = range(1, nl + 1)
    J = range(1, nj + 1)
    for i in I:
        row('7', sum((l[i] == t for t in L)) == 1)
        row('8', sum((p[i] == v + 1 for v in I)) == 1)
        row('9', p.count(i + 1) == 1)
    for i in I:
        for k in range(i + 1, n):
            for t in L:
                for cut in range(1, n + 1):
                    row('10', int(p[i] >= cut) + int(p[k] <= cut) + int(l[i] == t) + int(l[k] == t) <= 3)
    for v in I:
        for k in range(v):
            for i in range(v, n):
                previously = exits[k:i].count(k + 1)
                for t in L:
                    row('11', int(l[k] == t) + int(l[v] == t) + int(exits[i] == v + 1) - 2 <= previously)
    for i in I:
        row('12', sum((exits[i] == v + 1 and l[v] == t for v in range(i + 1) for t in L)) <= 1)
        row('13', exits[i:].count(i + 1) <= 1)
        own = int(exits[i] == i + 1)
        row('14', p[i] >= (1 - own) * (i + 1) + 1)
        if i:
            completed = sum((v > 0 for v in exits[:i]))
            row('15', p[i] >= 1 + completed - n * (1 - own))
            row('16', p[i] <= 1 + completed + n * (1 - own))
        for v in range(i):
            row('17', p[i] - p[v] >= 1 - n * (1 - int(exits[i] == v + 1)))
        for t in L:
            row('18', l[:i + 1].count(t) - sum((e > 0 and l[e - 1] == t for e in exits[:i + 1])) <= q)
            row('19', int(l[i] == t) * exits[i:].count(i + 1) <= int(l[i] == t))
    downstream = [cfg[p.index(v + 1)] for v in I]
    for i in I:
        for j in J:
            chi = int(cfg[i] == j)
            row('20a', chi == sum((tuple(u[i]) == (b, m, j) for b in range(1, nb + 1) for m in range(1, nm + 1))))
            for v in I:
                selected = int(p[i] == v + 1)
                s = int(selected and chi)
                row('20b', s <= selected)
                row('20c', s <= chi)
                row('20d', s >= selected + chi - 1)
    dev = 0
    for v in I:
        for w, count in enumerate(opcounts, 1):
            delta = n * sum((opt[j, w] for j in downstream[:v + 1])) - (v + 1) * count
            u_numer = abs(delta)
            row('21a', u_numer >= delta)
            row('21b', u_numer >= -delta)
            dev += u_numer
    queues = {t: [] for t in L}
    high = [0] * nl
    emitted = []
    for ii, exit_car in enumerate(exits, 1):
        queues[l[ii - 1]].append(ii)
        if exit_car:
            bucket = queues[l[exit_car - 1]]
            check(bucket and bucket.pop(0) == exit_car, 'FIFO exit head')
            emitted.append(exit_car)
        for t in L:
            high[t - 1] = max(high[t - 1], len(queues[t]))
    interleaved = len(emitted)
    for car in sorted((v for queue in queues.values() for v in queue), key=lambda v: p[v - 1]):
        check(queues[l[car - 1]].pop(0) == car, 'FIFO head in final drain')
        emitted.append(car)
    check([p[v - 1] for v in emitted] == list(range(1, n + 1)) and max(high) <= q, 'physical sequence/capacity')
    return alpha * sum(f) + beta * sum(g) + F(gamma * dev, n)
