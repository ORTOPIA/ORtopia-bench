"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0409-Zurich-VBZ-4-13-Sunday-2017') != 'P0409-Zurich-VBZ-4-13-Sunday-2017':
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
import itertools, collections

def verify(I, S):
    R = I['original_input']
    H = I['network_end_minute']
    T = sum(R['time_period_duration'].values())
    keys = R['K']
    lines = R['L']
    deps = R['D']
    T0 = I['turnaround_minutes']
    slot = ['Aup', 'Bup', 'Bdown', 'Adown']
    service = [slot[:2], slot[2:]]
    z = S['z']
    assign = S['r']
    fleet = sum(z)
    assert H == 480 and T == 420 and (len(lines) == len(deps) == 2)
    native = set()
    for line in lines:
        v = R['line_travel_time'][line]
        eta = I['depot_access_minutes'][line]
        specs = [('wait', s, s, 1, H) for s in slot]
        specs += [('service', u, w, v, T) for u, w in service] + [('turn', 'Bup', 'Bdown', T0, H), ('turn', 'Adown', 'Aup', T0, H), ('pull_out', 'd1', 'Aup', eta, T), ('pull_out', 'd2', 'Bdown', eta, T), ('pull_in', 'Adown', 'd1', eta, H), ('pull_in', 'Bup', 'd2', eta, H)]
        for op, u, w, dt, last in specs:
            for x in range(min(last, H - dt + 1)):
                native.add((line, op, u, w, x, x + dt))
    chosen = list(map(tuple, S['active_arcs']))
    assert len(chosen) == len(set(chosen)) and set(chosen) <= native
    bal = collections.Counter()
    fin = collections.Counter()
    count = collections.Counter()
    head = collections.defaultdict(list)
    for line, op, u, w, start, end in chosen:
        if u in slot:
            bal[line, u, start] += 1
        if w in slot:
            bal[line, w, end] -= 1
        if op == 'pull_out':
            fin[line, u, start] += 1
        if op == 'pull_in':
            fin[line, w, end] -= 1
        if op == 'service':
            i = 0 if u == slot[0] else 1
            count[line, i, start // 60] += 1
            for typ, time in [('start', start), ('end', end)]:
                head[line, i, typ].append(time)
    assert all((bal[line, s, t] == 0 for line, s, t in itertools.product(lines, slot, range(H + 1))))
    for line in lines:
        for k, dep in enumerate(deps):
            n = assign[line][k]
            assert isinstance(n, int) and n >= 0
            debt = 0
            for t in range(H + 1):
                debt += fin[line, dep, t]
                assert debt <= n
            assert debt == 0
        for i, typ, t in itertools.product(range(2), ['start', 'end'], range(H + 1)):
            assert sum((t <= x < t + math.ceil(R['min_headway'][line] / 60) for x in head[line, i, typ])) <= 1
    for k, dd in enumerate(deps):
        assert isinstance(z[k], int) and sum((assign[line][k] for line in lines)) <= z[k] <= R['c_d'][dd]
    assert fleet <= sum(R['c_d'].values())
    dev = sum((abs(count[line, i, j] - R['expected_frequency'][line][k]) for line, i in itertools.product(lines, range(2)) for j, k in enumerate(keys)))
    return fleet + dev
