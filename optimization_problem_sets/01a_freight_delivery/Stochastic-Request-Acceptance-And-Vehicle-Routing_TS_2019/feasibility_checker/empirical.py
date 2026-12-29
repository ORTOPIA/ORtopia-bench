"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'manhattan_pothole_dispatch') != 'manhattan_pothole_dispatch':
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

def verify(ins, sol):
    points = ins['coordinates_e5']
    early = set(ins['early'])
    anchors = [0, *sorted(early)]
    assert ins['waiting_unit_minutes'] == 1 and ins['service_minutes'] > 0 and ins.get('metres_per_minute',200)>0

    def time_arc(a, b):
        if a == b:
            return 0
        lat0, lon0 = points[a]
        lat1, lon1 = points[b]
        meters100 = 111 * abs(lat0 - lat1) + 84 * abs(lon0 - lon1)
        unit=100*ins.get('metres_per_minute',200)
        return -(-meters100 // unit) + ins['service_minutes'] * (a != 0)
    seen_rules = {}

    def rule(state, action):
        if state in seen_rules:
            assert seen_rules[state] == action
        seen_rules[state] = action

    def movement(loc, dest, assigned, t):
        assert dest != loc and dest in assigned | {0} and (dest != 0 or not assigned - {loc})
        return (dest, assigned - {loc}, t + time_arc(loc, dest))
    T = ins['shift_minutes']
    release = ins['release_minute']
    budget = T - release
    route = sol['early_route']
    assert route[0] == 0 and route[-1] == sol['anchor']
    assign = {tuple(k): set(v) for k, v in sol['assignments']}
    nextstop = {(loc, tuple(rem)): v for loc, rem, v in sol['next_moves']}
    assert len(assign) == len(sol['assignments']) and len(nextstop) == len(sol['next_moves'])
    offers = rejected_days = full = arrivals = 0
    singleton_hops = 0
    maxreturn = 0
    daily = []
    for c in ins['scenarios']:
        loc = 0
        t = 0
        pending = set(early)
        for nxt in route[1:]:
            rule((loc, t, tuple(sorted(pending)), ()), ((), nxt))
            loc, pending, t = movement(loc, nxt, pending, t)
        assert t == sol['early_arrival_minute'] <= release and pending == ({loc} if loc else set())
        while t < release:
            rule((loc, t, tuple(sorted(pending)), ()), ((), loc))
            t += 1
        reported = tuple(c['late'])
        selected = assign[reported]
        assert selected <= set(reported) and (not set(reported) & (early | {0}))
        first = True
        visited = set()
        while True:
            outstanding = pending | selected if first else pending
            rem = outstanding - {loc}
            nxt = nextstop[loc, tuple(sorted(rem))] if rem else 0
            rule((loc, t, tuple(sorted(pending)), reported if first else ()), (tuple(sorted(selected)) if first else (), nxt))
            first = False
            if loc == 0 and (not rem):
                assert not outstanding
                break
            if loc in selected:
                visited.add(loc)
            loc, pending, t = movement(loc, nxt, outstanding, t)
            arrivals += 1
            assert t <= T
            if loc == 0:
                break
        assert loc == 0 and (not pending) and (visited == selected) and (t <= T)
        maxreturn = max(t, maxreturn)
        offers += len(reported)
        daily.append(len(visited))
        rejected_days += len(visited) < len(reported)
        full += len(visited) == len(reported)
    return sum(daily) / len(daily)
