"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'penn_station_tlc_feeder') != 'penn_station_tlc_feeder':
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

def verify(x, sol):
    d = x['distance_metres']
    r = [None] + x['requests']
    n = len(r) - 1
    customers = range(1, n + 1)
    fleet = x['vehicles']
    K = len(fleet)
    big = max((z['a'] for z in r[1:]))
    people = sum((z['p'] for z in r[1:]))
    plan = {q['vehicle']: q for q in sol['plans']}
    assert len(plan) == len(sol['plans']) and all((0 <= k < K for k in plan))
    allstops = [i for q in sol['plans'] for i in q['stops']]
    assert sorted(allstops) == list(customers)
    served = {i: q for q in sol['plans'] for i in q['stops']}
    excess = {}
    ride = {}
    crowd = {}
    broken_down = [0, 0, 0, 0]
    rows = 0
    for i in customers:
        q = served[i]
        st = q['pickups'][str(i)]
        ride[i] = q['station'] - st
        excess[i] = max(0, ride[i] - r[i]['u'])
        crowd[i] = max(0, sum((r[j]['p'] for j in q['stops'])) - r[i]['p'] - r[i]['co_limit'])
        broken_down[2] += r[i]['p'] * r[i]['alpha'] * excess[i]
        broken_down[3] += r[i]['p'] * r[i]['co_weight'] * crowd[i]
        assert ride[i] >= 0 and excess[i] >= ride[i] - r[i]['u']
        rows += 2
    for k, cap in enumerate(fleet):
        q = plan.get(k, dict(stops=[], station=0, departure=x['ready'], pickups={}))
        seq = q['stops']
        load = sum((r[i]['p'] for i in seq))
        y = int(bool(seq))
        selected = set(zip([-1] + seq, seq + [0])) if seq else set()
        assert sum((i == -1 for i, j in selected)) == y == sum((j == 0 for i, j in selected)) and y <= 1
        assert load <= cap and load == sum((r[i]['p'] for i, j in selected if i > 0))
        assert q['departure'] >= x['ready'] and 0 <= q['station'] <= x['vehicle_deadline']
        rows += 7
        broken_down[0] += sum((d[max(i, 0)][j] for i, j in selected))
        broken_down[1] += x['activation'] * y
        t = {i: q['pickups'].get(str(i), r[i]['e']) for i in customers}
        t[0] = q['station']
        for i in customers:
            a = r[i]
            used = int(i in seq)
            assert sum((j == i for _, j in selected)) == sum((u == i for u, _ in selected)) == used
            assert crowd[i] >= load - a['p'] - a['co_limit'] - people * (1 - used)
            assert t[i] >= q['departure'] + d[0][i] - big * (1 - ((-1, i) in selected))
            assert a['e'] <= t[i] <= a['a'] - d[i][0] - a['s']
            assert t[0] <= a['a'] + big * (1 - used) and ride[i] >= t[0] - t[i] - big * (1 - used)
            rows += 7
            for j in range(n + 1):
                if i == j:
                    continue
                assert t[j] >= t[i] + d[i][j] + a['s'] - big * (1 - ((i, j) in selected))
                rows += 1
    return sum(broken_down)
