"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'lockernyc_mobile_pickups') != 'lockernyc_mobile_pickups':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


def evaluate(a, out):
    assert set(out) <= {'routes', 'initial_cost', 'objective', 'certificate', 'solver_elapsed_seconds'}
    assert isinstance(out['routes'], list) and all((type(seq) is list and all((type(v) is list and len(v) == 2 and all((type(j) is int for j in v)) for v in seq)) for seq in out['routes']))
    ts = {t['id']: t for t in a['site_hour_tasks']}
    D = a['road_quarter_km']
    hub = a['depot']
    visits = []
    distance = penalty = rounds = 0
    loads = []
    last_return = []
    for seq in out['routes']:
        assert seq[0] == [0, 0] and seq[-1][0] == 0 and (len(seq) >= 3)
        load = 0
        prev = hub
        ready = 0
        for pos, (u, clock) in enumerate(seq[1:], 1):
            loc = ts[u]['site'] if u else hub
            leg = D[prev][loc]
            assert type(clock) is int and clock >= ready + leg / a["speed_quarter_km_per_minute"]
            distance += leg
            prev = loc
            ready = clock
            if u:
                visits.append(u)
                t = ts[u]
                load += t['parcels']
                assert 0 < load <= a['round_capacity']
                ready += t['service']
                penalty += max(0, t['early'] - clock, clock - t['late'])
            else:
                assert load > 0
                loads.append(load)
                rounds += 1
                load = 0
        last_return.append(seq[-1][1])
    assert sorted(visits) == list(ts)
    k = len(last_return)
    assert 1 <= k <= a['fleet_limit']
    wf,wd,wp=a['weights']
    assert min(wf,wd,wp)>0 and a['speed_quarter_km_per_minute']>0
    objective = wd*distance + wp*penalty + wf*k*a['fixed_cost']
    if 'objective' in out:
        assert out['objective'] == objective
    return objective
