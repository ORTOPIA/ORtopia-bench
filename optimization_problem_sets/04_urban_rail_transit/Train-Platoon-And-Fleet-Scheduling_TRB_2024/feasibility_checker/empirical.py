"""Independent primal checks for the registered empirical instance."""
import json
import math
from collections import defaultdict
from fractions import Fraction
from itertools import accumulate, combinations


def evaluate(model, solution):
    rows = solution["trips"]
    routes = [model["routes"][t["route"]] for t in model["trips"]]
    assert isinstance(rows, list) and len(rows) == len(routes), "Expected one record per trip"
    arrivals = [r["station_arrivals"] for r in rows]
    sizes = [r["formation"] for r in rows]
    horizon, period = model["H"], model["period_seconds"]
    clearance, big_m = model["minimal_clearance_seconds"], model["M"]
    resources, starts, ends, boarding = (defaultdict(list) for _ in range(4))
    rates = {key: list(map(Fraction, rates)) for key, rates in model["od_volume_per_quarter"].items()}
    totals = {key: [Fraction(0), *accumulate(r)] for key, r in rates.items()}

    for k, route in enumerate(routes):
        row, times, size = rows[k], arrivals[k], sizes[k]
        assert type(size) is int and size in model["unit_options"], "Invalid formation"
        assert isinstance(times, list) and len(times) == len(route), "Wrong stop count"
        if "origin_time" in row:
            assert type(row["origin_time"]) is int and row["origin_time"] == times[0], "Origin time mismatch"
        starts[route[0]].append(k)
        ends[route[-1]].append(k)
        pos = {stop: i for i, stop in enumerate(route)}
        loads = [Fraction(0)] * len(route)
        expected = {key for key in rates for o, d in [key.split("-")] if o in pos and d in pos and pos[o] < pos[d]}
        assert isinstance(row["boardings"], dict) and row["boardings"].keys() == expected, "Wrong OD set"
        if "waiting" in row:
            assert isinstance(row["waiting"], dict) and row["waiting"].keys() == expected, "Wrong waiting OD set"
        for key, value in row["boardings"].items():
            assert type(value) in (str, int, float), "Invalid boarding quantity"
            count = Fraction(value)
            o, d = key.split("-")
            for h in range(pos[o], pos[d]):
                loads[h] += count
            boarding[key].append((k, times[pos[o]] + model["dwell_seconds"], count))
        assert max(loads) <= size * model["unit_capacity_planning"] + 1e-6, "Capacity exceeded"
        for j, station in enumerate(route):
            t = times[j]
            if j + 1 < len(route):
                resource = station, route[j+1]
                duration = model["segment_duration_seconds"]["-".join(resource)]
                assert t + duration == times[j+1], "Inconsistent running times"
            else:
                resource = station, "terminal"
                duration = model["terminal_segment_duration_seconds"]
            assert type(t) is int and 1 <= t <= horizon - duration, "Arrival outside horizon"
            resources[resource].append((t, t+duration))

    for intervals in resources.values():
        for (a, b), (c, d) in combinations(intervals, 2):
            assert min(b+clearance-c, d+clearance-a) <= 0, "Clearance violated"
            assert max(b+clearance-c, d+clearance-a) <= big_m, "Precedence bound violated"
    for station, group in starts.items():
        for i, j in combinations(group, 2):
            gap = abs(arrivals[i][0] - arrivals[j][0])
            assert 1 <= gap < big_m, "Departure order violated"
        for i in group:
            stock = model["initial_pool_units"][station]
            for j in ends[station]:
                release = (arrivals[j][-1] + model["uncoupling_seconds"] * (sizes[j]-1)
                           + model["turnaround_seconds"] + model["coupling_seconds"] * (sizes[i]-1))
                gap = release - arrivals[i][0]
                assert abs(gap) <= big_m, "Turnaround bound violated"
                if gap <= 0:
                    stock += sizes[j]
            stock -= sum(sizes[j] for j in group if arrivals[j][0] < arrivals[i][0])
            assert stock >= sizes[i], "Insufficient fleet"

    objective = Fraction(0)
    for key, events in boarding.items():
        prev, boarded = -1, Fraction(0)
        for k, t, count in events:
            assert prev < t <= horizon, "Invalid OD departure order"
            prev = t
            p, sec = divmod(t, period)
            demand = totals[key][p] + (rates[key][p] * sec / period if sec else 0)
            waiting = demand - boarded
            assert -1e-7 <= count <= waiting + 1e-7, "Boardings outside available demand"
            if "waiting" in rows[k]:
                assert abs(waiting - Fraction(rows[k]["waiting"][key])) <= 1e-6, "Waiting count mismatch"
            if waiting - count > 1e-9:
                objective += waiting - count
            boarded += count
    return objective



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0151-DLR-BANK-LEWISHAM-2023') != 'P0151-DLR-BANK-LEWISHAM-2023':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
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
