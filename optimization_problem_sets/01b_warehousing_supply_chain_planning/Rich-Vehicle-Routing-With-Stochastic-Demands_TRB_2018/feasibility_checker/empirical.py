"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'portugal_sensor_waste') != 'portugal_sensor_waste':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions,instance.parent)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction as F
import gzip
import hashlib

def evaluate(par, s, base):
    assert set(s) <= {'trips_by_truck', 'status', 'global_optimality_proved', 'iterations', 'objective_eur'}
    assert type(s['trips_by_truck']) is list and all((type(tours) is list and all((type(tour) is list and all((type(i) is int for i in tour)) for tour in tours)) for tours in s['trips_by_truck']))

    def checked(name, digest):
        path = base / name
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise NotImplementedError('Missing or mismatched registered file ' + name)
        return path.read_bytes()
    P = json.loads(checked('cohort.json', '08d1ad6f144b41da62a918b6d3ddc213b6f97135ca54bc9f45a84c0e65b8cb3a'))['points']
    rd = json.loads(gzip.decompress(checked('roads.json.gz', '0c6d985cdfbc65f96cdd8a7dbdb32b9e31262b177c2921c2086499d929961248')))
    dm = rd['distance_dm']
    ds = rd['duration_ds']
    n = len(P)
    ID = [None] + [x['id'] for x in P]
    cap = par['capacity_loose_l']
    K = par['truck_count']
    H = 10 * par['shift_seconds']
    bs = 10 * par['bin_service_seconds']
    un = 10 * par['unload_seconds']
    assert (cap, K, H) == (20000, 2, 162000)
    assert all(type(q) is int and q > 0 for q in [bs,un]) and par['disposal_occurrences_per_truck']==22
    assert par['depot_and_disposal_lat_lon'] == [39.31963,-8.92405] and 0 <= F(par['psi']) <= 1
    assert par['forecast'] == 'independent draws from each bin-specific nonnegative uncensored daily increment histogram'
    fixed, km, hour, emergency, overflow = (F(par[a+'_eur']) for a in ['fixed','per_km','per_hour','emergency','overflow'])
    assert min(fixed,km,hour,emergency,overflow)>0
    assert par['periods'] == [0] and par['regular_level_fraction'] == [1] and (par['visit_patterns'] == [[], [0]]) and (not par['terminal_regular_visits'])
    picked = set()
    loads = []
    truck_times = []
    total_dm = 0
    inventory = []
    positive_risk = 0
    means = []
    volume = []
    off = []
    on = []
    must = []
    for point in P:
        f = point['fill_pct']
        room = 100 - f
        h = {int(k): v for k, v in point['increment_pct_counts'].items()}
        assert all((0 <= k < 100 and v > 0 for k, v in h.items()))
        dist = {k: F(v, sum(h.values())) for k, v in h.items()}
        means.append(sum((k * v for k, v in dist.items())))
        volume.append(point['capacity_l'] * f // 100)
        if f == 100:
            off.append(overflow + emergency)
            on.append(overflow)
        else:
            off.append((overflow + emergency) * sum((v for k, v in dist.items() if k >= room)))
            on.append(F(0))
        positive_risk += off[-1] > on[-1]
        must.append(room < means[-1])
    assert len(s['trips_by_truck']) <= K
    for tours in s['trips_by_truck']:
        assert tours and len(tours) <= par['disposal_occurrences_per_truck']
        tm = 0
        for tour in tours:
            assert tour
            kpath = [0] + [ID.index(x) for x in tour] + [0]
            load = 0
            for i, j in zip(kpath, kpath[1:]):
                tm += ds[i][j]
                total_dm += dm[i][j]
                if j:
                    assert j not in picked
                    picked.add(j)
                    load += volume[j - 1]
                    assert load <= cap
                    tm += bs
                else:
                    tm += un
            loads.append(load)
        assert tm <= H
        truck_times.append(tm)
    for i, p in enumerate(P):
        end = p['capacity_l'] * (100 - p['fill_pct'] - means[i]) / 100 + (volume[i] if i + 1 in picked else 0)
        assert end >= 0 and (not must[i] or i + 1 in picked)
        inventory.append(end)
    rc = fixed * len(truck_times) + sum(truck_times) * hour / 36000 + total_dm * km / 10000
    risk = sum((on[i] if i + 1 in picked else off[i] for i in range(n)))
    objective = rc + risk
    if 'objective_eur' in s:
        assert abs(float(objective) - s['objective_eur']) < 1e-07
    return objective
