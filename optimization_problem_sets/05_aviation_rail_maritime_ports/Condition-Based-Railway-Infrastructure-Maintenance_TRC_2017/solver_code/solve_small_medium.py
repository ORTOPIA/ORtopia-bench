"""Solve the printed primary three-level problems on the repaired two-day track inputs."""

from fractions import Fraction as F
import hashlib
import sys
import json
from pathlib import Path


def strategic(d, current):
    n = d["components"]
    h = d["control_horizon"]
    p = d["prediction_horizon"]
    eta = F(d["risk_budget_numerator"], d["risk_budget_denominator"])
    slow, fast = map(F, d["mode_probabilities"])
    if not (0 < slow < 1 and 0 < fast < 1 and slow + fast == 1):
        raise ValueError("Expected two positive mutually exclusive persistent mode probabilities")
    cells = {(tuple([0] * h), 0): (F(0), ())}
    seen = []
    for j in range(n):
        options = []
        for t in range(h + 1):
            costs = []
            oks = []
            for mode in (0, 1):
                cond = current[j]
                trace = []
                for k in range(p):
                    if k == t and t < h:
                        cond = d["renewed"][j] + mode
                    else:
                        cond += d["slow_increment"][j] + mode * d["fast_extra"][j]
                    trace.append(cond)
                costs.append(
                    sum(abs(x - d["reference_condition"][j]) for x in trace)
                    + ((d["lambda"] * d["mu"] * d["cost_per_renewal"][j]) if t < h else 0)
                )
                oks.append(max(trace) <= d["condition_limits"][j])
            assert not oks[1] or oks[0]
            options.append((slow * costs[0] + fast * costs[1], oks))
        fresh = {}
        for (loads, used), (value, actions) in cells.items():
            for t, (cost, ok) in enumerate(options):
                risk = used + int(not ok[1])
                if not ok[0] or slow**risk < eta:
                    continue
                if t < h and loads[t] >= d["crew_capacity"]:
                    continue
                cap = list(loads)
                if t < h:
                    cap[t] += 1
                key = (tuple(cap), risk)
                candidate = (value + cost, actions + (t,))
                if key not in fresh or candidate < fresh[key]:
                    fresh[key] = candidate
        cells = fresh
        seen.append(len(cells))
    if not cells:
        return {"feasible": False, "dp_layer_sizes": seen}
    value, actions = min(cells.values())
    state = next(k for k, v in cells.items() if v == (value, actions))
    return dict(
        feasible=True,
        objective=value,
        actions=actions,
        joint_mass=slow ** state[1],
        crew_profile=state[0],
        dp_layer_sizes=seen,
    )


def covering(points, upper):
    points = sorted(points)
    active = []
    remaining = points[:]
    eps = F(1, 16)
    while remaining:
        start = remaining[0]
        covered = [v for v in remaining if v <= start + 25]
        end = max(start + 1, covered[-1])
        start = min(start, upper - 1)
        end = min(end, upper)
        assert 1 <= end - start <= 25 and all(start <= p <= end for p in covered)
        active.append((start, end))
        remaining = [v for v in remaining if v > end]
    assert all(a[1] + eps <= b[0] for a, b in zip(active, active[1:]))
    assert len(active) <= 3
    slots = active[:]
    for k in range(3 - len(active)):
        start = upper + eps + k * (1 + eps)
        slots.append((start, start + 1))
    return active, slots


def rail_lower_solve(d, step, subset, xs, w, day):
    upper = F(d["physical_track"]["max_km"])

    active, cl = covering([xs[j] for j in subset], upper)
    m = len(active)
    machine = d["machine"]
    mid = d["possession"]
    setup = F(mid["setup_hours"])
    eff = sum(
        (b - a) / F(machine["speed_on_kmh"]) + F(machine["on_hours"]) + F(machine["off_hours"])
        for a, b in active
    )
    travel = sum(
        (cl[j + 1][0] - cl[j][1]) / F(machine["speed_off_kmh"]) for j in range(min(m, len(cl) - 1))
    )
    estimated = eff + travel
    duration = max(F(mid["min_slot_hours"]), estimated + setup)
    assert duration <= mid["time_breaks_hours"][1] and duration > 0
    # Active service is confined to interval one. A second inactive slot
    # is strictly outside the horizon, with legal positive minimum length.
    second = F(mid["time_breaks_hours"][-1]) + F(mid["time_epsilon"])
    middle = [(F(0), duration), (second, second + mid["min_slot_hours"])]
    assert (
        middle[-1][-1]
        <= mid["time_breaks_hours"][-1] + 2 * mid["possible_slots"] * mid["min_slot_hours"]
    )
    # For any alternative with r>=1 active slots, rows (25),(29)
    # imply active length >= max(r*min_length, estimate + r*setup).
    middle_bounds = [
        max(r * mid["min_slot_hours"], estimated + r * setup)
        + r * mid["slot_weight"] * mid["slot_setup_cost"]
        for r in (1, 2)
    ]
    middle_obj = duration + mid["slot_weight"] * mid["slot_setup_cost"]
    assert middle_obj == min(middle_bounds)
    hits = [j for j in subset if any(a <= xs[j] <= b for a, b in active)]
    assert hits == subset
    # Greedy leftmost uncovered points are pairwise separated by >25.
    # At least m clusters are required for complete coverage. A plan
    # using fewer nonempty clusters must miss at least one such point.
    essential = []
    last = None
    for j in sorted(subset, key=xs.__getitem__):
        if last is None or xs[j] - last > 25:
            essential.append(j)
            last = xs[j]
    assert len(essential) == m
    reward = machine["inactive_cluster_reward"]
    total = sum(w[j] for j in subset)
    incumbent = total + (3 - m) * reward
    bounds = [
        (
            total + (3 - r) * reward
            if r >= m
            else total - sum(sorted(w[j] for j in essential)[: m - r]) + (3 - r) * reward
        )
        for r in range(4)
    ]
    bounds[0] = 3 * reward
    assert incumbent == max(bounds), (day, subset, bounds, incumbent)
    step["middle"] = dict(
        slots=middle,
        active_slots=1,
        estimated_maintenance_hours=estimated,
        objective=middle_obj,
        alternative_lower_bounds=middle_bounds,
    )
    step["low"] = dict(
        clusters=cl,
        active_clusters=m,
        required_units=subset,
        covered_units=hits,
        work_and_switch_hours=eff,
        drive_hours=travel,
        objective=incumbent,
        alternative_upper_bounds=bounds,
        separated_units=essential,
    )
    assert total > 0
    step["feedback"] = dict(
        remaining_fraction=0,
        additional_estimate=0,
        time_used=eff + travel + setup,
        slot_length=duration,
        next="apply treatment to covered units",
    )


def run_indexed_track(d):
    import itertools
    import numpy as np
    from fractions import Fraction as F
    from itertools import product

    inp = d["indexed_inputs"]
    n = d["components"]
    h = d["prediction_horizon"]
    if (
        d["control_horizon"],
        d["mode_probabilities"],
        d["lambda"],
        d["mu"],
        d["crew_capacity"],
        inp["occurrence_limit"],
        inp["reference_condition"],
    ) != (1, ["3/4", "1/4"], 1, 1, 3, 1, 0):
        raise ValueError("invalid intervention or persistent mode family")

    def column(field):
        lo, hi = inp[field]
        raw = hashlib.shake_256(
            ("rail-condition/" + str(d["metadata"]["seed"]) + "/" + field).encode()
        ).digest(n)
        return lo + np.frombuffer(raw, dtype="u1").astype(np.int32) % (hi - lo + 1)

    initial, renew, slow, extra, cost = map(
        column, ["initial", "renewed", "slow_increment", "fast_extra", "cost_per_renewal"]
    )
    limit = initial + h * (slow + extra) + slow + inp["ordinary_additional_margin"]
    flagged = inp["flagged"]
    if len(flagged) != len(set(flagged)) or any(
        type(i) is not int or not 0 <= i < n for i in flagged
    ):
        raise ValueError("invalid flagged components")
    limit[flagged] = (
        initial[flagged] + h * (slow[flagged] + extra[flagged]) + inp["flagged_limit_offset"]
    )
    ratio = F(d["risk_budget_numerator"], d["risk_budget_denominator"])
    current = initial.copy()
    ever = np.zeros(n, dtype=bool)
    days = []

    def digest(a):
        return hashlib.sha256(a.astype("<i4", copy=False).tobytes()).hexdigest()

    for day in range(d["execution_days"]):
        # Each trajectory keeps the same mode for its full prediction horizon.
        # Accumulate the original costs in quarters without floating arithmetic.
        costs = []
        faults = []
        for treated in (False, True):
            total = np.zeros(n, dtype=np.int64)
            bad = []
            for mode, weight in ((0, 3), (1, 1)):
                inc = slow + mode * extra
                cond = current
                for tick in range(h):
                    cond = renew + mode if treated and tick == 0 else cond + inc
                    total += weight * cond
                bad.append(cond > limit)
            if np.any(bad[0]):
                raise ValueError("a slow trajectory exceeds its condition tolerance")
            if treated:
                total += 4 * cost
            costs.append(total)
            faults.append(bad[1])
        difference = costs[1] - costs[0]
        shift = faults[0].astype(np.int8) - faults[1]
        start = int(faults[0].sum())
        baseline = int(costs[0].sum())
        groups = {}
        for grp in (-1, 0, 1):
            ix = np.flatnonzero(shift == grp)
            if len(ix):
                # Stable physical-index tie break of the strategic optimum.
                order = np.lexsort((ix, difference[ix]))[: d["crew_capacity"]]
                groups[grp] = ix[order].tolist()
            else:
                groups[grp] = []
        choices = []
        for ku, kn, kd in product(*(range(len(groups[j]) + 1) for j in (-1, 0, 1))):
            if ku + kn + kd > 3 or F(3, 4) ** (start + ku - kd) < ratio:
                continue
            take = groups[-1][:ku] + groups[0][:kn] + groups[1][:kd]
            objective = baseline + (sum(int(difference[i]) for i in take))
            choices.append((objective, sorted(take)))
        if not choices:
            raise ArithmeticError("no feasible renewal plan")
        best, picks = min(choices)
        risk = start - sum(int(shift[i]) for i in picks)
        if F(3, 4) ** risk < ratio:
            raise ValueError("joint condition-risk budget")
        high = dict(
            feasible=True,
            objective=str(F(best, 4)),
            renew_components=picks,
            joint_mass=str(F(3, 4) ** risk),
            crew_load=len(picks),
        )
        step = dict(day=day + 1, strategic=high, measured_mean_sha256=digest(current))
        subset = sorted(3 * j + u for j in picks for u in range(3))
        xs = {a: F(300 * a, 3 * n - 1) for a in subset}
        w = {
            a: F(int(current[a // 3])) + (F((a % 3) - 1, 4) if not ever[a // 3] else 0)
            for a in subset
        }
        if subset:
            rail_lower_solve(d, step, subset, xs, w, day)
        current = current + slow
        current[picks] = renew[picks]
        ever[picks] = True
        step["after_mean_sha256"] = digest(current)
        days.append(step)
    return dict(
        instance_id=d["metadata"]["instance_id"],
        status="certified_two_day_source_execution",
        completed_days=len(days),
        lower_call_count=sum("low" in step for step in days),
        days=days,
    )


def execution(d):
    if d.get("layout") == "indexed_single_track":
        return run_indexed_track(d)
    asset = d["physical_track"]
    units = asset["units"]
    n = d["components"]
    w = [F(v["initial_severity"]) for v in units]
    xs = [F(v["km"]) for v in units]
    upper = F(asset["max_km"])
    out = []
    for day in range(d["execution_days"]):
        mean = [
            sum(x for x, u in zip(w, units) if u["component"] == j)
            / sum(v["component"] == j for v in units)
            for j in range(n)
        ]
        high = strategic(d, mean)
        step = dict(day=day + 1, measured_mean=mean, strategic=high)
        out.append(step)
        if not high["feasible"]:
            break
        picks = {j for j, t in enumerate(high["actions"]) if t == 0}
        subset = [j for j, p in enumerate(units) if p["component"] in picks]
        if subset:
            active, cl = covering([xs[j] for j in subset], upper)
            m = len(active)
            machine = d["machine"]
            mid = d["possession"]
            setup = F(mid["setup_hours"])
            eff = sum(
                (b - a) / F(machine["speed_on_kmh"])
                + F(machine["on_hours"])
                + F(machine["off_hours"])
                for a, b in active
            )
            travel = sum(
                (cl[j + 1][0] - cl[j][1]) / F(machine["speed_off_kmh"])
                for j in range(min(m, len(cl) - 1))
            )
            estimated = eff + travel
            duration = max(F(mid["min_slot_hours"]), estimated + setup)
            assert duration <= mid["time_breaks_hours"][1] and duration > 0
            # Active service is confined to interval one. A second inactive slot
            # is strictly outside the horizon, with legal positive minimum length.
            second = F(mid["time_breaks_hours"][-1]) + F(mid["time_epsilon"])
            middle = [(F(0), duration), (second, second + mid["min_slot_hours"])]
            assert (
                middle[-1][-1]
                <= mid["time_breaks_hours"][-1] + 2 * mid["possible_slots"] * mid["min_slot_hours"]
            )
            # For any alternative with r>=1 active slots, rows (25),(29)
            # imply active length >= max(r*min_length, estimate + r*setup).
            middle_bounds = [
                max(r * mid["min_slot_hours"], estimated + r * setup)
                + r * mid["slot_weight"] * mid["slot_setup_cost"]
                for r in (1, 2)
            ]
            middle_obj = duration + mid["slot_weight"] * mid["slot_setup_cost"]
            assert middle_obj == min(middle_bounds)
            hits = [j for j in subset if any(a <= xs[j] <= b for a, b in active)]
            assert hits == subset
            # Greedy leftmost uncovered points are pairwise separated by >25.
            # At least m clusters are required for complete coverage. A plan
            # using fewer nonempty clusters must miss at least one such point.
            essential = []
            last = None
            for j in sorted(subset, key=xs.__getitem__):
                if last is None or xs[j] - last > 25:
                    essential.append(j)
                    last = xs[j]
            assert len(essential) == m
            reward = machine["inactive_cluster_reward"]
            total = sum(w[j] for j in subset)
            incumbent = total + (3 - m) * reward
            bounds = [
                (
                    total + (3 - r) * reward
                    if r >= m
                    else total - sum(sorted(w[j] for j in essential)[: m - r]) + (3 - r) * reward
                )
                for r in range(4)
            ]
            bounds[0] = 3 * reward
            assert incumbent == max(bounds), (day, subset, bounds, incumbent)
            step["middle"] = dict(
                slots=middle,
                active_slots=1,
                estimated_maintenance_hours=estimated,
                objective=middle_obj,
                alternative_lower_bounds=middle_bounds,
            )
            step["low"] = dict(
                clusters=cl,
                active_clusters=m,
                required_units=subset,
                covered_units=hits,
                work_and_switch_hours=eff,
                drive_hours=travel,
                objective=incumbent,
                alternative_upper_bounds=bounds,
                separated_units=essential,
            )
            assert total > 0
            step["feedback"] = dict(
                remaining_fraction=0,
                additional_estimate=0,
                time_used=eff + travel + setup,
                slot_length=duration,
                next="apply treatment to covered units",
            )
        for j, u in enumerate(units):
            c = u["component"]
            w[j] = F(d["renewed"][c]) if j in subset else w[j] + d["slow_increment"][c]
        step["after_measurement"] = list(w)
    return {
        "instance_id": d["metadata"]["instance_id"],
        "days": out,
        "completed_days": sum(r["strategic"]["feasible"] for r in out),
        "lower_call_count": sum("low" in r for r in out),
        "status": "certified_two_day_source_execution",
    }


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes()
    packet = dict(
        schema_version="benchmark.template.v1",
        problem_id="P0478",
        instance_sha256=hashlib.sha256(raw).hexdigest(),
        decisions=execution(json.loads(raw)),
    )
    Path(sys.argv[2]).write_text(json.dumps(packet, default=str), encoding="utf8")
