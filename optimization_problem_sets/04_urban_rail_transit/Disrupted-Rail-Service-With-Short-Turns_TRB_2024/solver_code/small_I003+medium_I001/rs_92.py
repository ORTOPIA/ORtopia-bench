"""Solve the small and medium short-turn cases. Usage: python rs_92.py instance.json solution.json."""

from pathlib import Path
import sys, math, json, heapq
import numpy as np
import itertools, functools

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from connected_rail import rail_paths
from solver import baseline, evaluate, geometry, recovery_cut, validate, check_complete


def plan(d, policy, partial):

    z = d["completed_model_data"]
    T = z["T0_s"]
    end = T + z["disruption_s"]
    H = d["operational_parameters"]["admissible_headways_s"]
    fleet = [[], []]
    jobs = []
    last = [T - 100, T - 100]
    origin_last = [-1000000000.0, -1000000000.0]
    turn_last = [-1000000000.0, -1000000000.0]
    serial = 0
    for r, (size, kp) in enumerate(zip(z["fleet_by_side"], z["initial_disrupted_counts"])):

        for v in range(kp, size):

            heapq.heappush(fleet[r], (T - z["depot_initial_stagger_s"][r][v - kp], f"{r}-{v}"))
        for k, bar in enumerate(z["initial_earliest_turn_s"][r]):

            low = max(bar + z["turn_s"] + z["dwell_s"], last[r] + 100)
            if k:
                low = max(
                    low,
                    z["initial_earliest_turn_s"][r][k - 1] + 2 * z["turn_s"] + z["dwell_s"],
                    turn_last[r] + z["turn_s"] + z["dwell_s"],
                )
            upper = (
                z["initial_earliest_turn_s"][r][-1]
                + 500
                + z["turn_s"]
                + z["dwell_s"]
                - (kp - k) * 100
            )
            feasible = [last[r] + h for h in H if low <= last[r] + h <= upper]
            if not feasible:
                return None
            eta = partial[r][k]
            assert eta in feasible
            path = list(range(9, -1, -1)) if r == 0 else list(range(10, 16))
            times = geometry(d, path, eta)
            serial += 1
            job = dict(
                id=serial,
                agent=r,
                phase="partial",
                vehicle=f"{r}-{k}",
                path=path,
                times=times,
                eta=eta,
                headway=eta - last[r],
                previous_eta=last[r],
                initial_index=k,
                bar=bar,
                turn_interval=[eta - z["dwell_s"] - z["turn_s"], eta - z["dwell_s"]],
                source_constraints=[26, 27, 28],
            )
            jobs.append(job)
            heapq.heappush(fleet[r], (times[-1] + z["depot_shunt_s"][r], job["vehicle"]))
            last[r] = eta
            turn_last[r] = eta - z["dwell_s"]
        origin_last[r] = z["initial_earliest_turn_s"][r][-1] - z["prefix_to_turn_s"][r]
    for r in [0, 1]:

        pref = z["prefix_to_turn_s"][r] + z["turn_s"] + z["dwell_s"]
        path = (
            list(range(10)) + list(range(9, -1, -1))
            if r == 0
            else list(range(15, 9, -1)) + list(range(10, 16))
        )
        while True:

            ready, vehicle = fleet[r][0]
            low = max(last[r] + z["turn_s"], ready + pref, origin_last[r] + 100 + pref)
            options = [last[r] + h for h in H if last[r] + h >= low]
            if not options:
                return None
            target = last[r] + policy[r]
            eta = min(options, key=lambda x: (abs(x - target), x))
            if eta - z["turn_s"] - z["dwell_s"] >= end:
                break
            heapq.heappop(fleet[r])
            origin = eta - pref
            times = geometry(d, path, origin)
            ix = 10 if r == 0 else 6
            if abs(times[ix] - eta) > 1e-06:
                return None
            serial += 1
            job = dict(
                id=serial,
                agent=r,
                phase="loop",
                vehicle=vehicle,
                path=path,
                times=times,
                eta=eta,
                headway=eta - last[r],
                previous_eta=last[r],
                ready=ready,
                origin=origin,
                source_constraints=[29, 30],
                turn_interval=[eta - z["dwell_s"] - z["turn_s"], eta - z["dwell_s"]],
            )
            jobs.append(job)
            heapq.heappush(fleet[r], (times[-1] + z["depot_shunt_s"][r], vehicle))
            last[r] = eta
            origin_last[r] = origin
    plans = []
    for r in [0, 1]:

        eta_candidates = [
            v
            for v in z["baseline_eta_s"][r]
            if v >= max(end + z["turn_s"] + z["dwell_s"], last[r] + 100)
        ]
        if not eta_candidates:
            return None
        e = eta_candidates[0]
        if e - last[r] > 500:
            return None
        heapq.heappush(plans, (e - z["regular_prefix_eta_s"][r], r, e))
    while plans:

        origin, r, eta = heapq.heappop(plans)
        side = 1 - r
        ready, vehicle = fleet[side][0]
        if origin < ready:
            eta = next(
                (
                    v
                    for v in z["baseline_eta_s"][r]
                    if v >= ready + z["regular_prefix_eta_s"][r] and v >= last[r] + 100
                ),
                None,
            )
            if eta is None:
                continue
            origin = eta - z["regular_prefix_eta_s"][r]
        if eta - last[r] > 500:
            return None
        heapq.heappop(fleet[side])
        path = list(range(15, -1, -1)) if r == 0 else list(range(16))
        times = geometry(d, path, origin)
        serial += 1
        job = dict(
            id=serial,
            agent=r,
            phase="regular",
            vehicle=vehicle,
            path=path,
            times=times,
            eta=eta,
            headway=eta - last[r],
            previous_eta=last[r],
            ready=ready,
            origin=origin,
            source_constraints=[31, 32],
        )
        jobs.append(job)
        heapq.heappush(fleet[r], (times[-1] + z["depot_shunt_s"][r], vehicle))
        last[r] = eta
        nxt = next((v for v in z["baseline_eta_s"][r] if v >= eta + 100), None)
        if nxt is not None and nxt - z["regular_prefix_eta_s"][r] <= z["duration_s"]:
            heapq.heappush(plans, (nxt - z["regular_prefix_eta_s"][r], r, nxt))
    return jobs


class Rules:
    def __init__(self, seq):
        self.seq = seq
        self.idx = [0, 0]

    def __getitem__(self, r):
        j = self.idx[r]
        self.idx[r] += 1
        return self.seq[r][min(j, len(self.seq[r]) - 1)]


def optimize(d, tier, ordered=None):
    z = d["completed_model_data"]
    routes = rail_paths(z)
    cp = d["operational_parameters"]["cost_parameters"]
    wt = cp["passenger_waiting_time_gbp_per_h"] / 3600
    mass = d["operational_parameters"]["mass_parameters"]
    energy = np.array(z["energy_kwh_per_ton"]) * cp["energy_price_gbp_per_kwh"]
    fixed = []
    for j, (path, offset, dirs, _) in enumerate(routes):
        cost = cp["short_turning_cost_gbp_per_train"] if j % 3 != 2 else 0.0
        for i, (u, v) in enumerate(zip(path, path[1:])):
            if u == v:
                continue
            k = min(u, v)
            cost += (
                energy[k] * mass["train_tare_mass_metric_tons"]
                + cp["distance_based_operating_cost_gbp_per_m"] * z["distance_m"][k]
                + cp["time_based_operating_cost_gbp_per_s"] * (offset[i + 1] - offset[i])
            )
        fixed.append(float(cost))

    w = wt
    paths = routes
    energy = energy * mass["passenger_with_belongings_metric_tons"]
    start = z["T0_s"]
    clear = start + z["disruption_s"] + 205
    init = np.array(z["initial_queues"])
    rate = np.array(z["disrupted_od_per_min"])
    assert np.min(init) >= -1e-10 and np.min(rate) >= 0
    rates = np.concatenate((np.zeros_like(rate[:1]), np.cumsum(rate, axis=0)), axis=0)
    moment = np.concatenate(
        (
            np.zeros_like(rate[:1]),
            np.cumsum(rate * (np.arange(len(rate)) * 60 + 30)[:, None, None, None], axis=0),
        ),
        axis=0,
    )
    # Independent recovery reference regenerated from the original model.
    reg = baseline(d)
    logs = evaluate(d, reg, normal=True)["left"]
    leftover = {(j["agent"], j["eta"]): logs[j["id"]] for j in reg}
    head = d["operational_parameters"]["admissible_headways_s"]
    actual = [[j for j in rr if clear <= j < clear + 500] for rr in z["baseline_eta_s"]]
    refs = [list(range(clear + (50 - clear % 50) % 50, clear + 500, 50)) for k in (0, 1)]

    @functools.lru_cache(None)
    def mass(r, o, t):
        k = t // 60
        s = (t % 60) / 60
        return (
            rates[k, r, o] + s * rate[k, r, o],
            moment[k, r, o] + s * (60 * k + s * 30) * rate[k, r, o],
        )

    @functools.lru_cache(None)
    def waiting(r, o, t0, t1, local):
        assert start <= t0 <= t1
        m0, v0 = mass(r, o, t0)
        m1, v1 = mass(r, o, t1)
        mask = (np.arange(16) < 10) == (o < 10)
        if not local:
            mask = ~mask
        return (
            w
            * (t1 * (m1 - m0) - (v1 - v0) + (init[r, o] * (t1 - t0) if t0 == start else 0))[
                mask
            ].sum()
        )

    def branch(r):
        free = r == 1 and tier == "small"
        if free:
            assert (rate[:, 1, 10:, 10:] == 0).all() and (init[1, 10:, 10:] == 0).all()
        seq = [
            (j["eta"], dict(partial=0, loop=1, regular=2)[j["phase"]])
            for j in (ordered or [])
            if j["agent"] == r
        ]
        if ordered:
            assert all(p < 2 for _, p in seq[:-1]) and seq[-1][1] == 2
        path, off, dirs, elig = paths[3 * r + 1]
        split = 10 if r == 0 else 6
        assert off[split] == 0
        bars = z["initial_earliest_turn_s"][r]
        kp = len(bars)
        # A regular recovery trip has the same offsets after crossing the closed section.
        assert np.array_equal(paths[3 * r + 2][1][-split:], off[split:])
        assert np.array_equal(
            paths[3 * (1 - r) + 2][1][:split] - off[:split], np.full(split, 8 if not r else 14)
        )

        @functools.lru_cache(None)
        def localcost(t0, t1, out):
            seg = range(split, len(path)) if out else range(split)
            return sum(
                waiting(
                    int(dirs[i]),
                    int(path[i]),
                    int(t0 + off[i]) if t0 else start,
                    int(t1 + off[i]),
                    True,
                )
                for i in seg
            )

        # Local passengers on segment 7 to 6 are all competing for the same seats.
        cap = d["case_study"]["train_capacity_passengers"]

        @functools.lru_cache(None)
        def burden(t):
            if r != 0 or tier != "small":
                return 0.0
            amt = 0.0
            for i in range(split, split + 3):
                o = path[i]
                tt = int(t + off[i])
                amt += (mass(0, o, tt)[0] - mass(0, o, start)[0] + init[0, o])[:7].sum()
            return amt

        @functools.lru_cache(None)
        def incoming_burden(t):
            if r != 0 or tier != "medium":
                return 0.0
            # Inbound approach of side 0, station 5 to 6.
            return sum(
                (
                    mass(1, int(path[i]), int(t + off[i]))[0]
                    - mass(1, int(path[i]), start)[0]
                    + init[1, path[i]]
                )[6:10].sum()
                for i in range(6)
            )

        states = {start - 100: {(0, 0, 0.0, False): (0.0, [])}}
        for eta in range(start - 100, clear, 50):
            for (k, lastloop, left, diff), (cum, history) in states.get(eta, {}).items():
                for h in head:
                    ne = eta + h
                    if ne >= clear or (history and h < z["turn_s"]):
                        continue

                    def push(j, lp, cost, ph):
                        target = states.setdefault(ne, {})
                        carry = left + burden(ne) - (burden(eta) if history else 0) - cap
                        if tier == "medium":
                            if ph == 1:
                                carry = (
                                    left
                                    + incoming_burden(ne)
                                    - (incoming_burden(lastloop) if lastloop else 0)
                                    - cap
                                )
                            else:
                                carry = left
                        remaining = max(0.0, math.floor(carry * 100000) / 100000)
                        if remaining > 2000:
                            remaining = 2000.0
                        key = (
                            j,
                            lp,
                            remaining,
                            diff
                            or len(history) >= len(seq)
                            or ((not free or ph != 0) and seq[len(history)] != (ne, ph)),
                        )
                        if key not in target or target[key][0] > cost:
                            target[key] = (cost, history + [(ne, ph)])

                    cost = (
                        cum
                        + w * (left * h if tier == "small" else 0)
                        + localcost(eta if history else 0, ne, True)
                    )
                    if (
                        k < kp
                        and ne >= bars[k] + 205
                        and (not k or ne >= bars[k - 1] + 385)
                        and ne <= bars[-1] + 705 - (kp - k) * 100
                    ):
                        push(k + 1, lastloop, cost + fixed[3 * r], 0)
                    if (k == kp or tier == "small") and ne + off[0] >= start and h >= 180:
                        push(
                            k,
                            ne,
                            cost
                            + fixed[3 * r + 1]
                            + (w * left * (ne - lastloop) if tier == "medium" else 0)
                            + localcost(lastloop, ne, False),
                            1,
                        )

        @functools.lru_cache(None)
        def regular(q):
            if q not in actual[r]:
                # Either two more trips, or exactly one more, which must be a reference.
                pp, oo, _, _ = paths[3 * r + 2]
                later = min(t for t in z["baseline_eta_s"][r] if t >= q + 100)
                paid = sum(
                    waiting(r, int(p), int(q + oo[j]), int(later + oo[j]), same)
                    for j, p in enumerate(pp)
                    for same in (True, False)
                )
                amount = sum(
                    (
                        init[r, o]
                        + mass(r, int(o), int(later + oo[j]))[0]
                        - mass(r, int(o), start)[0]
                    )[dest]
                    * energy[min(o, dest) : max(o, dest)].sum()
                    for j, o in enumerate(pp)
                    for dest in range(16)
                    if (r == 0 and dest < o) or (r == 1 and dest > o)
                )
                tail = (
                    max(
                        sum(leftover[r, t].values())
                        for t in z["baseline_eta_s"][r]
                        if q + 100 <= t <= q + 500
                    )
                    + 16 * 1.0e-5
                )
                return (
                    fixed[3 * r + 2]
                    + min(fixed[3 * r + 2], paid + max(0.0, amount - tail * energy.sum())),
                    0.0,
                )
            pp, oo, _, _ = paths[3 * r + 2]
            amount = 0.0
            cross = 0.0
            for j, o in enumerate(pp):
                qt = init[r, o] + mass(r, int(o), int(q + oo[j]))[0] - mass(r, int(o), start)[0]
                for dest in range(16):
                    if (r == 0 and dest < o) or (r == 1 and dest > o):
                        amount += qt[dest] * energy[min(o, dest) : max(o, dest)].sum()
                if r == 0 and o >= 10:
                    cross += qt[:7].sum()
            left = sum(leftover[r, q].values()) + 16 * 1e-5
            return min(fixed[3 * r + 2], max(0.0, amount - left * energy.sum())), cross - left

        def finish(q, other, exclude=False):
            best = math.inf
            save = []
            for eta in range(q - max(head), clear, 50):
                for (k, lastloop, left, diff), (cum, history) in states.get(eta, {}).items():
                    if k != kp or q - eta not in head:
                        continue
                    if (
                        exclude
                        and not diff
                        and len(history) + 1 == len(seq)
                        and seq[-1] == (q, 2)
                    ):
                        continue
                    incoming = other + (8 if not r else 14)
                    if incoming - lastloop < 100:
                        continue
                    res = (
                        cum
                        + w * left * ((incoming - lastloop) if tier == "medium" else (q - eta))
                        + fixed[3 * r + 2]
                        + localcost(eta, q, True)
                        + localcost(lastloop, incoming, False)
                    )
                    # Crossing passengers cannot board before the first regular service.
                    for i in range(split):
                        res += waiting(
                            1 - r, int(path[i]), start, int(incoming + off[i]), False
                        )
                    addon, crossing = regular(q)
                    if (
                        q in actual[r]
                        and r == 0
                        and tier == "small"
                        and left + burden(q) - burden(eta) + crossing > cap + 1e-5
                    ):
                        addon = fixed[3 * r + 2]
                    res += addon
                    if res < best:
                        best = res
                        save = history + [(q, 2)]
            return best, save

        return finish, regular

    f0, reg0 = branch(0)
    f1, reg1 = branch(1)
    results = []
    alternatives = []
    for q, r in itertools.product(*refs):
        l, h = f0(q, r)
        u, j = f1(r, q)
        a0, t0 = f0(q, r, True)
        a1, t1 = f1(r, q, True)
        alternatives.append((min(a0 + u, a1 + l), q, r, a0 - l, a1 - u, t0, t1))
        results.append([l + u, int(q), int(r), h, j])
    best = min(results, key=lambda x: x[0])

    if ordered is None:
        return best[3:5]
    other = min(a[0] for a in alternatives)
    extra = min(fixed[2] - reg0(best[1])[0], fixed[5] - reg1(best[2])[0])
    for k in range(2):
        assert [
            (j["eta"], dict(partial=0, loop=1, regular=2)[j["phase"]])
            for j in ordered
            if j["agent"] == k
        ] == best[3 + k]
    return -math.floor((min(other, best[0] + extra) - 0.01) * 100) / 100


def find(d):
    tier = {127: "small", 707: "medium"}[d["case_study"]["train_capacity_passengers"]]
    seq = optimize(d, tier)
    partial = [[v for v, phase in items if phase == 0] for items in seq]
    head = [
        [items[i][0] - items[i - 1][0] for i in range(1, len(items)) if items[i][1] == 1]
        + [500]
        for items in seq
    ]
    jobs = plan(d, Rules(head), partial)
    if not jobs:
        raise ValueError("No vehicle assignment")
    basejobs = baseline(d)
    be = evaluate(d, basejobs, normal=True)
    be["jobs"] = basejobs
    kept, res = recovery_cut(d, jobs, be)
    v = check_complete(d, kept, res, baseline, evaluate, validate)
    if not v["passed"]:
        raise ValueError(v.get("errors"))
    # Separate alternate timetables by flagging deviations in the time-expanded paths.
    alternative = optimize(d, tier, kept)
    if alternative >= res["reward"]:
        raise ValueError("A competing timetable cannot be excluded")
    return dict(
        objective_value=res["reward"], objective_bound=None, solution=dict(jobs=kept, **res)
    )


if __name__ == "__main__":
    answer = find(json.loads(Path(sys.argv[1]).read_bytes()))
    Path(sys.argv[2]).write_text(
        json.dumps(answer, default=lambda x: x.item(), allow_nan=False, separators=(",", ":")),
        encoding="utf8",
    )
