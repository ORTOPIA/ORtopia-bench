"""Cyclic calendar optimization for the 2201-day rail case. Usage: python assign92.py instance.json solution.json [--bound]."""

from pathlib import Path
import sys, math, json, heapq
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from connected_rail import rail_paths
import connected_rail as m


def solve(d, compute_bound=False):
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
    start = z["T0_s"]
    end = start + z["disruption_s"]
    D = 86400
    period = D // 50
    cap = d["case_study"]["train_capacity_passengers"]
    rate, _, _ = m.rail_profile(z["minute_od_f64z"])
    arrivals = []
    assert cap == 55 and start == 6300 and (end - start) % D == 0
    for side, (r, o, b) in enumerate([(0, 8, 7), (1, 12, 13)]):
        freq = rate[:, r, o, b]
        daily = np.concatenate([freq * q for q in z["daily_6hour_multipliers"]])

        assert np.all(freq >= 0)
        seg = np.repeat(daily / 60.0, 60)
        delta = int(
            paths[3 * r + 1][1][
                np.flatnonzero((paths[3 * r + 1][0] == o) & (paths[3 * r + 1][2] == r))[0]
            ]
        )
        shift = np.roll(seg, -delta)
        m0 = np.zeros((period, 11))
        area = np.zeros_like(m0)
        for h in range(4, 11):
            times = np.arange(50 * h)
            sample = shift[(np.arange(period)[:, None] * 50 + times[None, :]) % D]
            m0[:, h] = np.sum(sample, axis=1)
            area[:, h] = (sample * (50 * h - times - 0.5)).sum(1)
        arrivals.append((m0, area))

    def dp(r, days=1, upper=False, left=0, right=None):
        # The upper-cost search returns a cyclic schedule with empty end queue.
        n = days * period if right is None else (right - left) // 50
        amt, wait = arrivals[r]
        fare = fixed[3 * r + 1]
        if not upper:
            amt = np.maximum(0, amt - 1.0e-8)
        else:
            amt = amt + 1.0e-8
        front = [[] for _ in range(n + 11)]
        if upper:
            front[0] = [(0.0, 0.0, None)]
        else:
            for t in range(10):
                front[t] = [(0.0, 0.0, None)]
        seq = []
        hist = {}
        best = math.inf
        peak = 0
        counts = 0
        for t in range(n + 1):
            best_at = math.inf
            non = []
            for q, c, par in sorted(front[t], key=lambda x: (x[0], x[1])):
                if c >= best_at:
                    continue
                if upper:
                    hist[t, q] = par
                best_at = c
                non.append((q, c))
            peak = max(peak, len(non))
            counts += len(non)
            front[t] = None
            if (upper and t == n) or (not upper and t >= n - 10):
                for q, c in non:
                    if (not upper or q == 0.0) and c < best:
                        best = c
                        last = (t, q)
            for h in range(4, 11):
                if t + h > n:
                    continue
                add = amt[(t + left // 50) % period, h] - cap
                pay = fare + w * wait[(t + left // 50) % period, h] - (0 if upper else 1.0e-7)
                for q, c in non:
                    rem = max(0.0, q + add)
                    if not upper:
                        rem = math.floor(rem * 1.0e5) / 1.0e5
                    front[t + h].append(
                        (rem, c + pay + w * q * 50 * h, (t, q) if upper else None)
                    )
        if upper:
            p = last
            while p:
                seq.append(p[0] * 50 + left)
                p = hist[p]
            seq = seq[::-1]

        return best, seq

    N = 20

    def timetable(r):
        _, seq = dp(r, N, True)
        block = np.array(seq[:-1], dtype="i8")
        middle = np.tile(block, 110) + np.repeat(np.arange(110) * N * D, len(block)) + D
        partial = np.arange(6550, 6550 + 200 * z["initial_disrupted_counts"][r], 200)
        prefix = dp(r, 1, True, int(partial[-1]), D)[1][1:-1]
        tail = np.array(dp(r, 1, True, 2201 * D, end)[1])
        loop = np.r_[prefix, middle, tail]
        assert np.diff(loop).max() <= 500 and np.diff(loop).min() >= 200
        ncar = z["fleet_by_side"][r]
        offset = sum(z["fleet_by_side"][:r])
        heap = []
        for j in range(ncar):
            if j < len(partial):
                ready = int(partial[j] + paths[3 * r][1][-1] + z["depot_shunt_s"][r])
            else:
                ready = int(start - z["depot_initial_stagger_s"][r][j - len(partial)])
            heapq.heappush(heap, (ready, f"{r}-{j}", j + offset))
        times = np.r_[partial, loop]
        jobs = np.empty((len(times) + 1, 5), np.int32)
        jobs[:, 1] = r
        jobs[-1, 1] = 1 - r
        jobs[:, 2] = 1
        jobs[: len(partial), 2] = 0
        jobs[-1, 2] = 2
        jobs[: len(partial), 3] = np.arange(len(partial)) + offset
        jobs[:-1, 4] = times
        jobs[-1, 4] = end + 350
        first, last = paths[3 * r + 1][1][[0, -1]]
        for i, t in enumerate(loop):
            av, label, car = heapq.heappop(heap)
            assert av <= t + first
            jobs[len(partial) + i, 3] = car
            heapq.heappush(heap, (int(t + last + z["depot_shunt_s"][r]), label, car))
        av, label, car = heapq.heappop(heap)
        assert av <= jobs[-1, 4] + paths[3 * (1 - r) + 2][1][0]
        jobs[-1, 3] = car
        return jobs

    jobs = np.concatenate([timetable(0), timetable(1)])
    jobs[:, 0] = np.arange(1, len(jobs) + 1)

    m.calendar_check_schedule(d, jobs)
    value = -m.calendar_eval(d, jobs)["cost"]
    if compute_bound:
        days = 100
        assert (end - start) // D == 2201
        assert (
            z["initial_disrupted_counts"] == [7, 6]
            and max(map(max, z["initial_earliest_turn_s"])) < 10000
        )
        assert z["turn_s"] == 180 and d["operational_parameters"][
            "admissible_headways_s"
        ] == list(range(100, 501, 50))
        assert sorted(z["active_passenger_markets"]) == sorted(
            [[0, 8, 7], [1, 12, 13], [0, 10, 9], [1, 9, 10]]
        )
        assert all(np.all(np.isfinite(rate)) and np.min(rate) >= 0 for _ in [1])
        assert np.all(np.array(z["daily_6hour_multipliers"]) >= 0)

        cost = 0.0
        for r in [0, 1]:
            cost += dp(r, days)[0] * 22
            for left, right in [(8700, D), (2201 * D, end)]:
                cost += dp(r, 1, False, left, right)[0]
        ini = np.array(z["initial_queues"])
        cost += (ini[0, 10, 9] + ini[1, 9, 10]) * (end - start) * w
        # Round conservatively and allow for numerical error.
        print(-math.floor(cost - 10.0))

    return dict(rail_primal=m.calendar_pack(jobs), objective=value)


if __name__ == "__main__":
    ans = solve(json.loads(Path(sys.argv[1]).read_bytes()), "--bound" in sys.argv[3:])
    Path(sys.argv[2]).write_text(json.dumps(ans, allow_nan=False), encoding="utf8")
