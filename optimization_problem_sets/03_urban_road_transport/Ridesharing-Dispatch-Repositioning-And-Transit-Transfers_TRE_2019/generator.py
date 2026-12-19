#!/usr/bin/env python3
"""P0495 · 考虑公交换乘和空车调位的合乘派单

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from math import ceil
from math import factorial
import numpy as np


def intensity(m, eta):
    """Positive boundary of Eq. (16) for b=0, increasing server count m."""
    lo, hi = 0.0, float(m)
    for _ in range(70):
        x = (lo + hi) / 2
        lhs = sum((m - k) * factorial(m) / factorial(k) / x ** (m + 1 - k) for k in range(m))
        if lhs > 1 / (1 - eta):
            lo = x
        else:
            hi = x
    return (lo + hi) / 2


def _draw(rng, smoke, medium=False):
    n = 10 if smoke else 128 if medium else 1024
    period = 32
    # The last request of the period is inserted into the active fleet before
    # the strict relocation trigger. Historical counts include earlier released
    # station-exit requests. One pending new rtr exit enters the next forecast.
    d = dict(
        zones=n,
        period=period,
        eta=0.5,
        theta=0.85,
        car_seats=2,
        nearby=5,
        near_stations=2,
        headway=5.0,
        gamma=0.55,
        lookahead=0.045,
        model_scope="原论文的单次 P2 全局调位，按 P1 增量派单更新该时点的状态",
        paper_difference="按式(1)的增量费用派单；原档另外展示的反号解释不混入该政策。式(15)的 W 取非负整数。还原式(3)–(16)的调位决策；每份结果只证明该次调位，原论文的在线策略没有全时域统一目标。历史三期的服务和到站记录作为已观测输入，车辆路径插入和诱导出站需求均在触发时更新。",
    )
    xy = rng.uniform(0, n**0.5 * 2, (n, 2)).round(4)
    cap = rng.integers(4, 8, n)
    low = xy[:, 0] < np.median(xy[:, 0])
    homes = np.flatnonzero(low)
    idle = np.zeros(n, int)
    B = max(4, round(0.82 * n))
    rng.shuffle(homes)
    # Commuter return trips leave the preceding period's idle fleet on one side
    # of the city. Per-zone slots are real spaces for vehicles, never huge IDs.
    eligible = np.repeat(homes, cap[homes])
    idle += np.bincount(rng.choice(eligible, B, replace=False), minlength=n)
    rates = rng.uniform(0.35, 0.51, n)
    observed = rng.poisson(rates * period, (3, n))
    exits = rng.poisson(0.04 * period, (3, n))
    service = np.where(low, rng.uniform(0.25, 0.39, n), rng.uniform(1.1, 1.65, n))
    served = rng.integers(9, 22, (3, n))
    minutes = (served / service * rng.uniform(0.94, 1.06, (3, n))).round(6)
    station_order = np.argsort(xy[:, 0])
    stations = station_order[np.unique(np.linspace(0, n - 1, min(n, 14), dtype=int))]
    train = np.r_[0.0, np.cumsum(np.linalg.norm(np.diff(xy[stations], axis=0), axis=1) * 0.27)].round(6)
    booked = rng.integers(n, size=(max(5, n // 5), 4))
    req = rng.choice(n, 2, replace=False)
    a = dict(
        xy=xy,
        space=cap,
        idle_before=idle,
        street_arrivals=observed,
        train_exit_arrivals=exits,
        completed_rides=served,
        ride_minutes=minutes,
        stations=stations,
        train_time=train,
        booked=booked,
        request=req,
        rho=np.array([intensity(m, d["eta"]) for m in range(1, int(cap.max()) + 1)]),
        speed=rng.uniform(0.8, 1.18, n).round(5),
        relocation_tariff=rng.uniform(0.72, 1.42, n).round(5),
    )
    return d, a


def dispatch(d, a):
    """Insert the triggering request into actual candidate vehicle tours (P1)."""
    xy = a["xy"]
    old = a["booked"]
    C = d["car_seats"]
    g = d["gamma"]
    b = d["lookahead"]

    def distance(i, j):
        return float(abs(xy[i] - xy[j]).sum())

    def assess(start, route, release):
        elapsed = 0.0
        passenger_time = 0.0
        onboard = {0} if any(rider == 0 for _, rider, _ in route) else set()
        finish = {}
        for site, rider, pickup in route:
            elapsed += distance(start, site)
            start = site
            if pickup:
                elapsed = max(elapsed, release.get(rider, 0.0))
                onboard.add(rider)
                if len(onboard) > C:
                    return None
            else:
                if rider not in onboard:
                    return None
                onboard.remove(rider)
                passenger_time += elapsed
                finish[rider] = elapsed
        return g * elapsed + (1 - g) * (b * elapsed**2 + passenger_time), finish

    def offer(origin, dest, earliest):
        pool = []
        for j, (start, drop, extra, end) in enumerate(old):
            pool.append(
                (
                    distance(start, origin),
                    j,
                    int(start),
                    [(int(drop), 0, 0), (int(extra), 1, 1), (int(end), 1, 0)],
                )
            )
        for site in np.flatnonzero(a["idle_before"]):
            pool.append((distance(site, origin), len(old) + int(site), int(site), []))
        winner = None
        for _, j, start, route in sorted(pool)[: d["nearby"]]:
            baseline = assess(start, route, {})[0]
            rider = 2
            for k in range(len(route) + 1):
                with_pick = route[:k] + [(origin, rider, 1)] + route[k:]
                for l in range(k + 1, len(with_pick) + 1):
                    trial = with_pick[:l] + [(dest, rider, 0)] + with_pick[l:]
                    res = assess(start, trial, {rider: earliest})
                    if res is None:
                        continue
                    cand = (res[0] - baseline, j, res[1][rider], k, l)
                    if winner is None or cand < winner:
                        winner = cand
        return winner

    origin, end = map(int, a["request"])
    stations = a["stations"]
    k = d["near_stations"]
    head = d["headway"]
    options = []
    direct = offer(origin, end, 0.0)
    options.append((direct[0], "r", direct[1], -1, -1, 0.0))
    entries = sorted(stations, key=lambda i: distance(origin, i))[:k]
    exits = sorted(stations, key=lambda i: distance(i, end))[:k]
    for s1 in entries:
        for s2 in exits:
            if s1 == s2:
                continue
            ix = int(np.flatnonzero(stations == s1)[0])
            jx = int(np.flatnonzero(stations == s2)[0])
            line = a["train_time"]
            leg = abs(line[ix] - line[jx])
            transit = head / 2 + leg
            phase = (line[ix] if ix < jx else line[-1] - line[ix]) % head

            def arrival(time):
                return phase + head * ceil((time - phase) / head) + leg

            first = offer(origin, int(s1), 0.0)
            walk_one = 3.5 * distance(origin, s1)
            walk_two = 3.5 * distance(s2, end)
            second = offer(int(s2), end, 0.0)
            via_walk = offer(int(s2), end, arrival(walk_one))
            options.append(
                (first[0] + transit + walk_two, "rtw", first[1], int(s1), int(s2), arrival(first[2]))
            )
            options.append(
                (
                    walk_one + transit + via_walk[0],
                    "wtr",
                    via_walk[1],
                    int(s1),
                    int(s2),
                    arrival(walk_one),
                )
            )
            options.append(
                (first[0] + transit + second[0], "rtr", first[1], int(s1), int(s2), arrival(first[2]))
            )
    return min(options), options


def epoch(d, a):
    chosen, options = dispatch(d, a)
    _, mode, car, _, exit_zone, arrival = chosen
    idle = a["idle_before"].copy()
    if car >= len(a["booked"]):
        idle[car - len(a["booked"])] -= 1
    future = np.zeros(len(idle))
    if mode == "rtr" and arrival <= d["period"]:
        future[exit_zone] += 1
    lam = ((a["street_arrivals"] + a["train_exit_arrivals"]).mean(axis=0) + future) / d["period"]
    mu = (a["completed_rides"] / a["ride_minutes"]).mean(axis=0)
    return lam, mu, idle, chosen, options


def structure(d, a):
    rate, mu, idle, _, options = epoch(d, a)
    cap = a["space"]
    rho = a["rho"]
    kappa = max(rho / np.arange(1, len(rho) + 1))
    return dict(
        idle_fleet_scarce=bool(0 < idle.sum() < len(rate)),
        some_customers_require_other_zone=bool(idle.sum() < np.count_nonzero(rate)),
        stationary_fleet_fails_total_queue_capacity=bool(rate.sum() > kappa * (mu @ idle)),
        distinct_geographic_zones=len(np.unique(a["xy"], axis=0)) == len(rate),
        reliability_thresholds_increasing=bool(np.all(np.diff(rho) > 0) and min(cap) > 1),
        transit_alternatives_present={v[1] for v in options} == {"r", "rtw", "wtr", "rtr"},
        heterogeneous_historical_inputs=bool(
            np.ptp(mu) > 0.1 and np.ptp(rate) > 0 and a["train_exit_arrivals"].sum() > 0
        ),
    )


PROBLEM = "P0495"
EXTENSION = False
SCOPE = "原论文的单次 P2 全局调位，按 P1 增量派单更新该时点的状态"
DIFFERENCE = ""
RETIRED_OPTIONS = {}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
