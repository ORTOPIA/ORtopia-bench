#!/usr/bin/env python3
"""P0416 · 在固定客运时刻周围安排加开货运列车

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    count, terminals = (8, 3) if smoke else (210, 5) if medium else (2100, 10)
    horizon = 1440
    # Each terminal can reach either trunk, on two different approach tracks.
    travel = rng.integers(6, 17, 4 * terminals + 2)
    dwell = rng.integers(1, 4, (count, 2, 2))
    extra = rng.integers(2, 9, (count, 2, 2))
    left, right = rng.integers(terminals, size=(2, count))
    east = rng.integers(2, size=count)
    target = np.clip(rng.choice([380, 700, 980], count) + rng.integers(-120, 121, count), 100, 1280)
    left[:3], east[:3], target[:3] = 0, 1, 380
    east[-1] = 0
    flex = rng.integers(85, 145, count) if not smoke else rng.integers(4, 9, count)

    def path(l, r, k, direction):
        tracks = [2 * l + k, 2 * terminals + k, 2 * terminals + 2 + 2 * r + k]
        return tracks if direction else tracks[::-1]

    track = np.array([[path(left[i], right[i], k, east[i]) for k in range(2)] for i in range(count)])
    # Passenger services have fixed times on the same physical tracks.
    pe, pt, pd = [], [], []
    for k in range(2):
        for j, start in enumerate([280, 380, 560, 730, 930, 1090]):
            direction = (j + k) % 2
            edges = path(j % terminals, (j + 1) % terminals, k, direction)
            date = start
            for edge in edges:
                pe.append(edge)
                pt.append(date)
                pd.append(direction)
                date += int(travel[edge]) + 2
    return dict(
        horizon=horizon,
        model_scope="原模型内变参",
        paper_difference="以整数分钟表示有限路线时刻。增加货列请求及固定客列，允许两条可选通道、双向会车、偏移发车及额外停站。由相同区间运行时间消去到达时刻，仅为潜在冲突设置次序变量。",
    ), dict(
        track=track,
        east=east,
        target=target,
        flex=flex,
        travel=travel,
        dwell=dwell,
        extra=extra,
        profit=rng.integers(55, 220, count),
        shift_price=rng.integers(1, 5, count),
        wait_price=rng.integers(1, 5, count),
        route_price=rng.integers(1, 5, count),
        departure_gap=rng.integers(2, 6, len(travel)),
        arrival_gap=rng.integers(2, 6, len(travel)),
        opposing_gap=rng.integers(2, 5, len(travel)),
        passenger_edge=np.array(pe),
        passenger_time=np.array(pt),
        passenger_east=np.array(pd),
    )


def schedule_clear(a, visits):
    by_edge = {}
    for edge, minute, direction in visits:
        by_edge.setdefault(int(edge), []).append((int(minute), int(direction)))
    for edge, events in by_edge.items():
        latest = {}
        for minute, direction in sorted(events):
            if direction in latest and minute - latest[direction] < max(
                a["arrival_gap"][edge], a["departure_gap"][edge]
            ):
                return False
            if (
                1 - direction in latest
                and minute - latest[1 - direction] < a["travel"][edge] + a["opposing_gap"][edge]
            ):
                return False
            latest[direction] = minute
    return True


def _trunk_conflicts(a):
    # Count overlapping departure windows on the two trunk tracks alone.
    # One route per request visits each trunk. Ignore all headway buffers,
    # passenger conflicts and feeder encounters for a conservative count.
    run = a["travel"][a["track"][:, :, 0]] + a["dwell"][:, :, 0]
    start = (a["target"] - a["flex"])[:, None] + run
    end = (a["target"] + a["flex"])[:, None] + run + a["extra"][:, :, 0]
    n = len(start)
    return sum(
        n * (n - 1) // 2 - int(np.searchsorted(np.sort(hi), lo, side="left").sum())
        for lo, hi in zip(start.T, end.T)
    )


def structure(d, a):
    track = a["track"]
    same_start = np.stack((track[:, 0, 0], track[:, 1, 0], a["east"], a["target"]), axis=1)
    _, mult = np.unique(same_start, axis=0, return_counts=True)
    running = a["travel"][track].sum(axis=2)
    passengers = schedule_clear(
        a, list(zip(a["passenger_edge"], a["passenger_time"], a["passenger_east"]))
    )
    return dict(
        conflict_scale=len(track) < 2100 or _trunk_conflicts(a) > 1_000_000,
        two_routes_per_request=bool(np.all(np.any(track[:, 0] != track[:, 1], axis=1))),
        conflicting_ideal_departures=bool(mult.max() > 2),
        both_directions=bool(len(np.unique(a["east"])) == 2),
        unequal_route_durations=bool(np.any(running[:, 0] != running[:, 1])),
        flexible_dwell_and_departure=bool(np.min(a["extra"]) > 0 and np.min(a["flex"]) > 0),
        distinct_revenues=bool(np.ptp(a["profit"]) > 0),
        valid_fixed_passenger_timetable=bool(passengers),
    )


PROBLEM = "P0416"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1427", "--shared-booking-day": None, "--exact-out": None}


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
