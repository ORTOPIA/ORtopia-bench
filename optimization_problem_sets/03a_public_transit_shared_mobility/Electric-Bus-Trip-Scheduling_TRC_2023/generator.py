#!/usr/bin/env python3
"""P0274 · 电动公交的时空运行与电量安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, T, K = (4, 26, 12) if small else (8, 99, 44) if medium else (24, 185, 242)
    stops = np.arange(n)
    src = np.repeat(stops, 1 if small else 2)
    jump = np.ones(n, int) if small else np.tile([1, -1], n)
    dst = (src + jump) % n
    # Add nonneighbor links in both directions around a connected backbone.
    use = rng.choice(n,max(2,n//3),replace=False)
    src = np.r_[src,use]
    dst = np.r_[dst,(use+rng.integers(2,n-1,len(use)))%n]
    g = len(src)
    garages = rng.choice(n,2 if small or medium else 4,replace=False)
    ring = np.abs(garages[:, None] - stops)
    approach = 1 + np.minimum(ring, n - ring)
    trip = rng.integers(1, 3, g) if small else rng.integers(4, 10, g)
    empty = rng.integers(1,4 if small else 10,g)
    low = np.full(g, 2) if small else rng.integers(4, 8, g)
    high = np.full(g, 6) if small else low + rng.integers(3, 6, g)
    service_rate = rng.integers(82, 125, K)
    deadhead_rate = rng.integers(64, 101, K)
    battery = (
        rng.integers(13, 17, K)
        if small
        else rng.integers(33, 57, K) if medium else rng.integers(59, 92, K)
    ) * service_rate
    d = dict(
        stops=n,
        horizon=T,
        buses=K,
        dwell_ticks=1,
        deadhead_cost=3,
        model_scope="原模型内变参，含异质电池容量与分工况能耗扩展",
        paper_difference="Each bus chooses one depot and returns there. Synthetic asymmetric service times, trip receipts and headways. Depot pulls bracket timetable hours. Empty travel may use successive road links at additive time and cost. The original per-bus running-energy rate is extended to separate service/empty rates and individual battery capacities.",
    )
    a = dict(
        origin=src.astype("i4"),
        destination=dst.astype("i4"),
        trip=trip,
        empty=empty,
        min_gap=low,
        max_gap=high,
        revenue=rng.integers(20, 39, g),
        approach=approach,
        service_rate=service_rate,
        empty_rate=deadhead_rate,
        battery=battery,
        activation=rng.integers(12, 33, K),
    )
    return d, a


def structure(d, a):
    min_pull = int(a["approach"].min())
    trip = int(a["trip"].min())
    need = int(
        np.sum([(d["horizon"] - q - d["dwell_ticks"] + 1) // g for q, g in zip(a["trip"], a["max_gap"])])
    )
    profiles = np.unique(
        np.column_stack([a["service_rate"], a["empty_rate"], a["battery"], a["activation"]]), axis=0
    )
    return dict(
        min_and_max_headways=bool(np.all(a["min_gap"] < a["max_gap"])),
        individually_distinct_vehicles=bool(len(profiles) == d["buses"]),
        multiple_trips_fit=bool(
            np.all(2 * trip * a["service_rate"] + 2 * min_pull * a["empty_rate"] <= a["battery"])
        ),
        real_positioning=bool(a["approach"].max() > min_pull and np.all(a["empty"] > 0)),
        overlapping_lines=bool(np.all(np.bincount(a["origin"], minlength=d["stops"]) >= 1)),
        coverage_requires_reuse=bool(d["buses"] <= 2 or need > d["buses"]),
        battery_can_limit_service=bool(
            d["buses"] <= 2 or d["horizon"] * 0.65 * a["service_rate"].min() > a["battery"].min()
        ),
    )


PROBLEM = "P0274"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Each bus chooses one depot and returns there. Synthetic asymmetric service times, trip receipts and headways. Depot pulls bracket timetable hours. Empty travel may use successive road links at additive time and cost. The original per-bus running-energy rate is extended to separate service/empty rates and individual battery capacities.\n原模型内变参，含异质电池容量与分工况能耗扩展\n原每车运行能耗率细分为载客与空驶两种能耗率，同时使用逐车电池容量。仍执行各车选定车场并回场的调度。"
RETIRED_OPTIONS = {"--size": "1000"}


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
