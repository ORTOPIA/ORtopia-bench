#!/usr/bin/env python3
"""P0081 · 按乘客服务偏好安排首公里拼车

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, k = (7, 4) if small else (35, 16) if medium else (151, 64)
    station = np.array([6.0, 6.0])
    points = rng.uniform(0, 12, (n, 2))
    garage = rng.uniform(0, 12, (k, 2))
    band = rng.permutation(np.arange(n) % 3)
    e = np.maximum(
        np.linalg.norm(points - station, axis=1),
        np.choose(band, [4.0, 22.0, 51.0]) + rng.uniform(0, 5, n),
    )
    return dict(
        model_scope="原论文首公里拼车弧模型",
        distance_cost=1.0,
        fixed=9.0,
        ride_rates=[0.65, 2.2],
        crowd_rates=[1.15, 3.8],
        paper_difference="合成异质车辆、接客地点、出发时刻、人数、共同乘客与乘坐时间偏好。所有乘客前往同一车站，保留完整可行的多组拼车顺序。",
    ), dict(
        points=points,
        garage=garage,
        station=station,
        earliest=e,
        deadline=np.choose(band, [42.0, 74.0, 99.0]) + rng.uniform(0, 6, n),
        ready=rng.uniform(0, 7, k),
        close=rng.uniform(94, 109, k),
        seats=(rng.permutation(np.arange(k) % 5) + 4).astype("i4"),
        party=(rng.permutation(np.arange(n) % 3) + 1).astype("i4"),
        service=rng.uniform(0.4, 1.4, n),
        high=rng.permutation(np.arange(n) % 3 == 0),
        coriders=rng.integers(0, 4, n, dtype="i4"),
        comfort=np.linalg.norm(points - station, axis=1) + rng.uniform(1.5, 5.0, n),
    )


def geometry(a):
    p = a["points"]
    return (
        np.linalg.norm(a["garage"][:, None, :] - p, axis=2),
        np.linalg.norm(p[:, None, :] - p, axis=2),
        np.linalg.norm(p - a["station"], axis=1),
    )


def route(d, a, car, seq):
    """Cost of the earliest feasible station arrival with pickup times shifted up to that arrival."""
    if not seq:
        return 0.0
    p = a["points"][seq]
    last = np.linalg.norm(p[-1] - a["station"])
    legs = np.linalg.norm(p[1:] - p[:-1], axis=1)
    tail = np.cumsum((np.r_[legs, last] + a["service"][seq])[::-1])[::-1]
    first = np.linalg.norm(a["garage"][car] - p[0])
    finish = max(a["ready"][car] + first + tail[0], np.max(a["earliest"][seq] + tail))
    guests = a["party"][seq]
    load = guests.sum()
    if load > a["seats"][car] or finish > min(a["close"][car], min(a["deadline"][seq])) + 1e-8:
        return None
    rate = np.array(d["ride_rates"])[a["high"][seq].astype(int)]
    crowd = np.array(d["crowd_rates"])[a["high"][seq].astype(int)]
    return float(
        d["fixed"]
        + d["distance_cost"] * (first + legs.sum() + last)
        + guests
        @ (
            rate * np.maximum(0, tail - a["comfort"][seq])
            + crowd * np.maximum(0, load - guests - a["coriders"][seq])
        )
    )


def structure(d, a):
    n = len(a["party"])
    k = len(a["seats"])
    start, dist, end = geometry(a)
    checks = dict(
        heterogeneous_fleet=bool(np.ptp(a["seats"]) > 0 and np.ptp(a["ready"]) > 0),
        three_party_sizes=bool(len(np.unique(a["party"])) == 3),
        incompatible_pickups=bool(np.max(a["earliest"]) > np.min(a["deadline"])),
        source_big_m_deactivates_unused_arcs=bool(
            np.all(a["earliest"] >= end - 1e-10) and a["ready"].max() + start.max() < a["deadline"].max()
        ),
        shared_trip_can_exceed_comfort=bool(
            np.any(dist + end[None, :] + a["service"][:, None] > a["comfort"][:, None])
        ),
    )
    if n > 7:
        checks["a_pair_per_car_is_insufficient"] = n > 2 * k
        # Independently pack passengers of each time band together; check real
        # capacities and a feasible uninterrupted trip to the station for each vehicle.
        remaining = list(np.argsort(-a["seats"]))
        ok = True
        for band in np.array_split(np.argsort(a["earliest"]), 3):
            bins = []
            fill = []
            for req in band[np.argsort(-a["party"][band])]:
                fits = [
                    h
                    for h, (car, seq) in enumerate(bins)
                    if fill[h] + a["party"][req] <= a["seats"][car]
                    and route(d, a, car, seq + [req]) is not None
                ]
                if fits:
                    h = fits[0]
                    bins[h][1].append(req)
                    fill[h] += a["party"][req]
                else:
                    choices = [z for z in remaining if route(d, a, z, [req]) is not None]
                    if not choices:
                        ok = False
                        break
                    car = choices[0]
                    remaining.remove(car)
                    bins.append((car, [req]))
                    fill.append(a["party"][req])
        checks["fleet_can_serve_all_groups"] = ok
    if n == 151:
        # Replay time-window pruning. Each retained inter-party transition
        # contributes one vehicle-specific binary and one timing inequality.
        leave = a["earliest"][:, None] + a["service"][:, None] + dist
        latest = a["deadline"] - end - a["service"]
        eligible = (leave <= latest[None, :]) & ~np.eye(n, dtype=bool)
        checks["large_model_size"] = k * int(np.count_nonzero(eligible)) > 1_000_000
    return checks


PROBLEM = "P0081"
EXTENSION = False
SCOPE = "原论文首公里拼车弧模型"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "83"}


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
