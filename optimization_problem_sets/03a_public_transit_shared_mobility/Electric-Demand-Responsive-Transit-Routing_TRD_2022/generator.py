#!/usr/bin/env python3
"""P0152 · 电动需求响应公交的多趟接送与机会充电

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    p, d, k, i = (4, 2, 2, 2) if small else (48, 3, 7, 3) if medium else (240, 3, 17, 3)
    dest = rng.permutation(np.arange(p) % d)
    positions = rng.uniform(0.0, 1.0, (p + d, 2))
    positions[p:] = np.array([[0.15, 0.18], [0.85, 0.75], [0.18, 0.86]])[:d]
    euclidean = np.linalg.norm(positions[:, None] - positions[None, :], axis=2)
    # The street market admits direct alternative links in both directions.
    travel = np.ceil(0.5 + (6.0 if small else 8.0) * euclidean).astype(int)
    np.fill_diagonal(travel, 0)
    horizon = 50 if small else 260
    a = dict(
        dest=dest,
        party=rng.permutation([1, 1, 1, 2]) if small else rng.choice([1, 2, 3], p, p=[0.51, 0.36, 0.13]),
        due=rng.integers(5, 25, p) if small else rng.integers(12, 125, p),
        home=rng.permutation(np.arange(k) % d),
        xy=positions,
        travel=travel,
    )
    return (
        dict(
            model_scope="归档原目标式1、多仓多行程电动需求响应公交",
            paper_difference="合成二维街区的双向旅行时间、请求时刻与载客量，所有仓库可充电。保留车辆启用、每次发车收费一次、每位乘客的时刻偏差、载重能耗、仓库周转和充电等待逻辑。每个请求只能被服务一次，用该请求的唯一到站时刻等价代替未访问时为零的逐车时刻。",
            trips=i,
            capacity=3 if small else 14,
            horizon=horizon,
            battery=16.0 if small else 52.0,
            charge_rate=1.8,
            empty_energy=0.70,
            load_energy=0.11,
            vehicle_cost=12.0,
            trip_cost=4.5,
            deviation_cost=0.74,
            travel_cost=1.0,
            charge_cost=0.33,
        ),
        a,
    )


def structure(d, a):
    p = len(a["dest"])
    n = len(a["home"])
    nbase = a["dest"].max() + 1
    minimum = sum(int(np.ceil(a["party"][a["dest"] == j].sum() / d["capacity"])) for j in range(nbase))
    return dict(
        complete_non_tree_streets=bool(
            p >= 4 and np.all(a["travel"][np.triu_indices(len(a["travel"]), 1)] > 0)
        ),
        selection_of_active_vehicles=bool(minimum <= (n - 1) * d["trips"]),
        required_competing_pickups=bool(all((a["dest"] == j).sum() >= 2 for j in range(nbase))),
        multi_trip_operations=bool(d["trips"] >= 2 and len(np.unique(a["home"])) > 1),
        load_sensitive_energy=bool(
            d["load_energy"] > 0 and d["battery"] < d["empty_energy"] * d["horizon"]
        ),
        nonconstant_requested_times=bool(np.ptp(a["due"]) > 0 and np.ptp(a["party"]) > 0),
    )


PROBLEM = "P0152"
EXTENSION = False
SCOPE = "归档原目标式1、多仓多行程电动需求响应公交"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--buses": "52", "--template": "9"}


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
