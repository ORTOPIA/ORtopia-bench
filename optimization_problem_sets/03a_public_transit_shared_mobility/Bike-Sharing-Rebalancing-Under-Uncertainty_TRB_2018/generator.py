#!/usr/bin/env python3
"""P0068 · 需求不确定时的共享单车再平衡

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, S = (6, 12) if small else (10, 248) if medium else (15, 4300)
    pos = rng.uniform(0, 1, (n + 1, 2))
    cost = 2.0 + np.linalg.norm(pos[:, None] - pos[None, :], axis=2)
    np.fill_diagonal(cost, 0)
    cap = rng.integers(16, 25, n)
    target = np.round(cap * 0.5).astype(int)
    # Citywide surplus/shortage days alternate with mixed station-level shocks.
    regime = np.zeros(S, int)
    regime[: S // 3] = 1
    regime[S // 3 : 2 * (S // 3)] = -1
    rng.shuffle(regime)
    polarity = np.where(regime[:, None] != 0, regime[:, None], rng.choice([-1, 1], (S, n)))
    q = polarity * rng.integers(3, 8, (S, n))
    mass = rng.uniform(0.85, 1.15, S)
    mass /= mass.sum()
    return dict(
        model_scope="原模型内变参",
        truck=9,
        delta=0.5,
        epsilon=0.75,
        paper_difference="保留可多次从车场发车的共享有向路线和逐情景装载补救。系统过剩、短缺及各站异号波动共同决定线路，车载容量与允许库存偏差均独立给定。",
    ), dict(cost=cost, capacity=cap, target=target, q=q, probability=mass)


def diagnostic(d, a):
    n = len(a["target"])
    cost = a["cost"]
    q = a["q"].astype("i4")
    mass = a["probability"]
    truck = d["truck"]
    rate = d["epsilon"] * cost[cost > 0].min()
    single_lb = np.min(np.where(cost > 0, cost, np.inf), axis=1).sum()
    single_lb += rate * mass @ np.maximum(0, np.abs(q.sum(axis=1)) - truck)
    solo = cost[0, 1:].sum() + cost[1:, 0].sum()
    improvement = 0.0
    for i in range(n):
        for j in range(i):
            loss = np.where(q[:, i] * q[:, j] > 0, np.maximum(0, np.abs(q[:, i] + q[:, j]) - truck), 0)
            saved = cost[j + 1, 0] + cost[0, i + 1] - cost[j + 1, i + 1]
            improvement = max(improvement, saved - rate * (mass @ loss))
    return float(single_lb - solo), float(improvement)


def structure(d, a):
    q = a["q"]
    extra = a["capacity"] - a["target"]
    solo_better, merge_better = diagnostic(d, a)
    return dict(
        distinct_joint_shocks=bool(len(np.unique(q, axis=0)) == len(q)),
        depot_trips_can_serve_one_station=bool(np.abs(q).max() <= d["truck"]),
        station_adjustments_can_absorb_local_imbalance=bool(
            np.min(np.minimum(np.ceil(d["delta"] * a["capacity"]), np.minimum(extra, a["target"])))
            >= np.abs(q).max()
        ),
        every_travel_only_optimum_has_one_tour=bool(
            np.all(a["cost"][1:, 0, None] + a["cost"][0, None, 1:] > a["cost"][1:, 1:])
        ),
        travel_only_tour_strictly_suboptimal=bool(solo_better > 1e-7),
        one_trip_per_station_strictly_suboptimal=bool(merge_better > 1e-7),
    )


PROBLEM = "P0068"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--city-demand": None, "--size": "125002"}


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
