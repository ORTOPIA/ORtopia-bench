#!/usr/bin/env python3
"""P0030 · 需求不确定下的生产配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    S, T, n, K = (4, 2, 3, 2) if small else (108, 7, 8, 3) if medium else (2300, 12, 12, 3)
    xy = rng.uniform(0, 1, (n + 1, 2))
    dist = np.linalg.norm(xy[:, None] - xy[None, :], axis=2) * 4 + 1
    np.fill_diagonal(dist, 0)
    typical = rng.uniform(3, 10, n)
    season = rng.uniform(0.75, 1.30, (T, 1))
    demand = np.maximum(
        1,
        np.rint(
            typical[None, None, :] * season[None, :, :] * rng.uniform(0.35, 1.8, (S, T, n))
            + rng.uniform(0, 2, (S, T, n))
        ),
    ).astype("i2")
    mean = n * (typical.mean() + 1)
    mass = rng.uniform(0.6, 1.4, S)
    mass /= mass.sum()
    return dict(
        model_scope="原模型内变参",
        fleet=K,
        vehicle_capacity=int(np.ceil(0.91 * mean / K)),
        production_capacity=int(np.ceil(0.78 * mean)),
        production_cost=1.4,
        setup_cost=0.42 * mean,
        paper_difference="保留逐期生产启用与全车逐站线路，以及逐情景配送、库存和缺失需求。不合并历史。使用有向弧和访问次序排除客户子环，往返单个客户对应原模型中使用两次的工厂边。",
    ), dict(
        demand=demand,
        probability=mass,
        travel=dist,
        storage=np.r_[int(2 * mean), np.ceil(2.7 * typical + 4)].astype(int),
        initial=np.zeros(n + 1, int),
        holding=rng.uniform(0.12, 0.9, n + 1),
        penalty=rng.uniform(4, 11, n),
    )


def structure(d, a):
    v = a["demand"]
    S, T, n = v.shape
    flat = v.reshape(S, -1)
    return dict(
        distinct_histories=bool(np.unique(flat, axis=0).shape[0] == S),
        no_proportional_histories=bool(
            len(np.unique(flat / flat.sum(axis=1, keepdims=True), axis=0)) == S
        ),
        production_bottleneck=bool(np.any(v.sum(axis=2) > d["production_capacity"])),
        fleet_bottleneck=bool(np.any(v.sum(axis=2) > d["fleet"] * d["vehicle_capacity"])),
        warehouse_room=bool(np.all(v < a["storage"][None, None, 1:])),
        carryover_and_setup_tradeoffs=bool(T > 1 and d["setup_cost"] > 0 and np.all(a["holding"] > 0)),
        useful_deliveries=bool(np.all(a["penalty"] > d["production_cost"])),
    )


PROBLEM = "P0030"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--observed-histories": None, "--size": "250002"}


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
