#!/usr/bin/env python3
"""P0483 · 动态接送任务的两步预测分派

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    side = 32
    n = 7 if smoke else 53 if medium else 257
    coords = np.column_stack(
        np.unravel_index(rng.choice(side * side, n, replace=False), (side, side))
    ).astype(np.int16)
    origins, dest = np.nonzero(~np.eye(n, dtype=bool))
    k = len(origins)
    total = 1 << int(np.ceil(np.log2(k)) + 1)
    event = 1 + np.bincount(rng.integers(0, k, total - k), minlength=k)
    return dict(
        vehicles=3,
        clusters=n,
        forecast_pairs=k,
        forecast_clock=14,
        wait_weight=2,
        excess_passenger_tick_price=16,
        paper_scope="Two-step objective (15)-(16), with load+1 charging driver time and alpha-weighted pickup waits. Distinct synthetic observed OD counts weight all forecasts. Road links have varying positive travel times; pickups and deliveries have varying nonzero transfer times. The paper mentions a capacity penalty without a formula. This extension charges 16 units per excess-passenger time unit, once during actually executed travel/service before the next request and then on its remaining issued routes. An in-progress transfer must finish before a reroute.",
    ), dict(
        coords=coords,
        horizontal=rng.integers(1, 5, side - 1, dtype=np.int16),
        vertical=rng.integers(1, 5, side - 1, dtype=np.int16),
        pickup_dwell=rng.integers(1, 6, n, dtype=np.int16),
        delivery_dwell=rng.integers(1, 5, n, dtype=np.int16),
        origins=origins.astype(np.int16),
        destinations=dest.astype(np.int16),
        frequencies=event.astype(np.int16),
        capacity=np.array([1, 2, 1], dtype=np.int16),
        anchor_grid=np.array([[3, 4], [16, 19], [26, 24]], dtype=np.int16),
        first_grid=np.array(
            [[5, 5], [17, 15], [15, 18], [22, 18], [11, 7], [23, 24], [15, 21]], dtype=np.int16
        ),
        root_grid=rng.integers(6, 26, (2, 2), dtype=np.int16),
    )


def structure(d, a):
    return dict(
        nonconstant_road_speeds=bool(np.ptp(a["horizontal"]) and np.ptp(a["vertical"])),
        positive_transfers=bool(min(a["pickup_dwell"].min(), a["delivery_dwell"].min()) > 0),
        cap_penalty_active=d["excess_passenger_tick_price"] > 0,
        connected_2D_OD_support=len(np.unique(a["coords"], axis=0)) == d["clusters"]
        and d["forecast_pairs"] == d["clusters"] * (d["clusters"] - 1),
        all_pairs_have_observed_positive_counts=bool(
            a["frequencies"].min() > 0 and np.ptp(a["frequencies"]) > 0
        ),
        three_competing_vehicles=d["vehicles"] == 3,
    )


PROBLEM = "P0483"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "论文提出容量罚款但未给公式。本例在已执行行程及已下发的剩余路线中，按每个超额乘客时间单位收取 16 单位，具体改变了两步调度的目标。"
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
