#!/usr/bin/env python3
"""P0409 · 轨道车辆配置与分钟级列车开行安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    L, H, Hs, period = (3, 34, 25, 5) if small else (24, 240, 180, 15) if medium else (225, 720, 660, 15)
    if small:
        ride = rng.integers(2, 5, L)
        turn = rng.integers(1, 3, L)
        access = rng.integers(1, 3, L)
        head = rng.integers(1, 3, L)
    else:
        ride = rng.integers(7, 22, L)
        turn = rng.integers(2, 7, L)
        access = rng.integers(1, 7, L)
        head = rng.integers(2, 6, L)
    periods = Hs // period
    profile = 0.52 + 0.30 * np.cos(
        2 * np.pi * (np.arange(periods)[None, :] / periods * 2 + rng.random((L, 1)))
    )
    target = np.maximum(
        0,
        np.minimum(
            period // head[:, None],
            np.rint((period / head[:, None]) * (profile + rng.uniform(-0.16, 0.24, (L, periods)))),
        ),
    ).astype("i2")
    return dict(
        model_scope="原模型内变参",
        horizon=H,
        service_end=Hs,
        period=period,
        fleet_weight=0.000035,
        service_weight=1.0,
        fleet_price=50000,
        paper_difference="所有线路共同使用两个车辆段。每条线路有独立运行时长、发车间隔和双向逐期服务目标。计入实际弧容量、回库、周转和分配；同一线路运行时长固定，进站间隔与发车间隔等价。",
    ), dict(
        ride=ride,
        turn=turn,
        access=access,
        headway=head,
        target=target,
        depot_capacity=(
            np.array([2, 2]) if small else np.array([28, 30]) if medium else np.array([285, 296])
        ),
    )


def structure(d, a):
    target = a["target"]
    H = d["horizon"]
    fleet_lb = np.ceil(2 * target.sum(axis=1) * a["ride"] / H)
    return dict(
        different_line_calendars=bool(len(np.unique(target, axis=0)) == len(target)),
        time_varying_service=bool(np.any(np.ptp(target, axis=1) > 0)),
        one_train_per_line_insufficient=bool(np.any(fleet_lb > 1)),
        depots_compete_for_service=bool(fleet_lb.sum() > a["depot_capacity"].sum()),
        positive_weight_on_fleet_and_unmet_targets=bool(
            d["fleet_weight"] * d["fleet_price"] > 0 and d["service_weight"] > 0
        ),
    )


PROBLEM = "P0409"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "102"}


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
