#!/usr/bin/env python3
"""P0069 · 满足负荷及备用要求的发电机组运行安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, T = (9, 8) if smoke else (84, 24) if medium else (8101, 24)
    cap = rng.uniform(32, 190, n)
    low = cap * rng.uniform(0.10, 0.24, n)
    initial = rng.random(n) < 0.55
    if smoke:
        initial[:3] = True
    p0 = initial * cap * rng.uniform(0.39, 0.62, n)
    clock = np.arange(T) * 2 * np.pi / T
    load = cap.sum() * (
        0.47 - 0.14 * np.cos(clock) + 0.045 * np.sin(2 * clock) + rng.uniform(-0.018, 0.018, T)
    )
    reserve = load * rng.uniform(0.035, 0.094, T)
    startup = rng.uniform(15, 77, n)[:, None] + rng.uniform(85, 430, n)[:, None] * (
        1 - np.exp(-np.arange(1, T)[None, :] / rng.uniform(4, 15, n)[:, None])
    )
    return dict(
        model_scope="原模型内变参",
        paper_difference="沿用机组组合式 (1a) 及其全部原约束。机组有不同的停机时长分级启动成本、最少开停时间、爬坡和跨时段出力限制。",
    ), dict(
        capacity=cap,
        minimum=low,
        initial=initial.astype("i1"),
        initial_power=p0,
        up=rng.integers(2, 6, n),
        down=rng.integers(2, 6, n),
        ramp_up=cap * rng.uniform(0.11, 0.30, n),
        ramp_down=cap * rng.uniform(0.09, 0.27, n),
        start_ramp=cap * rng.uniform(0.32, 0.70, n),
        stop_ramp=cap * rng.uniform(0.32, 0.74, n),
        fixed=rng.uniform(14, 88, n),
        fuel=rng.uniform(12, 49, n),
        start_cost=startup,
        demand=load,
        reserve=reserve,
    )


def structure(d, a):
    return dict(
        positive_increasing_temporal_start_costs=bool(
            np.all(a["start_cost"] > 0) and np.all(np.diff(a["start_cost"], axis=1) > 0)
        ),
        multislot_minimum_up_down=bool(np.min(a["up"]) >= 2 and np.min(a["down"]) >= 2),
        ramp_constraints_limit_output_change=bool(
            np.all(a["ramp_up"] < a["capacity"] - a["minimum"])
            and np.all(a["ramp_down"] < a["capacity"] - a["minimum"])
        ),
        heterogeneous_units=bool(len(np.unique(a["fuel"])) == len(a["capacity"])),
        variable_reserve=bool(np.min(a["reserve"]) > 0 and np.ptp(a["demand"]) > 0),
    )


PROBLEM = "P0069"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--units": "125003"}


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
