#!/usr/bin/env python3
"""P0001 · 多站点诊疗中的患者预约与服务时间安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    h, k, n = (4, 5, 3) if smoke else (48, 24, 4) if medium else (1021, 84, 4)
    base = rng.uniform(2, 8, (k, n))
    # Shared day and station effects plus patient-specific fluctuations.
    day = rng.uniform(0.72, 1.24, (h, 1, 1))
    station = rng.uniform(0.83, 1.22, (h, 1, n))
    duration = (1 + rng.poisson(day * station * base[None, :, :])).astype("i2")
    wait = rng.uniform(1.1, 2.4, k)
    idle = rng.uniform(1.1, 2.2, n)
    horizon = np.ceil((base.sum(axis=0) + k) * rng.uniform(0.83, 1.04, n)).astype("i4")
    return dict(
        model_scope="原模型内变参",
        paper_difference="多站点、固定就诊顺序和事前共同预约表沿用论文第 3 节的服务递推规则。普通与可利用空闲费用、普通与休闲等待费用分别抽取，诊疗工时保留日内相关性。",
    ), dict(
        duration=duration,
        wait=wait,
        leisure=wait * rng.uniform(0.12, 0.83, k),
        idle=idle,
        recover=idle * rng.uniform(0.19, 0.76, n),
        overtime=rng.uniform(0.7, 1.9, n),
        hours=horizon,
    )


def structure(d, a):
    p = a["duration"]
    h, k, n = p.shape
    return dict(
        unequal_patient_cost_rates=bool(np.all(a["leisure"] < a["wait"])),
        unequal_station_cost_rates=bool(np.all(a["recover"] < a["idle"])),
        distinct_joint_histories=bool(len(np.unique(p.reshape(h, -1), axis=0)) == h),
        nonconstant_patient_and_station_costs=bool(np.ptp(a["wait"]) > 0 and np.ptp(a["idle"]) > 0),
    )


PROBLEM = "P0001"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "500003"}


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
