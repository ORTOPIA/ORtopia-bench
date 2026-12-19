#!/usr/bin/env python3
"""P0536 · Sampling-Based-Appointment-Scheduling

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, h = (6, 7) if smoke else (24, 320) if medium else (96, 5009)
    maxima = rng.integers(5, 20, n)
    baseline = rng.uniform(0.17, 0.74, n)
    shock = rng.uniform(-0.16, 0.16, (h, 1))
    service = rng.binomial(maxima, np.clip(baseline + shock, 0.03, 0.97)).astype("i2")
    return dict(
        model_scope="原模型内变参",
        paper_difference="各观测独立抽取工作日强度，并保留每个作业的条件随机工时；预约表跨观测共用。",
    ), dict(maximum=maxima, service=service, late=rng.uniform(1, 3, n), idle=rng.uniform(0.7, 2, n))


def structure(d, a):
    h, n = a["service"].shape
    return dict(
        distinct_histories=bool(len(np.unique(a["service"], axis=0)) == h),
        no_injected_upper_paths=bool(not np.any(np.all(a["service"] == a["maximum"], axis=1))),
        varying_processing=bool(np.all(np.ptp(a["service"], axis=0) > 0)),
    )


PROBLEM = "P0536"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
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
