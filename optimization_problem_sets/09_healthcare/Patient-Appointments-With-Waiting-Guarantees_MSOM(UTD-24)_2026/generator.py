#!/usr/bin/env python3
"""P0023 · 带到诊不确定性与等待承诺的预约安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 3 if smoke else 27 if medium else 153
    k = 2 if smoke else 17 if medium else 99
    durations = rng.integers(3, 17, n).astype(float)
    limits = rng.integers(3, 16, n).astype(float)
    prices = (rng.permutation(n + 1) + 0.5) / (n + 1) * 4 + 1.0
    L = int(round(durations.sum() * 0.78))
    return dict(
        patients=n,
        showups=k,
        horizon=L,
        big_m=2 * (L + int(durations.sum())) + 200,
        overtime_cost=7.7,
        formulation="Archived finite-M single-duration RASWTG with endogenous permutation, proper k show-ups, early and late labels, patient-specific waiting guarantees and endogenous priced idle breakpoints.",
    ), dict(duration=durations, wait=limits, price=prices)


def structure(d, a):
    n, k = d["patients"], d["showups"]
    return dict(
        proper_showups=0 < k < n,
        heterogeneous_service=bool(np.ptp(a["duration"]) > 0),
        patient_specific_waits=bool(np.ptp(a["wait"]) > 0),
        distinct_breakpoint_prices=len(np.unique(a["price"])) == n + 1,
        both_labels=n - k > 0 and k > 0,
        finite_M_cost_comparisons=bool(d["big_m"] >= a["duration"].max() * a["price"].max()),
    )


PROBLEM = "P0023"
EXTENSION = False
SCOPE = "归档有限 M 预约调度模型"
DIFFERENCE = "保留可选顺序、依标签而异的缺席和逐病人等待保证，以及按断点计费的空闲时间。"
RETIRED_OPTIONS = {"--size": "1002"}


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
