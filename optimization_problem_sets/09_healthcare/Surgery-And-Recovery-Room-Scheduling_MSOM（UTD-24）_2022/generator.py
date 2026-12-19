#!/usr/bin/env python3
"""P0012 · 固定手术室与恢复室容量下的无等待手术安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    count, R = (5, [2, 2]) if smoke else (32, [5, 4]) if medium else (185, [18, 16])
    pairs = np.array(
        [(i, j) for i in range(2, 7 if smoke else 25) for j in range(2, 7 if smoke else 23)]
    )
    duration = pairs[rng.choice(len(pairs), count, replace=False)].astype("i2")
    # List scheduling complete operations on min(R) pairs of rooms guarantees
    # feasibility by this horizon even if each pair remains reserved throughout.
    combined = duration.sum(axis=1)
    K = int(np.ceil(combined.sum() / min(R))) + int(combined.max())
    T = int(np.floor(0.85 * np.min(duration.sum(axis=0) / np.asarray(R))))
    return dict(
        model_scope="原模型内变参",
        paper_difference="沿用两阶段不可等待转运、固定手术室与恢复室和逐室加班费用。两类工时组合逐患者不同，正常工时不足以完成全部手术和恢复。",
        slots=K,
        regular=T,
        rooms=R,
    ), dict(duration=duration, overtime=rng.uniform(1, 4, 2), fixed=rng.uniform(9, 15, 2))


def structure(d, a):
    dur = a["duration"]
    cap = np.asarray(d["rooms"])
    return dict(
        unavoidable_overtime_both_stages=bool(np.all(dur.sum(axis=0) > d["regular"] * cap)),
        distinct_surgery_recovery_pairs=bool(len(np.unique(dur, axis=0)) == len(dur)),
        different_patient_orderings=bool(np.any(np.diff(dur[np.argsort(dur[:, 0]), 1]) < 0)),
        positive_room_costs=bool(np.all(a["overtime"] > 0) and np.all(a["fixed"] > 0)),
    )


PROBLEM = "P0012"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "307"}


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
