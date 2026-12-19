#!/usr/bin/env python3
"""P0206 · 泊位岸桥人员与集卡协同

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    K, P, T, G, I = (
        (2, 6, 8, 2, 3) if smoke else (18, 19, 114, 3, 8) if medium else (124, 50, 265, 7, 18)
    )
    size = rng.integers(1, 3 if smoke else 5, K)
    if smoke:
        size[:] = [2, 1]
    work = rng.integers(2 if smoke else 6, 6 if smoke else 17, (K, int(size.max())))
    work[np.arange(work.shape[1])[None, :] >= size[:, None]] = 0
    release = rng.integers(1, 3 if smoke else max(2, int(0.35 * T)), K)
    staff = rng.integers(2, 6, I)
    availability = rng.random((I, T)) > 0.09
    crane = rng.choice([0, 1, 2, 3], (G, T), p=[0.045, 0.22, 0.54, 0.195])
    if smoke:
        availability[:] = True
        crane[:] = 2
        # Even the small fixture must require staff allocation across more than one slot.
        release[:] = rng.integers(1, 3)
        work[0, 0] = rng.integers(13, 16)
        availability[rng.integers(I), -1] = False
        crane[rng.integers(G), -1] = 1
    return dict(
        ships=K,
        sections=P,
        slots=T,
        cranes=G,
        workers=I,
        max_trucks=3,
        truck_rate=3.5,
        max_flow=12.0,
        scope="Full deterministic integrated berth, crane position/activation, staff assignment, truck capacity and bay loading model. The package retains the one-based berth limit and one idle interval in its ordered time exclusion.",
    ), dict(
        length=size,
        work=work,
        release=release,
        efficiency=staff,
        staff_available=availability.astype(np.uint8),
        crane_limit=crane,
        truck_supply=rng.integers(G + 1, 2 * G + 2, T),
    )


def structure(d, a):
    return dict(
        multiple_active_berthing_choices=bool(d["sections"] > max(a["length"]) + 1),
        multi_bay_work_conservation=bool(max(a["length"]) >= 2 and np.ptp(a["work"]) >= 1),
        competing_cranes_workers_and_trucks=bool(
            d["cranes"] >= 2
            and d["workers"] < 3 * d["cranes"]
            and min(a["truck_supply"]) < d["max_trucks"] * d["cranes"]
        ),
        nonidentical_shifts=bool(np.ptp(a["staff_available"]) and np.ptp(a["crane_limit"])),
        single_hour_completion_not_universal=bool(np.max(a["work"]) > d["max_flow"]),
        release_windows_overlap=bool(
            max(a["release"]) < d["slots"] - 1 and np.unique(a["release"]).size < d["ships"]
        ),
    )


PROBLEM = "P0206"
EXTENSION = False
SCOPE = "Full deterministic integrated berth, crane position/activation, staff assignment, truck capacity and bay loading model. The package retains the one-based berth limit and one idle interval in its ordered time exclusion."
DIFFERENCE = ""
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
