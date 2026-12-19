#!/usr/bin/env python3
"""P0067 · 当前配送路线与未来司机派遣安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    n, h, K = (6, 4, 4) if smoke else (138, 9, 69) if medium else (1040, 14, 247)
    coords = rng.uniform(0, 65, (n + 1, 2))
    coords[-1] = [31, 37]
    base = cdist(coords, coords)
    travel = (
        np.ceil(base * (1 + 0.1 * (coords[:, 0, None] < coords[:, 0])))
        + rng.integers(1, 7, (n + 1, n + 1))
    ).astype(np.int16)
    np.fill_diagonal(travel, 0)
    demands = rng.integers(1, 5, n, dtype=np.int16)
    k = np.arange(K + 1)
    rates = rng.uniform(0.55, 0.85, h)
    retention = np.zeros((h, h, K + 1), dtype=np.int16)
    for p in range(h):
        retention[p, p] = k
        for f in range(p + 1, min(h, p + 6)):
            retention[p, f] = np.floor(k * np.power(rates[p], f - p)).astype(int)
    if smoke:
        for p in range(h - 2):
            retention[p, p + 2] = np.floor(k * 0.5)
    clock = np.cumsum(rng.integers(10, 23, h))
    occupied = np.sort(rng.integers(1, 3 if smoke else 15, h + 1))[::-1]
    if smoke:
        occupied[:] = 0
    minimum = np.zeros(h, dtype=np.int16) if smoke else rng.integers(4, 13, h, dtype=np.int16)
    costs = np.rint(
        (rng.uniform(125, 300, h) if smoke else rng.uniform(2e5, 7e5, h))[:, None]
        / (1 + k[None, :]) ** 0.65
    ).astype(np.int32)
    return dict(
        customers=n,
        periods=h,
        fleet=K,
        capacity=10 if smoke else 18,
        latest_delivery=150 if smoke else 185,
        service=3,
        scope="Paper Section 5 AJRP F1 with fixed offline future cost and retention estimates, elementary current routes and strict future occupation only after the return threshold.",
    ), dict(
        travel=travel,
        demand=demands,
        clock=clock,
        occupied=occupied,
        minimum=minimum,
        costs=costs,
        retention=retention,
    )


def structure(d, a):
    n = d["customers"]
    q = a["demand"]
    H = d["periods"]
    return dict(
        three_stop_capacity=bool(np.sort(q)[:3].sum() <= d["capacity"]),
        directed_routes=bool(np.any(a["travel"] != a["travel"].T)),
        multiple_future_waves=bool(H >= 4),
        interactions_after_two_waves=bool(np.any(a["retention"][0, 2] > 0)),
        many_admissible_dispatches=bool(np.all(a["minimum"] + 2 <= d["fleet"])),
        nonconstant_costs=bool(np.all(np.ptp(a["costs"], axis=1) > 0)),
    )


PROBLEM = "P0067"
EXTENSION = False
SCOPE = "Paper Section 5 AJRP F1 with fixed offline future cost and retention estimates, elementary current routes and strict future occupation only after the return threshold."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "3", "--periods": "250002"}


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
