#!/usr/bin/env python3
"""P0112 · 允许途中同步换乘的乘客接送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    n, K, R, roots, terms = (
        (6, 2, 2, 1, 1) if smoke else (18, 6, 28, 3, 4) if medium else (39, 16, 84, 3, 4)
    )
    h = n - roots - terms
    xy = rng.uniform(0, 50, (n, 2))
    dist = cdist(xy, xy)
    time = np.ceil(dist / 5).astype(np.int16) + rng.integers(1, 4, (n, n), dtype=np.int16)
    cost = np.ceil(dist * 2).astype(np.int16) + rng.integers(1, 17, (n, n), dtype=np.int16)
    np.fill_diagonal(time, 0)
    np.fill_diagonal(cost, 0)
    i, j = np.nonzero(~np.eye(h, dtype=bool))
    ix = rng.choice(len(i), R, replace=False)
    return dict(
        nodes=n,
        vehicles=K,
        requests=R,
        passenger_stops=h,
        alpha=2,
        beta=3,
        theta=1,
        delta=2,
        dwell_limit=40,
        big_m=4000,
        scope="Complete high-level PDPSET model, using separate travel-time and cost matrices, pairwise transfer synchronization, limited waiting at actual transfer stops and individual passenger routes.",
    ), dict(
        travel=time,
        cost=cost,
        origin=rng.integers(h, h + roots, K),
        terminal=rng.integers(h + roots, n, K),
        pickup=i[ix],
        delivery=j[ix],
        quantity=rng.integers(1, 3 if smoke else 4, R),
        capacity=np.ones(K, dtype=int) * 3 if smoke else rng.integers(14, 23, K),
    )


def structure(d, a):
    return dict(
        distinct_passenger_ods=len(set(zip(a["pickup"], a["delivery"]))) == d["requests"],
        heterogeneous_movement_costs=not np.all(a["travel"] == a["cost"]),
        many_distinct_stops=d["passenger_stops"] >= 4,
        heterogenous_vehicle_terminals=bool(
            d["vehicles"] <= 2 or (np.ptp(a["origin"]) and np.ptp(a["terminal"]))
        ),
        alternate_fleet_members=bool(d["vehicles"] >= 2 and min(a["capacity"]) >= max(a["quantity"])),
    )


PROBLEM = "P0112"
EXTENSION = False
SCOPE = "Complete high-level PDPSET model, using separate travel-time and cost matrices, pairwise transfer synchronization, limited waiting at actual transfer stops and individual passenger routes."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "2", "--fleet-size": "252"}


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
