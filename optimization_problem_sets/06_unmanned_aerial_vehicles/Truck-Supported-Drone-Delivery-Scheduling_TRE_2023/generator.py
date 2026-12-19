#!/usr/bin/env python3
"""P0189 · 多卡车与多无人机协同配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    R, C, K, D = (3, 3, 2, 2) if smoke else (48, 35, 2, 2) if medium else (1005, 138, 2, 2)
    depot = np.array([[0.46, 0.55]])
    road = np.vstack((depot, rng.uniform(0, 1, (R, 2)), depot))
    home = rng.uniform(0, 1, (C, 2))
    demand = rng.integers(1, 6, C)
    limit = int(np.ceil(demand.sum() / K + max(demand) * (1 - 1 / K)))
    if smoke:
        limit = int(np.ceil(demand.sum() * 0.7))
    # Earliest-service times and deadlines are expressed in minutes.
    due = rng.uniform(3.0, 13.0 if smoke else 85.0, C)
    return dict(
        stops=R,
        customers=C,
        teams=K,
        drones=D,
        capacity=limit,
        truck_cost=1.18,
        air_cost=0.83,
        late_cost=1.95,
        open_cost=4.9,
        scope="Complete M2 (33), heterogeneous shipment demands, two drones per team, all ground and airborne arcs and synchronized delivery/rendezvous times.",
    ), dict(road=road, home=home, demand=demand, due=due)


def geometry(d, a):
    R = d["stops"]
    i, j = np.nonzero(np.arange(R + 1)[:, None] != np.arange(1, R + 2)[None, :])
    i = i.astype(np.int32)
    j = (j + 1).astype(np.int32)
    delta = a["road"][j] - a["road"][i]
    truck = 8.0 * (np.linalg.norm(delta, axis=1) + 0.28 * np.abs(delta).sum(axis=1))
    flight = 4.1 * np.linalg.norm(a["road"][:, None] - a["home"][None, :, :], axis=2) + 0.08
    return i, j, truck, flight


def structure(d, a):
    R, C, D = d["stops"], d["customers"], d["drones"]
    i, j, road, air = geometry(d, a)
    return dict(
        team_capacities_compete=bool(max(a["demand"]) <= d["capacity"] < sum(a["demand"])),
        multiple_onboard_drones=bool(D >= 2 and len(a["home"]) >= D),
        many_possible_launch_and_recovery_stops=bool(R >= 3 and (R + 1) * D * d["teams"] > C),
        genuine_planar_geography=bool(np.linalg.matrix_rank(a["road"] - a["road"].mean(axis=0)) == 2),
        synchronized_timing=bool(np.all(air > 0) and np.all(road[(i + j != R + 1) | (i > 0)] > 0)),
        different_promised_dates=bool(np.ptp(a["due"]) > 1),
    )


PROBLEM = "P0189"
EXTENSION = False
SCOPE = "Complete M2 (33), heterogeneous shipment demands, two drones per team, all ground and airborne arcs and synchronized delivery/rendezvous times."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "587"}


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
