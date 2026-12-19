#!/usr/bin/env python3
"""P0114 · 单终点站一个滚动时段的电动公交发车与充电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    b, k, h, m = (3, 2, 2, 5) if small else (175, 10, 24, 10) if medium else (960, 55, 24, 12)
    duration = 30 if small else 120
    if small:
        service = np.array([1, 1])
        dead = np.array([1, 1])
        beta = rng.permutation([32.0, 58.0, 73.0])
        arrival = rng.permutation([0.0, 1.0, 7.0])
    else:
        service = rng.integers(15, 18, k)
        dead = rng.integers(5, 8, k)
        beta = rng.uniform(22, 76, b)
        arrival = rng.uniform(0, 45, b)
    return dict(
        buses=b,
        routes=k,
        max_departures=h,
        charge_slots=m,
        duration=duration,
        chargers=1 if small else 6 if medium else 36,
        soc_per_slot=9.0,
        cost_service=18.0,
        cost_deadhead=8.0,
        reward_charge=0.25,
        cost_deficit=0.12,
        model_scope="Single-terminal RHMILP (33)–(55), frozen P0114 paper pp. 10–12.",
        paper_difference="Synthetic mixed service and deadhead targets, heterogeneous SOC, arrivals and route energy demands. The DRL deadhead targets are fixed inputs as in the one-period RHMILP. A one-hot departure count gives the exact count-dependent grid of departure times, including the idle count.",
    ), dict(
        target_service=service,
        target_deadhead=dead,
        arrival=arrival,
        battery=beta,
        service_soc=rng.uniform(54 if small else 66, 78 if small else 84, k),
        deadhead_soc=rng.uniform(14, 21, k),
    )


def structure(d, a):
    target = a["target_service"] + a["target_deadhead"]
    S = int(a["target_service"].sum())
    b = d["buses"]
    v = d["duration"]
    checks = dict(
        nonzero_service_and_deadhead=bool(
            np.all(a["target_service"] > 0) and np.all(a["target_deadhead"] > 0)
        ),
        targets_individually_possible=bool(np.all(target <= d["max_departures"])),
        joint_target_fleet_conflict=bool(target.sum() > b),
        heterogeneous_energy=bool(np.ptp(a["service_soc"]) > 0 and np.ptp(a["battery"]) > 1),
        all_bus_slot_route_assignments_individually_available=bool(
            a["arrival"].max() <= v / 2 and a["deadhead_soc"].max() < a["battery"].min()
        ),
        shared_chargers=bool(
            d["chargers"] < b and np.count_nonzero(a["arrival"] <= v * 0.5 - 1) > d["chargers"]
        ),
    )
    if b > 3:
        # Even charging every plug all period and allocating the most-charged
        # S buses to service cannot supply all target trips' required SOC.
        checks["service_target_energy_conflict"] = bool(
            S <= b
            and np.dot(a["target_service"], a["service_soc"])
            > np.sort(a["battery"])[-S:].sum() + d["chargers"] * d["charge_slots"] * d["soc_per_slot"]
        )
        # Forming an h-th departure with h trips needs enough other buses at
        # each of the earlier clock times; this witness is independent of b,k.
        checks["all_headway_ranks_have_early_buses"] = all(
            np.count_nonzero(a["arrival"] <= v * (j + 0.5) / q) >= j + 2
            for q in range(1, d["max_departures"] + 1)
            for j in range(q - 1)
        )
    return checks


PROBLEM = "P0114"
EXTENSION = False
SCOPE = "Single-terminal RHMILP (33)–(55), frozen P0114 paper pp. 10–12."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "752"}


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
