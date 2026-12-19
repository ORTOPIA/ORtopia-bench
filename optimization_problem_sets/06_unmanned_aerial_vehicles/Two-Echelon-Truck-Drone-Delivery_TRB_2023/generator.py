#!/usr/bin/env python3
"""P0072 · 卡车携带无人机的两级客户配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, eligible, trucks, drones = (
        (5, 3, 2, 2) if smoke else (43, 23, 6, 5) if medium else (201, 110, 26, 25)
    )
    grid = rng.choice(65 * 65, n, replace=False)
    coords = np.vstack(([32.5, 32.5], np.column_stack(np.divmod(grid, 65))))
    delta = coords[None, :, :] - coords[:, None, :]
    distance = np.sqrt((delta**2).sum(axis=2))
    # Eastbound and river-crossing traffic alter truck travel. Air travel
    # includes a smaller direction-dependent wind component.
    river = (coords[:, 0, None] < 29) != (coords[None, :, 0] < 29)
    truck = np.ceil(0.86 * abs(delta).sum(axis=2) + 0.14 * np.maximum(delta[:, :, 0], 0) + river * 7)
    air = np.ceil(0.40 * distance + 0.045 * np.maximum(delta[:, :, 1], 0))
    q = rng.integers(2, 9, n)
    service = rng.integers(3, 10, n)
    drone_service = rng.integers(1, 5, n)
    energy = air[1:, 1 : eligible + 1] + air[1 : eligible + 1, 1:].T
    feasible = (energy > 0) & (energy <= (44 if smoke else 30))
    limit = 350 if smoke else 405
    deadlines = np.r_[limit, rng.integers(int(0.73 * limit), limit + 1, n)]
    description = dict(
        customers=n,
        eligible=eligible,
        trucks=trucks,
        drones=drones,
        capacity=int(np.ceil(q.sum() / trucks * 1.55)) + 3,
        rack=2,
        drone_weight=2,
        launch_time=2,
        big_m=int(3 * limit + 200),
        paper_distinction="All 24 archived truck/drone constraint families plus its physical single-owner correction C25. Real drone inventory is scarce, so ownership can constrain decisions. Synthetic asymmetric road and drone times and finite range replace the archived depot-star data.",
    )
    return description, dict(
        coords=coords,
        road=truck,
        air=air,
        q=q,
        service=service,
        drone_service=drone_service,
        energy_ok=feasible,
        deadlines=deadlines,
    )


def structure(d, a):
    e = a["energy_ok"]
    checks = dict(
        complete_directed_road=bool(np.all(a["road"][~np.eye(len(a["road"]), dtype=bool)] > 0)),
        trucks_must_cover_multiple_stops=d["customers"] - d["eligible"] >= d["trucks"],
        scarce_drone_inventory=d["drones"] < d["trucks"] * d["rack"],
        drone_launch_options=bool(e.any() and np.max(e.sum(axis=0)) >= 2),
        range_excludes_sorties=bool((~e).any()),
        vehicle_capacity=bool(d["capacity"] < a["q"].sum()),
        heterogeneous_due_dates=bool(np.ptp(a["deadlines"]) > 0),
    )
    if d["customers"] == 201:
        # The truck arc binaries are fixed in number. Each energy-feasible
        # sortie produces two sequencing rows per other eligible delivery.
        n = d["customers"]
        truck_arcs = d["trucks"] * n * (n + 1)
        sequence_rows = 2 * int(np.count_nonzero(e)) * (d["eligible"] - 1)
        checks["large_model_size"] = min(truck_arcs, sequence_rows) > 1_000_000
    return checks


PROBLEM = "P0072"
EXTENSION = False
SCOPE = "卡车与随车无人机两级路径模型"
DIFFERENCE = "卡车走闭合路线，无人机可多次起降；合成路网分别给出地面交通和飞行耗时。"
RETIRED_OPTIONS = {"--truck-network": None, "--truck-ring": None, "--size": "710"}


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
