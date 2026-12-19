#!/usr/bin/env python3
"""P0470 · 卡车与无人机启用、配送路径及等待时间规划问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small=False, medium=False):
    n, m, scenarios = (4, 2, 4) if small else (10, 3, 112) if medium else (12, 3, 8192)
    grid=np.delete(np.arange(225),112)
    neighborhood=grid[(np.abs(grid//15-7)+np.abs(grid%15-7))<=2]
    near=rng.choice(neighborhood,3,replace=False)
    points=np.r_[near,rng.choice(np.setdiff1d(grid,near),n-3,replace=False)]
    coords = np.vstack(([7, 7], np.column_stack(np.divmod(points, 15)), [7, 7])).astype("i2")
    delta = coords[:, None].astype("i4") - coords[None, :]
    road = np.abs(delta).sum(axis=2).astype("i2")
    # Euclidean flight distances at a resolution of 1/16 distance unit, then
    # constant drone speed; all generated coefficients have exact tick values.
    air = np.rint(16 * np.sqrt(np.square(delta).sum(axis=2))).astype("i2")
    demand = np.r_[0, rng.integers(1, 7, n), 0].astype("i2")
    demand[1:3] = rng.integers(1,3,2)
    demand[n] = max(6, demand[n])
    demand[3]=max(3,demand[3])
    eligible = np.where((demand > 0) & (demand <= 4))[0].astype("i2")
    opening = np.r_[0, rng.integers(28, 340, n), 0].astype("i2")
    window = np.r_[0, rng.integers(20, 92, n), 0].astype("i2")
    service = np.r_[0, rng.integers(8, 24, n), 0].astype("i2")
    flight_service = np.r_[0, rng.integers(5, 16, n), 0].astype("i2")
    speed_class = rng.integers(0, 3, (scenarios, n + 1, n + 1), dtype="u1")
    # The complete admissible directed graph excludes self loops. Both copies
    # of the depot have the same location and a zero-length direct arc.
    for i in range(1, n + 1):
        speed_class[:, i, i - 1] = 0
    speed_class[:, 0, n] = 0
    d = dict(
        customers=n,
        pairs=m,
        scenarios=scenarios,
        tick=16,
        truck_capacity=int(np.ceil(demand.sum() / m)) + 3,
        drone_capacity=4,
        truck_ticks_per_unit=[5,7,9],
        drone_ticks_per_air_tick=1,
        endurance=210,
        launch=4,
        retrieval=5,
        depot_end=480,
        big_m=32768,
        truck_cost=5,
        flight_cost=2,
        deployment_cost=70,
        early_cost=1,
        late_cost=3,
        scope="Full original two-stage sampled truck/drone Eq. (21). Shared first-stage tours, soft-window waiting and synchronization adapt to each sampled arc-time realization.",
        input_convention="Monetary coefficients are per recorded distance/time tick. Euclidean flight distances are rounded once to 1/16, as measured distance inputs. Truck speed is sampled independently by arc and scenario. Payload, energy, time windows and truck capacity are finite.",
        search_scope="The lower bound covers all source routes and dwell decisions. Upper bounds are feasible policies searched over paired truck routes, synchronized sorties and scenario-specific dwell. A positive gap certifies bounds only.",
    )
    return d, dict(
        coords=coords,
        road=road,
        air=air,
        demand=demand,
        eligible=eligible,
        opening=opening,
        closing=opening + window,
        service=service,
        flight_service=flight_service,
        speed_class=speed_class,
        return_cost=rng.integers(5, 10, m, dtype="i2"),
    )


def structure(d, a):
    n = d["customers"]
    return dict(
        heterogeneous_travel=np.any(np.ptp(a["speed_class"], axis=0) > 0),
        shared_payload=np.max(a["demand"]) <= d["truck_capacity"] < a["demand"].sum(),
        alternative_modes=1 < len(a["eligible"]) < n,
        coupled_windows=np.ptp(a["opening"][1:-1]) > 0
        and np.all(a["closing"][1:-1] > a["opening"][1:-1]),
    )


PROBLEM = "P0470"
EXTENSION = False
SCOPE = "Full original two-stage sampled truck/drone Eq. (21). Shared first-stage tours, soft-window waiting and synchronization adapt to each sampled arc-time realization."
DIFFERENCE = "各情景共用先行路线，在观测行驶耗时后调整等待与同步。全域界覆盖可行路线和停留决策。"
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
