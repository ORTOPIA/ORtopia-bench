#!/usr/bin/env python3
"""P0085 · 选择现有停靠点的卡车与无人机联合配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, side = (7, 4.0) if smoke else (95, 13.0) if medium else (1480, 35.0)
    xy = rng.uniform(0, side, (n, 2))
    xy[0] = [0.44 * side, 0.53 * side]
    size = rng.uniform(0.1, 1.0, n)
    truck_only = size > 0.92
    # The depot is selected explicitly. Oversize orders must be truck stops.
    truck_only[0] = True
    if smoke:
        truck_only[1] = True
        truck_only[2:] = False
    reach = (3.65 - 1.45 * size) * rng.uniform(0.86, 1.15, n)
    reach[truck_only] = 0.0
    return dict(
        locations=n,
        stop_limit=int(np.ceil(0.74 * n)),
        available_drones=3 if smoke else 6,
        drone_opening=1.4 if smoke else 7.3,
        drone_per_km=0.47,
        truck_per_km=1.13,
        model="JOCR-R (1)-(12), discrete focal points, one visit per focal point, one out-and-back flight per unvisited customer.",
    ), dict(xy=xy, range=reach, payload=size)


def geography(a):
    dx = a["xy"][:, None, :] - a["xy"][None, :, :]
    euclid = np.linalg.norm(dx, axis=2)
    road = np.abs(dx).sum(axis=2)
    i, j = np.nonzero((euclid <= a["range"][:, None]) & (euclid > 0))
    return i.astype(np.int32), j.astype(np.int32), euclid[i, j], road


def structure(d, a):
    n = d["locations"]
    i, j, air, road = geography(a)
    occupied = set()
    # Verify capacity feasibility by finding disjoint feasible customer/focus
    # pairs; this routing-blind check supplies no decisions to the optimizer.
    for e in np.argsort(air):
        u, v = int(i[e]), int(j[e])
        if u not in occupied and v not in occupied:
            occupied.update((u, v))
    return dict(
        full_planar_support=bool(np.linalg.matrix_rank(a["xy"] - a["xy"].mean(axis=0)) == 2),
        overlapping_candidate_centers=bool(
            np.max(np.bincount(i, minlength=n)) > 2 and np.max(np.bincount(j, minlength=n)) > 2
        ),
        truck_only_and_flexible_orders=bool(np.any(a["range"][1:] == 0) and len(i) > 0),
        genuine_stop_budget=bool(n - len(occupied) // 2 <= d["stop_limit"] < n),
        road_and_flight_metrics_differ=bool(np.any(road[i, j] > air + 1e-5)),
        heterogeneous_ranges=bool(len(np.unique(a["range"])) > 2),
    )


PROBLEM = "P0085"
EXTENSION = False
SCOPE = "卡车与无人机联合分组和路径模型 JOCR-R"
DIFFERENCE = "从离散候选停靠点中选择卡车访问点，其余客户由无人机执行往返飞行。"
RETIRED_OPTIONS = {"--size": "782"}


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
