#!/usr/bin/env python3
"""P0084 · 以正超额风险评分安排配送路线

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, k, t = (7, 2, 6) if smoke else (109, 3, 12) if medium else (1015, 4, 24)
    xy = rng.uniform(0, 1, (n + 1, 2))
    xy[0] = [0.46, 0.53]
    handling = rng.uniform(0.01, 0.032, n + 1)
    handling[0] = 0
    demand = rng.integers(2, 10, n)
    capacity = int(np.ceil(1.13 * demand.sum() / k) + np.max(demand) * (1 if smoke else 0))
    tau = float(1.1 * (0.68 * np.sqrt(n) / k + 0.021 * n / k + 0.68))
    # Each scenario changes directional travel independently across four districts.
    severity = np.exp(rng.normal(0.07, 0.54, (t, 16)))
    intercept = rng.uniform(-0.34, 0.34, t) * tau
    return dict(
        customers=n,
        vehicles=k,
        scenarios=t,
        capacity=capacity,
        tau=tau,
        rho=1.3,
        model="Archived scaled deterministic positive-part risk surrogate. Positive cumulative loads enforce all rounded capacity cuts on integer routes; direction/district travel aggregates evaluate the exact finite affine risks.",
    ), dict(xy=xy, handling=handling, demand=demand, severity=severity, intercept=intercept)


def roads(a):
    xy = a["xy"]
    tail, head = (v.astype(np.int32) for v in np.nonzero(~np.eye(len(xy), dtype=bool)))
    delta = xy[head] - xy[tail]
    direction = np.where(abs(delta[:, 0]) >= abs(delta[:, 1]), delta[:, 0] < 0, 2 + (delta[:, 1] < 0))
    district = (xy[tail, 0] >= 0.5).astype(np.int32) + 2 * (xy[tail, 1] >= 0.5)
    bucket = 4 * district + direction
    base = np.hypot(delta[:, 0], delta[:, 1]) + a["handling"][head]
    return tail, head, bucket, base


def structure(d, a):
    _, _, cells, base = roads(a)
    n = d["customers"]
    k = d["vehicles"]
    cap = d["capacity"]
    # For list scheduling arbitrary demands across k trucks, the last job
    # assigned to any truck starts below the average; this guarantees a packing.
    return dict(
        two_dimensional=bool(np.linalg.matrix_rank(a["xy"] - a["xy"].mean(axis=0)) == 2),
        complete_noncollinear_roads=bool(len(base) == n * (n + 1) and np.unique(base).size > n),
        multiple_capacity_limited_routes=bool(cap < a["demand"].sum() and cap >= a["demand"].mean()),
        capacity_feasible=bool(cap >= a["demand"].sum() / k + (k - 1) / k * np.max(a["demand"])),
        nonproportional_weather=bool(np.linalg.matrix_rank(a["severity"][:, np.unique(cells)]) >= 3),
        heterogeneous_hinges=bool(np.ptp(a["intercept"]) > 0.1 * d["tau"] and np.all(a["demand"] > 0)),
    )


PROBLEM = "P0084"
EXTENSION = False
SCOPE = "归档有限正部风险替代模型"
DIFFERENCE = "路线风险按归档的有限组仿射函数及其正部计算；所得目标与界限针对这个风险替代式。"
RETIRED_OPTIONS = {"--delivery-corridor": None, "--size": "1006"}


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
