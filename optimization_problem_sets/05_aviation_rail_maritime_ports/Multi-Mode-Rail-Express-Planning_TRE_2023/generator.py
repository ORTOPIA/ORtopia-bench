#!/usr/bin/env python3
"""P0353 · 多种运输方式的高铁货运安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    o, b, n, r = (2, 2, 3, 3) if smoke else (3, 3, 20, 8) if medium else (5, 5, 87, 16)
    pairs = [(i, (i + step) % b) for step in (0, 1) for i in range(o)] if not smoke else [(0, 0), (0, 1)]
    yd = np.array(pairs, dtype=np.int32)
    y = len(yd)
    size = o + b + n
    xy = rng.uniform(0, 1, (size, 2))
    geo = np.linalg.norm(xy[:, None] - xy[None, :], axis=-1)
    distance = (3 + 55 * geo) * rng.uniform(0.95, 1.7, (size, size))
    run = 0.5 + distance * rng.uniform(0.10, 0.29, (size, size))
    np.fill_diagonal(distance, 0)
    np.fill_diagonal(run, 0)
    demand = rng.integers(3, 11, (y, r))
    terminal = rng.uniform(0.55, 0.82, o + b) * np.bincount(
        np.r_[yd[:, 0], o + yd[:, 1]], weights=np.tile(demand.sum(axis=1), 2), minlength=o + b
    )
    if smoke:
        terminal[terminal == 0] = 1.0
    return dict(
        origins=o,
        destinations=b,
        intermediate=n,
        classes=r,
        od_pairs=y,
        handling=0.32,
        coach_capacity=4 if smoke else 12,
        coach_cost=2.6,
        unload_time=0.11,
        time_cost=0.23,
        scope="Standalone deterministic M0 with all three OD-specific train modes, endogenous dedicated departures and paths, capacity shared across cargo classes and OD pairs, mandatory paths for unused dedicated classes.",
    ), dict(
        od=yd,
        coordinates=xy,
        distance=distance,
        run=run,
        track_capacity=rng.integers(3, 12, (size, size)),
        demand=demand,
        price=rng.uniform(4.8, 12.2, r),
        shortfall=rng.uniform(0.7, 2.3, r),
        ready=rng.uniform(0, 10, r),
        due=rng.uniform(23, 42, r),
        station=terminal,
        train_cap=np.column_stack((rng.uniform(0.15, 0.36, y), rng.uniform(0.20, 0.49, y)))
        * demand.sum(axis=1)[:, None],
        dwell_capacity=rng.uniform(0.14, 0.46, (y, 2, 2)) * demand.sum(axis=1)[:, None, None],
        fixed_time=rng.uniform(6, 19, (y, 2)),
        fixed_run=rng.uniform(5.0, 13.0, (y, 2)),
        reserved_distance=rng.uniform(8.0, 19.0, y),
        cost_coef=rng.uniform(0.03, 0.13, (y, 3)),
        open_cost=rng.uniform(4.0, 11.0, y),
    )


def topology(d):
    n = d["intermediate"]
    u, v = np.nonzero(~np.eye(n, dtype=bool))
    return np.r_[np.full(n, -1), u, np.arange(n)].astype(np.int32), np.r_[
        np.arange(n), v, np.full(n, n)
    ].astype(np.int32)


def structure(d, a):
    q = a["demand"]
    o = d["origins"]
    od = a["od"]
    tail, head = topology(d)
    f = a["fixed_time"][:, :, None]
    eligible = (f >= a["ready"]) & (f + a["fixed_run"][:, :, None] <= a["due"])
    mixed = bool(np.any(~eligible) & np.any(eligible))
    # A freight class can choose the two fixed timetables or the dedicated
    # service only when their capacity and deadline domains are nonempty.
    outbound = np.bincount(od[:, 0], weights=q.sum(axis=1), minlength=o)
    return dict(
        multiple_transport_modes=bool(
            a["cost_coef"].shape == (len(od), 3)
            and np.all(a["train_cap"] > 0)
            and np.all(a["dwell_capacity"] > 0)
            and d["coach_capacity"] > 0
            and np.any(eligible.all(axis=1))
        ),
        intermediate_routing_options=bool(d["intermediate"] >= 3 and len(tail) > 8),
        compatible_trains_are_od_specific=bool(len(set(map(tuple, od))) == len(od) and len(od) > 1),
        shared_terminal_quotas=bool(
            max(np.bincount(od[:, 0])) >= 2 and np.any(a["station"][:o] < outbound)
        ),
        modes_have_different_limits=bool(
            np.ptp(a["dwell_capacity"]) > 0.1 and np.ptp(a["train_cap"]) > 0.1
        ),
        heterogeneous_deadlines_and_bulk=bool(np.ptp(a["due"]) > 1 and np.ptp(q) > 0),
        individual_track_capacity_can_bind=bool(np.min(a["track_capacity"]) < np.max(q)),
        variable_fixed_departure_eligibility=mixed,
    )


PROBLEM = "P0353"
EXTENSION = False
SCOPE = "Standalone deterministic M0 with all three OD-specific train modes, endogenous dedicated departures and paths, capacity shared across cargo classes and OD pairs, mandatory paths for unused dedicated classes."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "170002"}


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
