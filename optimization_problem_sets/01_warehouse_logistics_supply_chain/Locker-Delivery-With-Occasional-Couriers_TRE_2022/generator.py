#!/usr/bin/env python3
"""P0331 · 统筹包裹柜补给、上门配送与顺路配送员

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, l, h = (5, 2, 3) if smoke else (100, 3, 21) if medium else (1010, 3, 143)
    sites = rng.uniform(0.12, 0.88, (l + 1, 2))
    sites[0] = [0.51, 0.48]
    homes = rng.uniform(0, 1, (n, 2))
    personal = rng.uniform(0, 1, (h, 2))
    # No pickup customer selects the last locker a priori. The business can
    # open that locker for local fleet distribution if its replenishment pays.
    origin = np.argmin(np.linalg.norm(personal[:, None, :] - sites[None, :-1, :], axis=2), axis=1)
    if smoke:
        origin = np.array([0, 1, 0], dtype=int)
    demand = rng.integers(1, 5, n)
    own = rng.integers(1, 3, h)
    from_pickup = np.linalg.norm(homes[None, :, :] - sites[origin, None, :], axis=2)
    to_address = np.linalg.norm(homes[None, :, :] - personal[:, None, :], axis=2)
    waiver = np.linalg.norm(sites[origin] - personal, axis=1)
    excess = from_pickup + to_address - waiver[:, None]
    accept = rng.uniform(0.14, 0.36, h)
    courier, customer = (v.astype(np.int32) for v in np.nonzero(excess <= accept[:, None]))
    fee = (
        0.12
        + 0.45 * from_pickup[courier, customer]
        + 1.15 * excess[courier, customer]
        + rng.uniform(0, 0.16, len(courier))
    )
    compulsory = np.bincount(origin, weights=own, minlength=l + 1)[1:].astype(int)
    extra = np.maximum(4, np.ceil(demand.sum() * rng.uniform(0.17, 0.26, l))).astype(int)
    room = compulsory + extra
    Qs = int(max(max(room), 5) if smoke else np.ceil(max(room) * 1.38))
    limits = rng.integers(5, 12, l + 1) if smoke else rng.integers(17, 39, l + 1)
    return dict(
        customers=n,
        lockers=l,
        couriers=h,
        supply_capacity=Qs,
        scope="Paper equations (1)-(24): all depot and local road tours, locker replenishment, storage capacities and occasional courier assignment. Positive customer demands permit equivalent cumulative-load route bounds.",
    ), dict(
        sites=sites,
        homes=homes,
        demand=demand,
        own=own,
        origin=origin,
        courier=courier,
        customer=customer,
        fee=fee,
        room=room,
        limit=limits,
        cost_scale=rng.uniform(0.72, 1.24, l + 1),
        road_axis=rng.uniform(0.18, 0.70, (l + 1, 2)),
        supply_scale=np.array([1.15]),
        supply_axis=np.array([0.28, 0.21]),
    )


def structure(d, a):
    n, L = d["customers"], d["lockers"]
    required = np.bincount(a["origin"], weights=a["own"], minlength=L + 1)[1:]
    return dict(
        free_locker_opening=bool(np.any(required == 0) and np.any(required > 0)),
        room_above_mandatory_below_total=bool(
            np.all(a["room"] > required) and np.all(a["room"] - required < a["demand"].sum())
        ),
        competing_courier_and_fleet_modes=bool(
            len(a["courier"]) and max(np.bincount(a["courier"], minlength=d["couriers"])) >= 2
        ),
        noncollinear_home_road_geometry=bool(
            np.linalg.matrix_rank(a["homes"] - a["homes"].mean(axis=0)) == 2
        ),
        distinct_fleet_road_costs=bool(
            np.ptp(a["cost_scale"]) > 0 and np.linalg.matrix_rank(a["road_axis"]) == 2
        ),
        feasible_professional_service=bool(
            np.max(a["demand"]) <= min(a["limit"]) and np.max(required) <= d["supply_capacity"]
        ),
        binding_multiple_professional_trips=bool(max(a["limit"]) < a["demand"].sum() and n >= 3),
    )


PROBLEM = "P0331"
EXTENSION = False
SCOPE = "Paper equations (1)-(24): all depot and local road tours, locker replenishment, storage capacities and occasional courier assignment. Positive customer demands permit equivalent cumulative-load route bounds."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "126", "--two-delivery-locker-buffer": None}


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
