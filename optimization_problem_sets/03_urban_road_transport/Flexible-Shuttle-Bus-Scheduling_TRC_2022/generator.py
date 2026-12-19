#!/usr/bin/env python3
"""P0270 · 接驳车的班次、乘客匹配与站点时刻

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    B, K, S, P = (3, 2, 4, 4) if smoke else (22, 3, 9, 280) if medium else (201, 3, 12, 2670)
    now = 18.0
    state = np.arange(B) % 3
    current = np.where(state == 0, 0, rng.integers(1, max(2, S // 2), B))
    active = np.flatnonzero(state > 0)
    org = rng.integers(0, S - 1, P)
    dest = rng.integers(org + 1, S)
    oldorg = np.array([rng.integers(0, current[b]) for b in active])
    olddest = np.array([rng.integers(current[b] + 1, S) for b in active])
    org = np.r_[org, oldorg]
    dest = np.r_[dest, olddest]
    hist = now - rng.uniform(0.15, 0.95, B)
    return dict(
        buses=B,
        trips=K,
        stops=S,
        new=P,
        current_time=now,
        max_dwell=6.0,
        turnaround=2.4,
        departure_window=74.0,
        board_time=0.16,
        alight_time=0.11,
        wait_weight=1.7,
        ride_weight=0.85,
        activation_weight=1.0,
        big_m=360.0,
        scope="Source (1a) with idle, dwelling, and traveling buses; prior pickups, each later trip, free nonnegative maximum wait, and request-to-origin/destination time links.",
    ), dict(
        state=state,
        current=current,
        old_bus=active,
        org=org,
        dest=dest,
        size=rng.integers(1, 5, len(org)),
        want=now + rng.uniform(-1.4, 34.0, P),
        historical=now - rng.uniform(2.5, 9.0, len(active)),
        previous=hist,
        remaining=rng.uniform(0.05, 0.8, B),
        capacity=rng.integers(8, 16, B) if smoke else rng.integers(18, 40, B),
        fare=rng.uniform(2.8, 10.8, B),
        fast=rng.uniform(0.78, 1.36, B),
        slow=rng.uniform(0.48, 0.75, B),
        distance=rng.uniform(0.55, 1.8, S - 1),
        prev_end=now - rng.uniform(0.3, 7.0, B),
    )


def slots(d, a):
    B, K, P = d["buses"], d["trips"], d["new"]
    trip = np.arange(B * K, dtype=np.int32)
    vehicle = trip // K
    fresh = (trip % K > 0) | (a["state"][vehicle] == 0)
    start = np.where(fresh, 0, a["current"][vehicle])
    dwelling = (trip % K == 0) & (a["state"][vehicle] == 1)
    eligible = a["org"][None, :P] >= start[:, None]
    eligible &= ~(
        dwelling[:, None]
        & (a["org"][None, :P] == start[:, None])
        & (a["want"][None, :] > a["previous"][vehicle, None])
    )
    t, p = (x.astype(np.int32) for x in np.nonzero(eligible))
    t = np.r_[t, a["old_bus"] * K].astype(np.int32)
    p = np.r_[p, P + np.arange(len(a["old_bus"]))].astype(np.int32)
    return trip, vehicle, fresh, start, dwelling, t, p


def structure(d, a):
    _, _, _, _, _, t, p = slots(d, a)
    return dict(
        all_three_live_states=bool(len(np.unique(a["state"])) == 3),
        onboard_histories=bool(len(a["old_bus"]) > 0 and (a["historical"] < d["current_time"]).all()),
        competing_pickup_windows=bool(np.ptp(a["want"]) > 2 and (a["dest"] > a["org"]).all()),
        heterogeneous_fleet=bool(np.ptp(a["fare"]) > 0 and np.ptp(a["fast"]) > 0.01),
        multiple_feasible_assignments=bool(np.min(np.bincount(p)[: d["new"]]) > 1),
        finite_seat_and_dwell_capacity=bool(
            max(a["size"]) < min(a["capacity"]) and len(np.unique(a["size"])) > 1
        ),
        clock_relaxation_is_redundant=bool(
            d["current_time"]
            + d["departure_window"]
            + d["stops"] * d["max_dwell"]
            + d["trips"] * np.sum(a["distance"]) / min(a["slow"])
            + d["trips"] * d["turnaround"]
            < d["big_m"]
        ),
    )


PROBLEM = "P0270"
EXTENSION = False
SCOPE = "Source (1a) with idle, dwelling, and traveling buses; prior pickups, each later trip, free nonnegative maximum wait, and request-to-origin/destination time links."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "3013"}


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
