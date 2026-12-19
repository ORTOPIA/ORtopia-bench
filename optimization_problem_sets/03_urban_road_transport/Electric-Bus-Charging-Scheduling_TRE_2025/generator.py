#!/usr/bin/env python3
"""P0348 · 按分时费用安排电动公交班次与满充

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


LARGE_TRIPS = 1450


def _draw(rng, smoke, medium=False):
    small = smoke
    n, s = (8, 5) if small else (180, 12) if medium else (LARGE_TRIPS, 38)
    xy = rng.uniform(0, 1, (s + 2, 2))
    dist = np.linalg.norm(xy[:, None, :] - xy[None, :, :], axis=2)
    travel = np.rint(dist * (5 if small else 26)).astype("i4")
    energy = np.rint(dist * (4 if small else 16)).astype("i4")
    origin = rng.integers(0, s, n)
    destination = (origin + rng.integers(1, s, n)) % s
    if small:
        start = np.array([0, 5, 17, 24, 39, 52, 67, 80]) + rng.integers(0, 3, n)
        duration = rng.integers(6, 11, n)
        use = rng.integers(14, 22, n)
        breaks = np.array([0, 20, 48, 68, 100, 160])
        price = np.array([2, 6, 1, 5, 2])
    else:
        start = np.sort(rng.integers(0, 881, n))
        duration = 7 + travel[origin, destination] + rng.integers(2, 13, n)
        use = 6 + energy[origin, destination] + rng.integers(2, 12, n)
        breaks = np.array([0, 120, 270, 415, 590, 720, 870, 1080])
        price = np.array([2, 7, 3, 1, 4, 8, 2])
    return dict(
        capacity=49 if small else 116,
        charge_rate=3,
        max_buses=3 if small else 27 if medium else 175,
        fixed_cost=95 if small else 315,
        depot=s,
        station=s + 1,
        model_scope="Original scheduled trips, time-of-use prices and immediate full recharge",
        paper_difference="Synthetic urban terminals and timetabled trips. Each trip may recharge at the unique station before its successor. Identical station visit copies are eliminated by indexing a recharge by its predecessor. Full battery levels and the integral over each electricity price block are exact.",
    ), dict(
        origin=origin,
        destination=destination,
        start=start,
        finish=start + duration,
        use=use,
        travel=travel,
        energy=energy,
        breaks=breaks,
        price=price,
    )


def trip_data(d, a):
    origin, end = a["origin"], a["destination"]
    D, R = d["depot"], d["station"]
    return (
        a["energy"][D, origin],
        a["energy"][end, D],
        a["energy"][end, R],
        a["energy"][R, origin],
        a["finish"] + a["travel"][end, R],
        a["start"] - a["travel"][R, origin],
    )


def links(d, a):
    Q = d["capacity"]
    g = d["charge_rate"]
    origin, end = a["origin"], a["destination"]
    _, back, to_r, from_r, at_r, leave_r = trip_data(d, a)
    minimum = a["use"] + np.minimum(back, to_r)
    dead = a["energy"][end[:, None], origin]
    direct = (a["finish"][:, None] + a["travel"][end[:, None], origin] <= a["start"]) & (
        Q - a["use"][:, None] - dead >= minimum
    )
    charge = ((leave_r[None, :] - at_r[:, None]) * g >= (a["use"] + to_r)[:, None]) & (
        Q - from_r >= minimum
    )[None, :]
    i, j = np.nonzero(direct)
    p, q = np.nonzero(charge)
    return i.astype("i4"), j.astype("i4"), dead[i, j], p.astype("i4"), q.astype("i4")


def structure(d, a):
    first, last, to_r, from_r, at, leave = trip_data(d, a)
    Q = d["capacity"]
    n = len(at)
    i, j, _, p, q = links(d, a)
    # A route with three revenue trips and two attainable full recharges
    # refutes the two-wave matching reduction. Test a valid first and last
    # leg, including their energy costs, without saving a route.
    first_feasible = (first[p] + a["use"][p] + to_r[p] <= Q) & (
        (leave[q] - at[p]) * d["charge_rate"] >= first[p] + a["use"][p] + to_r[p]
    )
    second_feasible = (
        (from_r[p] + a["use"][p] + to_r[p] <= Q)
        & ((leave[q] - at[p]) * d["charge_rate"] >= from_r[p] + a["use"][p] + to_r[p])
        & (from_r[q] + a["use"][q] + last[q] <= Q)
    )
    incoming = np.bincount(q[first_feasible], minlength=n)
    outgoing = np.bincount(p[second_feasible], minlength=n)
    # Direct and recharge links each have a binary decision. Every
    # direct link contributes the two bounds of its SOC recursion.
    return dict(
        large_model_size=bool(n < LARGE_TRIPS or min(len(i) + len(p), 2 * len(i)) > 1_000_000),
        attainable_three_trip_chain=bool(np.any((incoming > 0) & (outgoing > 0))),
        variable_departures=bool(len(np.unique(a["start"])) >= min(n, 120)),
        positive_nonconstant_prices=bool(a["price"].min() > 0 and np.ptp(a["price"]) > 0),
        every_trip_possible_from_depot=bool(np.all(first + a["use"] + last <= Q)),
        both_connection_types=bool(len(i) > 0 and len(p) > 0),
        mandatory_charging_from_total_demand=(
            bool(a["use"].sum() > d["max_buses"] * Q) if n > 10 else bool(a["use"].sum() > Q)
        ),
        station_cost_can_cross_price_boundary=bool(
            np.any(
                (at[:, None] < a["breaks"][1:-1])
                & (at[:, None] + Q / d["charge_rate"] > a["breaks"][1:-1])
            )
        ),
        many_trips_per_vehicle=bool(n > 2 * d["max_buses"]),
    )


PROBLEM = "P0348"
EXTENSION = False
SCOPE = "Original scheduled trips, time-of-use prices and immediate full recharge"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1002"}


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
