#!/usr/bin/env python3
"""P0148 · 考虑充电与电池退化的电动公交班次接续

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


LARGE_TRIPS = 224


def _draw(rng, small, medium=False):
    n = 6 if small else 52 if medium else LARGE_TRIPS
    start = (
        np.sort(rng.uniform(5, 650, n))
        if not small
        else np.array([5.0, 21.0, 41.0, 66.0, 94.0, 123.0]) + rng.uniform(0, 2, n)
    )
    stop = start + rng.uniform(10, 28, n)
    station = rng.uniform(0, 10, (2, 2))
    from_xy = rng.uniform(0, 10, (n, 2))
    to_xy = rng.uniform(0, 10, (n, 2))
    km = np.linalg.norm(to_xy[:, None, :] - from_xy[None, :, :], axis=2)
    pull = np.linalg.norm(station[:, None, :] - from_xy[None, :, :], axis=2)
    battery = rng.uniform([105, 140], [118, 158])
    use = rng.uniform([0.94, 1.12], [1.07, 1.30])
    trip = (rng.uniform(6, 12, n) + 0.7 * (stop - start) + np.linalg.norm(to_xy - from_xy, axis=1))[
        None, :
    ] * use[:, None]
    bounds = np.array([0.0, 0.19, 0.39, 0.60, 0.81, 1.0])
    wear = rng.uniform(0.06, 0.29, (2, 5)) + np.array([0.20, 0.04, 0, 0.12, 0.24])
    fleet = np.array([[1, 1], [1, 1]]) if small else np.array([[3, 10], [5, 9]])
    desc = dict(
        trips=n,
        depots=2,
        types=2,
        low=0.12,
        high=0.90,
        minimum_turn=2.0,
        electricity=float(rng.uniform(0.16, 0.29)),
        charging_rate=float(rng.uniform(0.90, 1.15)),
        model_scope="Conditional energy activation of the archived multi-depot electric bus model with partial charging and piecewise SOC degradation.",
        paper_difference="Same repair and cost scope as the audited model. Calendar, vehicle and wear inputs are independently drawn. The non-costed initial deadhead degradation block is implied by source SOC and trip-start activation. On a selected connection billed charge equals delivered charge and time equals charge divided by rate; these exact identities have been substituted.",
    )
    return desc, dict(
        start=start,
        finish=stop,
        dead_minutes=1.0 + 1.3 * km,
        dead_kwh=use[:, None, None] * km[None, :, :],
        initial_kwh=use[None, :, None] * pull[:, None, :],
        trip_kwh=trip,
        battery=battery,
        band=bounds,
        wear=wear,
        peak=(np.floor(start / 90).astype(int) % 3 == 1),
        fleet=fleet,
        fixed=rng.uniform([260, 400], [330, 510]),
    )


def connections(d, a):
    n = d["trips"]
    G = d["types"] * d["depots"]
    gap = a["start"][None, :] - a["finish"][:, None] - d["minimum_turn"] - a["dead_minutes"]
    admissible = np.broadcast_to((gap >= 0)[None, :, :], (G, n, n)).copy()
    restricted = (~a["peak"][:, None]) & a["peak"][None, :]
    for g in range(0, G, 2):
        admissible[g] &= ~restricted
    g, i, j = np.nonzero(admissible)
    return g, i, j, gap[i, j]


def structure(d, a):
    g, i, j, mins = connections(d, a)
    n = d["trips"]
    best = np.ones(n, dtype=int)
    for k in range(n):
        predecessors = i[(j == k) & (g == 1)]
        if len(predecessors):
            best[k] = 1 + best[predecessors].max()
    # A trip or a feasible transfer contributes two variables and at least
    # three rows per SOC band. Count both charging and deadhead wear.
    segments = (len(a["band"]) - 1) * (n * d["types"] * d["depots"] + 2 * len(i))
    return dict(
        large_model_size=bool(n < LARGE_TRIPS or 2 * segments > 1_000_000),
        longer_than_two_trip_duty=int(best.max()) >= 3,
        partial_recharge_windows=bool(
            np.any((mins > 0) & (mins * d["charging_rate"] < 0.3 * a["battery"][g % 2]))
        ),
        nonuniform_band_wear=bool(np.min(np.ptp(a["wear"], axis=1)) > 0.05),
        multiple_depots_and_types=d["types"] > 1 and d["depots"] > 1,
        trip_and_empty_leg_energy_positive=bool(
            np.min(a["trip_kwh"]) > 0 and np.all(a["dead_kwh"][g % 2, i, j] > 0)
        ),
    )


PROBLEM = "P0148"
EXTENSION = False
SCOPE = "Conditional energy activation of the archived multi-depot electric bus model with partial charging and piecewise SOC degradation."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--template": "10", "--wave-departures": "503"}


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
