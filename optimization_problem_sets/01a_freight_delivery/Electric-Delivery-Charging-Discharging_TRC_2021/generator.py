#!/usr/bin/env python3
"""P0363 · 分时电价下的电动车配送与充放电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    n, ns, K, T, delta, Q, B = (
        (3, 1, 2, 8, 5, 6, 22)
        if smoke
        else (103, 3, 2, 48, 8, 160, 120) if medium else (1020, 6, 2, 150, 20, 1490, 890)
    )
    coord = rng.uniform(0, 60, (n + ns + 2, 2))
    coord[-2:] = [31, 28]
    dist = cdist(coord, coord)
    travel = np.ceil(dist / (12 if smoke else 9)).astype(np.int16)
    energy = np.ceil(dist / (12 if smoke else 8)).astype(np.int16)
    travel[(dist > 0)] += 1
    energy[(dist > 0)] += 1
    demand = np.r_[rng.integers(1, 4 if smoke else 5, n), np.zeros(ns + 2, dtype=int)]
    service = np.r_[np.ones(n, dtype=int), np.zeros(ns + 2, dtype=int)]
    early = np.r_[rng.integers(0, 3 if smoke else 21 if medium else 71, n), np.zeros(ns + 2, dtype=int)]
    late = np.r_[
        rng.integers(27 if smoke else 315 if medium else 2450, T * delta + 1, n),
        np.full(ns + 2, T * delta),
    ]
    if smoke:
        demand[:n] = rng.permutation([2, 2, 3] if rng.random()<.5 else [2, 3, 3])
    buy = rng.integers(1, 8, T, dtype=int) * delta
    sell = np.maximum(delta, buy - rng.integers(0, 3, T) * delta)
    if np.max(sell) <= 3 * delta:
        sell[np.argmax(buy)] = buy.max()
    return dict(
        customers=n,
        stations=ns,
        fleet=K,
        periods=T,
        period_length=delta,
        capacity=Q,
        battery=B,
        overnight_rate=3,
        scope="Archived physically repaired electric delivery/vehicle-to-grid model. Exact energy and cargo conservation on traveled arcs, original aggregate charge/discharge bounds and station visit limits preserved.",
    ), dict(
        travel=travel,
        energy=energy,
        quantity=demand,
        service=service,
        early=early,
        late=late,
        buy=buy,
        sell=sell,
    )


def structure(d, a):
    n = d["customers"]
    delta = d["period_length"]
    night = d["overnight_rate"]
    # For n >= 3, distances rounded as ceil(distance/unit) + 1 give
    # (t-2, t-1] as their possible interval in travel units. A triangle
    # with two lower bounds summing to at least the third upper bound cannot
    # embed in a one-dimensional corridor.
    sample = np.r_[np.arange(min(n, 40)), n + d["stations"]]
    t = a["travel"][sample[:, None], sample]
    distinct = (t[:, :, None] > 0) & (t[:, None, :] > 0) & (t[None, :, :] > 0)
    perimeter = t[:, :, None] + t[:, None, :] + t[None, :, :]
    longest = np.maximum(np.maximum(t[:, :, None], t[:, None, :]), t[None, :, :])
    return dict(
        noncollinear_travel=bool(np.any(distinct & (perimeter - 2 * longest >= 3))),
        sufficient_capacity=bool(
            np.max(a["quantity"]) <= d["capacity"] < a["quantity"].sum() and a["quantity"].sum() <= d["fleet"] * d["capacity"]
        ),
        daytime_price_tradeoffs=bool(min(a["buy"]) < night * delta < max(a["sell"])),
        competing_customers=bool(n > 1),
        nonuniform_arrival_windows=bool(np.ptp(a["late"][:n]) > 0 or d["customers"] < 5),
        station_choices=bool(d["stations"] >= 1),
        positive_energy_between_customers=bool(np.min(a["energy"][:n, :n][~np.eye(n, dtype=bool)]) > 0),
    )


PROBLEM = "P0363"
EXTENSION = False
SCOPE = "Archived physically repaired electric delivery/vehicle-to-grid model. Exact energy and cargo conservation on traveled arcs, original aggregate charge/discharge bounds and station visit limits preserved."
DIFFERENCE = "在实际行驶的弧上核对电量和载荷守恒，保留充放电总量、充电站访问和分时交易限制。"
RETIRED_OPTIONS = {
    "--size": "8",
    "--periods": "27003",
    "--charging-stations": "32",
    "--post-service-layover": "100",
}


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
