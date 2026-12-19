#!/usr/bin/env python3
"""P0183 · 汽车入厂配送与循环载具安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, T, Z, A = (3, 4, 2, 2) if smoke else (127, 12, 15, 6) if medium else (5123, 24, 42, 12)
    volume = rng.uniform(25, 45, n) if smoke else rng.uniform(68, 145, n)
    density = rng.uniform(0.60, 1.6, n)
    packing = rng.uniform(0.18, 0.53, n)
    empty_density = rng.uniform(0.52, 2.0, n)
    zones = rng.integers(0, Z, n)
    space = rng.uniform(0.15, 1.5, (A, n))
    space *= rng.random((A, n)) < (0.62 if smoke else 0.27)
    space[np.arange(n) % A, np.arange(n)] += 1
    safety = rng.uniform(0.01, 0.04, n)
    storage = (space @ (volume * safety)) + (space @ volume) * rng.uniform(0.16, 0.25, A)
    freq = np.array([1, 2, 4] if smoke else [1, 2, 4, 6, 8, 12])
    burden = rng.uniform(0.1, 0.6, (n, 1)) / freq + rng.uniform(0.002, 0.022, (n, 1)) * freq
    cut = rng.uniform(4.5, 7.0, n)
    Llo = np.column_stack((np.zeros(n), cut, cut * 2.25))
    Lhi = np.column_stack((cut, cut * 2.25, 2.5 * volume))
    weight_cost = rng.uniform(0.43, 1.35, (n, 1)) * np.array([1.22, 1.0, 0.8])
    capvol, capmass = 13.0, 15.0
    daily_volume = np.bincount(zones, weights=volume / T, minlength=Z)
    daily_weight = np.bincount(zones, weights=volume * density / T, minlength=Z)
    docks = int(np.ceil(1.22 * np.ceil(np.maximum(daily_volume / capvol, daily_weight / capmass)).sum()))
    return dict(
        suppliers=n,
        days=T,
        zones=Z,
        storage_resources=A,
        truck_volume=capvol,
        truck_weight=capmass,
        ces_max_weight=29.0,
        ltl_min_weight=0.75,
        min_load=2.0,
        entrance=docks,
        ces_count=max(1, int(0.23 * n)),
        admin=1.14,
        scope="Frozen corrected three-mode inbound model: supplier stock fractions, twice-repeated shipping patterns or single dispatch, frequency constraints, shared dock/zone/storage resources and physical loaded/empty freight classes.",
    ), dict(
        volume=volume,
        density=density,
        packing=packing,
        empty_density=empty_density,
        zone=zones,
        space=space,
        safety=safety,
        warehouse=storage,
        frequency=freq,
        holding=burden,
        truck_cost=rng.uniform(3.1, 14.2, n),
        ltl_lo=Llo,
        ltl_hi=Lhi,
        ltl_cost=weight_cost,
        ces_lo=np.array([0.0, 0.0, 7.1, 16.4]),
        ces_hi=np.array([0.0, 7.1, 16.4, 29.0]),
        ces_cost=np.array([0.0, 4.17, 8.25, 14.65]),
    )


def structure(d, a):
    n, T = d["suppliers"], d["days"]
    weights = a["volume"] * a["density"] / T
    return dict(
        flexible_nonzero_inventory=bool(
            np.all(a["warehouse"] > a["space"] @ (a["volume"] * (a["safety"] + 0.08)))
        ),
        finite_competing_storage=bool(np.all(a["warehouse"] < a["space"] @ (a["volume"] * 0.6))),
        overlapping_shared_resources=bool(np.max((a["space"] > 0).sum(axis=0)) >= 2),
        three_admissible_modes=bool(
            min(a["volume"]) > d["min_load"]
            and min(weights) > d["ltl_min_weight"]
            and max(weights) < d["ces_max_weight"]
        ),
        cyclic_frequency_choice=bool(T % 2 == 0 and len(a["frequency"]) >= 3),
        loaded_and_empty_differ=bool(
            np.all(a["density"] > 0) and np.ptp(a["packing"] * a["empty_density"]) > 0.01
        ),
        tiered_prices=bool(
            np.all(np.diff(a["ltl_cost"], axis=1) < 0) and np.all(np.diff(a["ces_cost"]) > 0)
        ),
        shared_mode_capacity=bool(d["ces_count"] < n and d["entrance"] >= 1),
    )


PROBLEM = "P0183"
EXTENSION = False
SCOPE = "Frozen corrected three-mode inbound model: supplier stock fractions, twice-repeated shipping patterns or single dispatch, frequency constraints, shared dock/zone/storage resources and physical loaded/empty freight classes."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "333336", "--mode-contracts": None}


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
