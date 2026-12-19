#!/usr/bin/env python3
"""P0204 · 泊位岸桥与船舶航速岸电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


LARGE_SHIPS = 400


def _draw(rng, smoke, medium=False):
    n, H, B, Q = (3, 6, 2, 3) if smoke else (46, 138, 6, 14) if medium else (LARGE_SHIPS, 455, 12, 32)
    length = rng.integers(130, 370, n)
    length[0] = 200
    lengths = np.array([250, 400]) if smoke else np.linspace(225, 402, B).astype(int)
    lo = np.ones(n, dtype=int) if smoke else rng.integers(1, 4, n)
    hi = (
        rng.integers(2, 4, n) if smoke else rng.integers(6, 12, n) if medium else rng.integers(12, 20, n)
    )
    cargo = rng.integers(3, 5, n) if smoke else rng.integers(16, 31, n)
    release = (
        rng.uniform(0, 0.8, n) if smoke else rng.uniform(4, 22, n) if medium else rng.uniform(12, 68, n)
    )
    # Sailing uses two positive-distance fuel zones, each with distinct price,
    # auxiliary consumption, cruising bounds and reference speed.
    w = rng.uniform(13, 39, (n, 2))
    design = rng.uniform(13, 19, (n, 2))
    vm = rng.uniform(8, 12, (n, 2))
    vp = rng.uniform(19, 24, (n, 2))
    vref = rng.uniform(13, 18, (n, 2))
    origin = release - (w / vp).sum(axis=1)
    start = origin + (w / vref).sum(axis=1)
    tariff = np.array([0.21, 0.48, 0.88])[((np.arange(H) + 4) % 24) // 8]
    if smoke:
        tariff = np.array([0.31, 0.72, 0.72, 0.21, 0.21, 0.72])
    scrub = rng.integers(0, 2, n)
    shore = rng.integers(0, 2, n)
    shore[0] = 1
    bs = (np.arange(B) % 3 != 1).astype(int)
    power = rng.uniform(1.7, 3.7, n)
    return (
        dict(
            ships=n,
            hours=H,
            berths=B,
            cranes=Q,
            rebate=0.66,
            threshold=2,
            eta=25,
            fuel_names=["LSMGO", "HFO"],
            scope="Archived integer-hour quay crane model with positive scalarization 2U1+U2+U3, corrected berth-length index, nonduplicated fuel intervals and full-hour shore-power fees. Exact projection removes berth marker-slot labels, retaining each physical ship-pair/berth conflict. Fuel and shore-power goals are the carrier's conditional lower-level response.",
        ),
        dict(
            length=length,
            berth_length=lengths,
            qmin=lo,
            qmax=hi,
            work=cargo,
            ETA=start,
            due=(
                rng.integers(2, 4, n)
                if smoke
                else rng.integers(22, 60, n) if medium else rng.integers(68, 173, n)
            ),
            weight=rng.integers(2, 11, n),
            scrubber=scrub,
            shore=shore,
            shore_berth=bs,
            tariff=tariff,
            power=power,
            port=rng.uniform(0.7, 2.5, n),
            fee=rng.uniform(2, 9, n),
            distance=w,
            design=design,
            vmin=vm,
            vmax=vp,
            v0=vref,
            fuel_price=rng.uniform(0.8, 1.9, (n, 2)),
            main=rng.uniform(1.4, 4.1, (n, 2)),
            aux=rng.uniform(0.3, 1.35, (n, 2)),
            fuel_id=np.column_stack((scrub, np.zeros(n, dtype=int))),
            carrier=rng.permutation(n) % min(n, 13),
        ),
    )


def voyage(a):
    w = a["distance"]
    lo = w / a["vmax"]
    hi = w / a["vmin"]
    origin = a["ETA"] - (w / a["v0"]).sum(axis=1)
    K = a["fuel_price"] * a["main"] * (w / a["design"]) ** 3
    D = a["fuel_price"] * a["aux"] - a["port"][:, None]
    return lo, hi, origin, K, D


def structure(d, a):
    lo, hi, origin, K, D = voyage(a)
    early = origin + lo.sum(axis=1)
    compatible = a["length"][:, None] <= a["berth_length"]
    powered = a["shore_berth"].astype(bool)
    # Ensure length restrictions matter, and compatible berths offer different
    # power options to some ships. Neither test depends on a target schedule.
    power_choice = (
        (a["shore"] > 0) & compatible[:, powered].any(axis=1) & compatible[:, ~powered].any(axis=1)
    )
    # Lower bounds from time/crane assignments, time links and berth
    # non-overlap. Count only ship-hours with an actual crane choice.
    hours = np.maximum(0, d["hours"] - np.ceil(np.maximum(0, early) - 1e-10).astype(int))
    choices = np.maximum(0, np.minimum(a["qmax"], a["work"]) - a["qmin"] + 1)
    columns = int(hours @ choices)
    eligible = compatible.sum(axis=0, dtype=np.int64)
    rows = int(2 * hours[choices > 0].sum() + eligible @ (eligible - 1))
    return dict(
        large_model_size=bool(d["ships"] < LARGE_SHIPS or min(rows, columns) > 1_000_000),
        shore_and_fuel_options=bool(power_choice.any() and np.ptp(a["scrubber"]) > 0),
        nontrivial_cranes=bool(np.all(a["qmin"] < a["qmax"])),
        mixed_berth_eligibility=bool(compatible.any(axis=1).all() and not compatible.all()),
        heterogeneous_sailing=bool(np.all(lo < hi) and np.all(K > 0)),
        shore_tariff_choice=bool(np.ptp(a["tariff"]) > 0),
        overlapping_arrivals=bool(np.ptp(early) < d["hours"] / 3),
        necessary_tardiness=bool(
            a["work"].sum() > d["cranes"] * (a["due"].max() - np.floor(early.min()))
        ),
    )


PROBLEM = "P0204"
EXTENSION = False
SCOPE = "Archived integer-hour quay crane model with positive scalarization 2U1+U2+U3, corrected berth-length index, nonduplicated fuel intervals and full-hour shore-power fees. Exact projection removes berth marker-slot labels, retaining each physical ship-pair/berth conflict. Fuel and shore-power goals are the carrier's conditional lower-level response."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "358"}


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
