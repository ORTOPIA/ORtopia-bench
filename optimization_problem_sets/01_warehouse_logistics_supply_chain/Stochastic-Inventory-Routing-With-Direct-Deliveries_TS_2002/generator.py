#!/usr/bin/env python3
"""P0492 · 客户库存补货与直接配送行程规划问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    import random

    n = 4 if smoke else 8 if medium else 13
    T = 10
    seed = int(rng.integers(0, 1 << 62))
    rng = random.Random(seed)
    trips = [4, 5, 6, 7] + [rng.randrange(4, 8) for _ in range(n - 4)]
    windows = []
    for i, t in enumerate(trips):
        earliest = rng.choice([0, 0, 0, 1, 2])
        latest = rng.randint(max(earliest + t, 8), T)
        windows.append([earliest, latest])
    windows[0] = [0, T]
    windows[1] = [0, T]
    laws = [dict(units=[0] * n, weight=16), dict(units=[2] * n, weight=2)]
    for i in range(n):
        v = [0] * n
        v[i] = 1
        laws.append(dict(units=v, weight=rng.randrange(1, 6)))
    for i in range(4):
        v = [rng.choices([0, 1, 2], weights=[5, 3, 1])[0] for _ in range(n)]
        if v not in [s["units"] for s in laws]:
            laws.append(dict(units=v, weight=rng.randrange(2, 7)))
    d = dict(
        capacity_per_customer=2,
        vehicle_capacity=1,
        vehicles=2,
        work_time=T,
        trip=trips,
        window=windows,
        initial=[rng.randrange(3) for _ in range(n)],
        joint_demand=laws,
        sale=[rng.randrange(40, 110) for _ in range(n)],
        trip_cost=[rng.randrange(15, 32) for _ in range(n)],
        holding=[rng.randrange(2, 13) for _ in range(n)],
        penalty=[rng.randrange(18, 50) for _ in range(n)],
        discount="13/16",
        simulation_days=80 if smoke else 512 if medium else 4096,
        simulation_seed=int(seed),
        iterations=2,
        prior="One pseudocount per local inventory and each visit count 0,1,2. Delivery beyond two pallets cannot improve the customer value.",
        scope="Original full infinite-horizon discounted stochastic inventory routing from the supplied initial joint stock. In addition, the benchmark-selected nonparametric finite-state approximation (5) and (6) is run for two complete policy updates over every current state. The look-ahead and the original infinite-horizon value are recorded separately.",
        paper_difference="Indivisible standard pallets give each customer three reachable stock levels. Two vehicles can perform multiple direct routes under heterogeneous trip times and shift windows. Daily demands are independent over days with correlated customers. Both printed holding-cost conventions are retained separately.",
    )
    data = dict(
        customers=np.asarray(
            [trips, d["sale"], d["trip_cost"], d["holding"], d["penalty"], d["initial"]], "i4"
        ).ravel(),
        windows=np.asarray(windows, "i4").ravel(),
        demand=np.asarray([[s["weight"], *s["units"]] for s in laws], "i4").ravel(),
    )
    return d, data


def structure(d, a):
    t = np.array(d["trip"])
    windows = np.array(d["window"])
    weight = np.asarray([law["weight"] for law in d["joint_demand"]])
    units = np.asarray([law["units"] for law in d["joint_demand"]])
    return dict(
        positive_stock_can_persist=bool(np.all(weight > 0) and np.any(np.all(units == 0, axis=1))),
        stockouts=bool(np.any(np.all(units == d["capacity_per_customer"], axis=1))),
        customer_specific_shocks=bool(np.all(np.any(units == 1, axis=0))),
        vehicle_contention=bool(t.sum() > d["work_time"] * d["vehicles"]),
        trip_windows=bool(
            np.all(windows[:, 1] - windows[:, 0] >= t)
            and t[0] + t[1] <= d["work_time"]
            and np.ptp(t) > 0
        ),
    )


PROBLEM = "P0492"
EXTENSION = False
SCOPE = "Original full infinite-horizon discounted stochastic inventory routing from the supplied initial joint stock. In addition, the benchmark-selected nonparametric finite-state approximation (5) and (6) is run for two complete policy updates over every current state. The look-ahead and the original infinite-horizon value are recorded separately."
DIFFERENCE = ""
RETIRED_OPTIONS = {}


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
