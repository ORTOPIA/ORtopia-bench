#!/usr/bin/env python3
"""P0193 · 共享私家车行程与专用车辆联合配送包裹

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


LARGE_ORDERS = 1062


def _draw(rng, smoke, medium=False):
    n, s, k = (6, 3, 2) if smoke else (118, 22, 13) if medium else (LARGE_ORDERS, 132, 72)
    depot = np.array([2.45, 2.55])
    home = rng.uniform(0, 5, (n, 2))
    personal = rng.uniform(-0.25, 5.25, (s, 2))
    terminal = np.vstack((rng.uniform(0, 5, (s, 2)), np.tile(depot, (k, 1))))
    ready = rng.uniform(0, 7, n)
    due = rng.uniform(14.5, 35.5, n)
    early = np.r_[rng.uniform(0, 8, s), np.zeros(k)]
    end = np.r_[rng.uniform(15, 33, s), np.full(k, 38.0)]
    capacity = np.r_[rng.integers(2, 7, s), rng.integers(10, 18, k)]
    if smoke:
        capacity = np.array([2, 3, 2, 4, 5])
    return dict(
        orders=n,
        shared=s,
        dedicated=k,
        detour_rate=1.25,
        per_order=0.58,
        handling=0.43,
        scope="Equivalent full route family under paper Formulation 2 (20)-(26). Each vehicle first waits at the common warehouse until every order on its route is ready, then visits a nonrepeating sequence and reaches its own endpoint.",
    ), dict(
        depot=depot,
        home=home,
        terminal=terminal,
        personal=personal,
        ready=ready,
        due=due,
        early=early,
        end=end,
        capacity=capacity,
        van_fixed=rng.uniform(3.8, 6.8, k),
        van_factor=np.array([0.89]),
    )


def geometry(d, a):
    home = a["home"]
    n = d["orders"]
    cross = np.linalg.norm(home[:, None] - home[None, :], axis=2)
    first = np.linalg.norm(home - a["depot"], axis=1)
    last = np.linalg.norm(a["terminal"][:, None, :] - home[None, :, :], axis=2)
    start = np.maximum.outer(a["early"], a["ready"]) + first[None, :] + d["handling"]
    eligible = (start <= a["due"][None, :]) & (start + last <= a["end"][:, None])
    # Metric travel and positive customer service make all routes through
    # consecutive i,j impossible if the direct two-stop subroute misses a due time.
    ti = np.maximum.outer(a["ready"], a["ready"]) + first[:, None] + d["handling"]
    ok = (ti <= a["due"][:, None]) & (ti + cross + d["handling"] <= a["due"][None, :])
    np.fill_diagonal(ok, False)
    i, j = (q.astype(np.int32) for q in np.nonzero(ok))
    v, p = (q.astype(np.int32) for q in np.nonzero(eligible))
    return i, j, cross[i, j], v, p, first, last


def structure(d, a):
    i, j, dist, v, p, first, last = geometry(d, a)
    n = d["orders"]
    s = d["shared"]
    # Each two-customer arc and vehicle/order assignment has more rows
    # than variables. Count the smaller side of the complete formulation.
    columns = 2 * len(i) + 3 * len(v) + 2 * n + s + d["dedicated"]
    return dict(
        large_model_size=bool(n < LARGE_ORDERS or columns > 1_000_000),
        two_dimensional_distinct_destinations=bool(
            np.linalg.matrix_rank(a["home"] - a["home"].mean(axis=0)) == 2
        ),
        shared_and_dedicated_compete=bool(
            np.all(np.bincount(p[v < s], minlength=n) > 0)
            and np.all(np.bincount(p[v >= s], minlength=n) > 0)
        ),
        shared_multistop_and_larger_vans=bool(
            max(a["capacity"][:s]) >= 3 and max(a["capacity"][s:]) > max(a["capacity"][:s])
        ),
        noninterchangeable_commuters=bool(
            np.unique(a["terminal"][:s], axis=0).shape[0] == s and np.ptp(a["end"][:s]) > 1
        ),
        detour_and_fixed_charges=bool(
            np.min(a["van_fixed"]) > 0 and np.ptp(a["van_fixed"]) > 0.02 and d["per_order"] > 0
        ),
        mutually_competing_sequences=bool(np.any(i < j) and np.any(i > j) and np.ptp(a["ready"]) > 1),
        slack_fleet_but_tight_participation=bool(
            sum(a["capacity"]) > n and np.ptp(a["due"]) > 5 and np.max(last) > 1
        ),
    )


PROBLEM = "P0193"
EXTENSION = False
SCOPE = "Equivalent full route family under paper Formulation 2 (20)-(26). Each vehicle first waits at the common warehouse until every order on its route is ready, then visits a nonrepeating sequence and reaches its own endpoint."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "500002", "--customer-cycle": None}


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
