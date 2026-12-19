#!/usr/bin/env python3
"""P0448 · 有限资源的动态估值与客户请求收益分配

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import product
import numpy as np


def catalog(rng, small, medium=False):
    capacity = np.array([2, 2, 3] if small else [2, 3, 3] if medium else [2, 3, 3, 3, 4])
    legs = len(capacity)
    periods = 9 if small else 102
    routes = []
    for i, maximum in enumerate(capacity):
        for party in range(1, maximum + 1):
            route = np.zeros(legs, dtype=int)
            route[i] = party
            routes.append(route)
    for length in range(2, min(legs, 3) + 1):
        for start in range(legs if length < legs else 1):
            route = np.zeros(legs, dtype=int)
            route[(start + np.arange(length)) % legs] = 1
            routes.append(route)
    # Multi-seat and nonlocal resource bundles.
    cvec=capacity
    routes.extend([np.full(len(cvec),2,dtype=int)])
    for _ in range(len(cvec)*2):
        use=rng.integers(0,cvec+1)
        if np.count_nonzero(use)>=2 and not any(np.array_equal(use,x) for x in routes):
            routes.append(use)
    incidence = np.array(routes)
    n = len(routes)
    fare = np.sqrt(incidence.sum(axis=1)) * rng.uniform(68, 181, n)
    time = (np.arange(periods) + 0.5)[:, None] / periods
    phase = rng.uniform(0, 2 * np.pi, n)
    shape = np.exp(1.2 * np.sin(2 * np.pi * time + phase) + rng.uniform(-1, 1, n) * (time - 0.5))
    total = 0.4 + 0.18 * np.sin(2 * np.pi * time - 0.5) + rng.uniform(-0.04, 0.04, (periods, 1))
    arrival = total * shape / shape.sum(axis=1)[:, None]
    return (
        dict(
            periods=periods,
            model_scope="Adelman (2007), normalized P1 (18), (19), (21)",
            paper_difference="Exact marginal formulation of contingent acceptance under exogenous class arrivals. Numerical input is newly sampled; integer party sizes and connecting itineraries use the original integer consumption matrix. This LP optimizes an affine ADP bound, not the exact stochastic control objective.",
        ),
        dict(capacity=capacity, incidence=incidence, fare=fare, arrival=arrival),
    )


def _draw(rng, small, medium=False):
    d, a = catalog(rng, small, medium)
    d["arrival_model"]="exogenous"
    return d, a


def check_catalog(d, a):
    A, c, p = (a["incidence"], a["capacity"], a["arrival"])
    return dict(
        multileg_booking=bool(len(c) >= 2 and np.max((A > 0).sum(axis=1)) >= 2),
        multiple_seats_each_leg=bool(np.min(c) >= 2),
        distinguishable_inventory_levels=all(
            (
                np.any(np.all(A == np.eye(len(c), dtype=int)[i] * k, axis=1))
                for i in range(len(c))
                for k in range(1, c[i] + 1)
            )
        ),
        positive_time_varying_classes=bool(
            np.min(p) > 0 and np.max(p.sum(axis=1)) < 1 and (np.min(np.ptp(p, axis=0)) > 0)
        ),
        heterogeneous_unit_fares=bool(np.ptp(a["fare"] / A.sum(axis=1)) > 1),
    )


def graph(a):
    c = a["capacity"]
    A = a["incidence"]
    states = np.array(list(product(*(range(i + 1) for i in c))), dtype="i4")
    owner, ticket = np.nonzero(np.all(states[:, None, :] >= A[None, :, :], axis=2))
    child = np.ravel_multi_index((states[owner] - A[ticket]).T, c + 1)
    first = np.searchsorted(owner, np.arange(len(states) + 1))
    depth = np.full(len(states), np.iinfo("i4").max, dtype="i4")
    depth[-1] = 0
    # A purchased ticket strictly reduces the mixed-radix inventory index.
    for s in range(len(states) - 1, -1, -1):
        if depth[s] < len(states):
            np.minimum.at(depth, child[first[s] : first[s + 1]], depth[s] + 1)
    return states, owner, ticket, child, depth


def structure(d, a):
    checks = check_catalog(d, a)
    depth = graph(a)[-1]
    checks["multiple_inventory_transitions"] = bool(1 < depth.max() < d["periods"])
    return checks


PROBLEM = "P0448"
EXTENSION = False
SCOPE = "Exact finite-horizon booking control under full physical inventory-state probability flow"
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
