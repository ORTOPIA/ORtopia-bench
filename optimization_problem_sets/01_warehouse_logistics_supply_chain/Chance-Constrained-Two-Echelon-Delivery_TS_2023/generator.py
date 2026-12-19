#!/usr/bin/env python3
"""P0463 · 配送中心、卫星转运点与客户配送路线选择问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import combinations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    n, ns = (6, 2) if smoke else (96, 3) if medium else (860, 3)
    xy = rng.uniform(0, 100, (n + ns + 1, 2))
    dist = np.ceil(100 * cdist(xy, xy)).astype(np.int32)
    offsets = rng.integers(1, 6, (n, 3))
    # Each customer has its own spatial response and residual scenario ordering.
    # All means are integer and equal, resolving the printed unbound customer index.
    regional = rng.normal(size=(9, 6))
    region = np.minimum(2, (xy[:n, 0] / 34).astype(int)) * 3 + np.minimum(
        2, (xy[:n, 1] / 34).astype(int)
    )
    order = np.argsort(regional[region] + rng.normal(0, 1, (n, 6)), axis=1)
    demand = 8 + np.take_along_axis(np.sort(np.c_[offsets, -offsets], axis=1), order, axis=1)
    return dict(
        customers=n,
        satellites=ns,
        atoms=6,
        success_atoms=5,
        second_capacity=41,
        first_capacity=125,
        operating_scope="Paper elementary FE/SE tours with full-load direct transfers. Undirected edge-set cost follows the printed convention, including once for a one-customer tour or one-satellite trunk. The joint distribution is exact and discrete.",
        chance_probability="5/6",
    ), dict(distance=dist, demand=demand.astype(np.int16))


def largest_route(d, a):
    n = d["customers"]
    w = d["atoms"]
    required = d["success_atoms"]
    cap = d["second_capacity"]
    D = a["demand"]
    mean = int(D[0].sum() // w)
    assert np.all(D.sum(axis=1) == w * mean)
    # Among w equiprobable atoms, each good load is <= capacity and every bad
    # load is <= k*max_demand. Summing all atom loads gives a rigorous k bound.
    top = min(n, required * cap // (w * mean - (w - required) * int(D.max())))
    for k in range(top, 0, -1):
        for group in combinations(range(n), k):
            if np.count_nonzero(D[list(group)].sum(axis=0) <= cap) >= required:
                return k
    raise ValueError("No serviceable customer")


def structure(d, a):
    n, ns = d["customers"], d["satellites"]
    D = a["demand"]
    return dict(
        multiple_satellites=bool(ns >= 2),
        multiple_se_routes_per_trunk=bool(d["first_capacity"] // d["second_capacity"] >= 2),
        at_least_three_customer_routes=bool(largest_route(d, a) >= 3),
        nonidentical_joint_profiles=bool(len(np.unique(D, axis=0)) > 1),
        heterogeneous_road_distances=bool(np.ptp(a["distance"][:n, :n]) > 0),
    )


PROBLEM = "P0463"
EXTENSION = False
SCOPE = "两级基本巡回与满载直送"
DIFFERENCE = "保留完整离散联合需求，按原印式的无向边集合计算线路费用。"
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
