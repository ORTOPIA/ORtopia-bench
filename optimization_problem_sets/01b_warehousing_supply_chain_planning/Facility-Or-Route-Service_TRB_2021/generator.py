#!/usr/bin/env python3
"""P0414 · 选择设施容量、直接服务与配送路径

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    I, J = (3, 7) if smoke else (4, 78) if medium else (5, 681)
    sites = np.array([[20, 21], [79, 25], [49, 76], [23, 66], [80, 74]], dtype=float)[:I] + rng.uniform(
        -3, 3, (I, 2)
    )
    customers = rng.uniform(2, 98, (J, 2))
    return (
        dict(
            model_scope="原模型内变参",
            payload=14.0,
            length_limit=210.0,
            direct_weight=1.6,
            route_weight=1.0,
            paper_difference="按原文覆盖、模块容量、往返长度与载重限制精确表示所有可行多客户路线。以仓库为索引的有向弧表示消除车辆编号对称性，未预选路线或提供初始解。",
        ),
        dict(
            site=sites,
            customer=customers,
            demand=rng.integers(2, 6, J),
            radius=rng.uniform(26, 32, I),
            capacity=rng.uniform(0.13, 0.21, I) * J * 3.5,
            fixed=rng.uniform(16, 35, I),
        ),
    )


def network(d, a):
    sites = a["site"]
    customers = a["customer"]
    q = a["demand"]
    I = len(sites)
    J = len(q)
    ds = cdist(sites, customers)
    dc = cdist(customers, customers)
    pairs = []
    length = []
    for i in range(I):
        # Triangle inequality gives a necessary bound on every consecutive
        # pair in a complete tour, even with customers before or after it.
        compatible = (ds[i, :, None] + dc + ds[i, None, :] <= d["length_limit"]) & (
            q[:, None] + q[None, :] <= d["payload"]
        )
        np.fill_diagonal(compatible, False)
        j, h = np.nonzero(compatible)
        pairs.append(np.column_stack((J * i + j, J * i + h)))
        length.append(dc[j, h])
    return ds, dc, np.vstack(pairs).astype("i4"), np.concatenate(length)


def structure(d, a):
    ds, dc, pair, cost = network(d, a)
    n = len(a["demand"])
    q = a["demand"]
    eligible = ds <= a["radius"][:, None]
    multistops = False
    for i in range(len(ds)):
        near = np.argsort(ds[i])[:5]
        for j, h, k in zip(near, near[1:], near[2:]):
            if (
                q[j] + q[h] + q[k] <= d["payload"]
                and ds[i, j] + dc[j, h] + dc[h, k] + ds[i, k] <= d["length_limit"]
            ):
                multistops = True
    return dict(
        real_multi_stop_tours=bool(multistops),
        inter_depot_competition=bool(np.any((2 * ds <= d["length_limit"]).sum(axis=0) >= 2)),
        mixed_service_choices=bool(eligible.any() and (~eligible.any(axis=0)).any()),
        heterogeneous_demands_and_facilities=bool(np.ptp(q) > 0 and np.ptp(a["capacity"]) > 0),
        all_customers_reachable=bool(np.all(np.any(eligible | (2 * ds <= d["length_limit"]), axis=0))),
        actual_route_arcs=bool(len(pair) > n and np.all(cost > 0)),
    )


PROBLEM = "P0414"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--service-market": None, "--size": "1002"}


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
