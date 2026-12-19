#!/usr/bin/env python3
"""P0048 · 按客户簇连续服务的车辆配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n = 8 if small else 107 if medium else 1003
    count = rng.integers(2, 6 if small else 7 if medium else 8, n)
    group = np.repeat(np.arange(n), count)
    centers = rng.uniform(0, 40, (n, 2))
    points = centers[group] + rng.normal(0, 1.0, (len(group), 2))
    demand = rng.integers(1, 5, len(group))
    fleet = 2 if small else 26 if medium else 249
    # Capacity is a fleet parameter. Aggregate utilization leaves some room for uneven clusters.
    Q = int(np.ceil(demand.sum() / fleet * 1.21))
    return dict(
        model_scope="原模型内变参",
        vehicles=fleet,
        capacity=Q,
        paper_difference="完整欧氏路网，客户按二到七人簇分组。预计算所有不同端点的簇内遍历成本。采用等价有向路线和累计载重约束，所有车辆都从同一仓库出发并返回。",
    ), dict(group=group.astype("i4"), xy=points, depot=rng.uniform(10, 30, 2), demand=demand)


def structure(d, a):
    g = a["group"]
    dem = np.bincount(g, weights=a["demand"]).astype(int)
    m = d["vehicles"]
    Q = d["capacity"]
    load = np.zeros(m, int)
    for q in np.sort(dem)[::-1]:
        load[load.argmin()] += q
    return dict(
        pairwise_cluster_matching_impossible=bool(len(dem) > 2 * m),
        checked_feasible_packing=bool(load.max() <= Q),
        four_clusters_fit=bool(np.sort(dem)[:4].sum() <= Q),
        some_subsets_exceed_capacity=bool(np.sort(dem)[-min(6, len(dem)) :].sum() > Q),
        endpoint_costs_heterogeneous=bool(np.unique(a["xy"], axis=0).shape[0] == len(g)),
        varying_cluster_sizes=bool(np.ptp(np.bincount(g)) > 0 and np.bincount(g).max()>=4),
    )


PROBLEM = "P0048"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "524"}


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
