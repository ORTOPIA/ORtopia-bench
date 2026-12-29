#!/usr/bin/env python3
"""P0408 · 安排包裹柜配送与无人机空载调位

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
from scipy.sparse.csgraph import connected_components
import numpy as np


def _draw(rng, smoke, medium=False):
    n, k = (6, 3) if smoke else (100, 16) if medium else (1024, 160)
    groups = np.array_split(rng.permutation(n), k)
    # Geographic service areas overlap in both coordinates; no required component
    # has a privileged entry site. Random extra directed orders create imbalances.
    centers = rng.integers(0, 1000, (k, 2))
    xy = np.empty((n, 2), dtype="i4")
    tasks = []
    area = np.empty(n,dtype='i4')
    for j,(center, group) in enumerate(zip(centers, groups)):
        area[group]=j
        xy[group] = center + rng.integers(-180, 181, (len(group), 2))
        for i in range(1,len(group)):
            u,v = group[i],group[rng.integers(i)]
            tasks.append((u,v) if rng.random()<.5 else (v,u))
        for _ in range(1 if smoke else int(rng.integers(1, 5))):
            source, dest = rng.choice(group, 2, replace=False)
            tasks.append((source, dest))
    # Service areas exchange paid freight through overlapping routes.
    order = rng.permutation(k)
    for i,j in zip(order,order[1:]):
        tasks.append((rng.choice(groups[i]),rng.choice(groups[j])))
    for _ in range(k):
        i,j=rng.choice(k,2,replace=False)
        tasks.append((rng.choice(groups[i]),rng.choice(groups[j])))
    # Unique locker coordinates keep every intersite flight cost positive.
    xy = xy.astype("i8") * n
    xy += np.arange(n)[:, None]
    rng.shuffle(tasks)
    tasks = np.array(tasks, dtype="i4")
    cap = rng.integers(1, 3, size=n, dtype="i4")
    cap[0] = 2
    return dict(
        model="Locker graph and executable two-drone delivery schedule",
        depots=[0],
        initial_drones=2,
        coordinate_divisor=n,
        loading_seconds=24,
        speed_mps=13,
        distance_unit="published route length in whole metres, rounded up from coordinates",
        objective_unit="kilometres of empty flight",
    ), dict(xy=xy, area=area, tasks=tasks, release=rng.integers(0, 3600, size=len(tasks)), capacity=cap)


def components(n, edges):
    m = sparse.coo_matrix(
        (np.ones(len(edges), dtype="i1"), (edges[:, 0], edges[:, 1])), shape=(n, n)
    ).tocsr()
    return connected_components(m, directed=False)


def structure(d, a):
    xy = a["xy"]
    n = len(xy)
    tasks = a["tasks"]
    k, labels = components(n, tasks)
    ranges = [np.ptp(xy[labels == i], axis=0) for i in range(k)]
    degree = np.bincount(tasks[:, 0], minlength=n) - np.bincount(tasks[:, 1], minlength=n)
    return dict(
        noncollinear=bool(np.linalg.matrix_rank(xy - xy[0]) == 2),
        all_components_span_x_and_y=bool(np.all(np.array(ranges) > 0)),
        connected_task_components=k == 1,
        unbalanced_delivery_sites=bool(np.any(degree > 0) and np.any(degree < 0)),
        distinct_sites=len(np.unique(xy, axis=0)) == n,
        labelled_deliveries=bool(np.all(tasks[:, 0] != tasks[:, 1])),
        initially_parked_pair=bool(d["initial_drones"] == 2 and a["capacity"][0] >= 2),
        all_sites_can_park=bool(np.all(a["capacity"] >= 1)),
    )


PROBLEM = "P0408"
EXTENSION = False
SCOPE = "储物柜调位与双无人机配送"
DIFFERENCE = "在有实际方向的订单和柜点图上安排调位及两架无人机的物理交付作业。"
RETIRED_OPTIONS = {"--size": "1003"}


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
