#!/usr/bin/env python3
"""P0433 · 为每位客户恰好服务一次的配送路径选择

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 11 if smoke else 10007 if medium else 1_000_003
    # Locations lie in adjacent street cells, so nonlocal overlaps link neighborhoods.
    xy = rng.random((n, 2)).astype("f4")
    cell = (xy * (26 if medium else 256)).astype("i4")
    rank = np.lexsort((xy[:, 1], xy[:, 0], cell[:, 0], cell[:, 1]))
    sizes = [1, 2, 3, 4, 5, 7]
    # Reserve a randomly paired exact cover for customers with no
    # singleton quotes. No prices or preferred columns are fixed.
    order=rng.permutation(n).astype("i4")
    drop=2*max(1,n//7)
    routes=[order[drop:,None],order[:drop].reshape(-1,2)]
    for k in sizes[1:]:
        ids = rng.integers(n, size=n if not smoke else 16)
        shifts = rng.integers(1, min(64, n), size=(len(ids), k - 1))
        distant = rng.random(shifts.shape) < 0.19
        shifts[distant] = rng.integers(1, n, size=int(distant.sum()))
        offsets = np.sort(np.column_stack([np.zeros(len(ids), dtype="i4"), shifts]), axis=1)
        keep = np.all(np.diff(offsets, axis=1) > 0, axis=1)
        block=rank[(ids[keep, None] + offsets[keep]) % n].astype("i4")
        if k==2:
            routes[1]=np.vstack((routes[1],block))
        else:
            routes.append(np.vstack((block,rng.permutation(n)[:k])))
    # Sample separate route traversals per size, then remove any exact duplicate customer sets.
    cost = []
    indices = []
    offset = [0]
    depot = np.array([0.48, 0.53])
    for a in routes:
        _, ix = np.unique(np.sort(a, axis=1), axis=0, return_index=True)
        a = a[np.sort(ix)]
        points = xy[a]
        dist = np.linalg.norm(points[:, 0] - depot, axis=1) + np.linalg.norm(
            points[:, -1] - depot, axis=1
        )
        if a.shape[1] > 1:
            dist += np.linalg.norm(np.diff(points, axis=1), axis=2).sum(axis=1)
        # Fixed and travel/service costs from the route itself, no dual or chosen solution.
        cost.append(
            np.rint(100 * (3 + 2 * a.shape[1] + dist * 3 + rng.uniform(0.05, 0.8, len(a)))).astype("i4")
        )
        indices.append(a.ravel())
        offset.extend((offset[-1] + a.shape[1] * np.arange(1, len(a) + 1)).tolist())
    return dict(
        model="original route set partition",
        customers=n,
        cost_unit="cents",
        sources="route geography and independent quotes",
    ), dict(
        xy=xy,
        customers=np.concatenate(indices),
        colptr=np.array(offset, dtype="i4"),
        cost=np.concatenate(cost),
    )


def structure(d, a):
    ls = np.diff(a["colptr"])
    degrees = np.bincount(a["customers"][np.repeat(ls > 1, ls)], minlength=d["customers"])
    # A multi-customer offer is useful only when cheaper than serving the
    # same customers independently. Count competing useful offers.
    n = d["customers"]
    singles = np.full(n, -1, dtype="i8")
    singles[a["customers"][a["colptr"][:-1][ls == 1]]] = a["cost"][ls == 1]
    useful = np.zeros(n, dtype="i4")
    for first in range(0, len(ls), 100000):
        stop = min(first + 100000, len(ls))
        ptr = a["colptr"][first : stop + 1]
        ids = a["customers"][ptr[0] : ptr[-1]]
        cheaper = np.add.reduceat(singles[ids], ptr[:-1] - ptr[0]) > a["cost"][first:stop]
        np.add.at(useful, ids[np.repeat(cheaper, ls[first:stop])], 1)
    return dict(
        competing_discounted_routes=bool(np.any(singles < 0) and useful.max() > 0),
        multiple_route_lengths=len(np.unique(ls)) >= 3,
        overlapping_routes=bool((degrees >= 2).mean() > 0.40),
        prices_vary=bool(np.count_nonzero(ls == 2) > 1 and np.ptp(a["cost"][ls == 2]) > 0),
        positive_prices=bool(np.all(a["cost"] > 0)),
    )


PROBLEM = "P0433"
EXTENSION = False
SCOPE = "给定配送路线集合的集合划分模型"
DIFFERENCE = "按地理位置生成候选配送路线及独立报价，每位客户须恰由一条选中路线服务。"
RETIRED_OPTIONS = {"--size": "1000002"}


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
