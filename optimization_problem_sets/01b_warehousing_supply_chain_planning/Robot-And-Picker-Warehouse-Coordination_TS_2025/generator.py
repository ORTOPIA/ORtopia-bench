#!/usr/bin/env python3
"""P0174 · 机器人与拣货员协同完成仓库订单

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    S, R, P, U, I = (4, 2, 2, 5, 4) if smoke else (21, 5, 3, 48, 70) if medium else (305, 9, 4, 270, 400)
    demand = np.zeros((I, U), dtype=np.int16)
    for i in range(I):
        ids = rng.choice(U, size=2 if smoke else int(rng.integers(3, 7)), replace=False)
        demand[i, ids] = rng.integers(1, 4, len(ids))
    for u in np.flatnonzero(~demand.any(axis=0)):
        demand[rng.integers(I), u] = 1
    stock = np.zeros((S, U), dtype=np.int16)
    for u, total in enumerate(demand.sum(axis=0)):
        n = 2 if smoke else int(rng.integers(6, 12))
        ids = rng.choice(S, n, replace=False)
        budget = max(n, int(np.ceil(total * rng.uniform(1.15, 1.55))))
        stock[ids, u] = 1 + rng.multinomial(budget - n, rng.dirichlet(np.full(n, 3.0)))
    for s in np.flatnonzero(~stock.any(axis=1)):
        stock[s, rng.choice(U, 3, replace=False)] = rng.integers(1, 4, 3)
    metric = rng.permutation(72 * 55)[: S + R + P + 1]
    xy = np.column_stack([metric // 55, metric % 55]).astype(float)
    start = xy[S:-1]
    stop = xy[-1]
    speed = rng.uniform(0.8, 1.25, 2)
    travel = np.ceil(
        np.stack([cdist(xy[:S], np.vstack([xy[:S], stop]), metric="cityblock") / v for v in speed])
    ).astype(np.int16)
    first = np.ceil(
        cdist(start, np.vstack([xy[:S], stop]), metric="cityblock")
        / np.r_[np.full(R, speed[0]), np.full(P, speed[1])][:, None]
    ).astype(np.int16)
    weight = rng.integers(1, 11, U)
    volume = rng.integers(1, 8, U)

    def limit(k):
        loads = demand @ k
        if smoke:
            return int(max(loads[::2].sum(), loads[1::2].sum()))
        return int(np.ceil(max(loads.max(), loads.sum() / R) * 1.22))

    return dict(
        racks=S,
        robots=R,
        pickers=P,
        orders=I,
        skus=U,
        weight_capacity=limit(weight),
        volume_capacity=limit(volume),
        order_capacity=int(np.ceil(I / R * 1.18)),
        handling=2,
        formulation="Integrated robot and picker M0. Orders contain multiple SKUs, SKU stock is shared across several racks; robot/picker departure positions and aisle walking distances are heterogeneous.",
    ), dict(demand=demand, stock=stock, weight=weight, volume=volume, travel=travel, first=first)


def structure(d, a):
    return dict(
        multi_sku_orders=bool(np.all((a["demand"] > 0).sum(axis=1) >= 2)),
        alternative_racks=bool(np.all((a["stock"] > 0).sum(axis=0) >= 2)),
        all_skus_requested=bool(np.all(a["demand"].sum(axis=0) > 0)),
        enough_stock=bool(np.all(a["stock"].sum(axis=0) >= a["demand"].sum(axis=0))),
        competing_order_capacity=bool(d["orders"] > d["order_capacity"]),
        production_weight_volume_competition=bool(
            d["pickers"] > 1 and d["orders"] <= 4 and all(np.sort(a["demand"] @ a[k])[-2:].sum() > d[k+"_capacity"] for k in ("weight","volume"))
            or (
                d["orders"] > 4 and a["demand"].sum(axis=0) @ a["weight"] > d["weight_capacity"]
                and a["demand"].sum(axis=0) @ a["volume"] > d["volume_capacity"]
            )
        ),
        nonexchangeable_starts=bool(len(np.unique(a["first"][: d["robots"]], axis=0)) == d["robots"]),
    )


PROBLEM = "P0174"
EXTENSION = False
SCOPE = "机器人与人工拣货同步调度 M0"
DIFFERENCE = "订单含多种 SKU，同一 SKU 可分布在多个货架；机器人与拣货员起点及巷道步行距离不同。"
RETIRED_OPTIONS = {"--size": "581"}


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
