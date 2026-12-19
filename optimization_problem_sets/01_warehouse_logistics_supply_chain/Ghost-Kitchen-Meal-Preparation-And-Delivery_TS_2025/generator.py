#!/usr/bin/env python3
"""P0461 · 幽灵厨房备餐排程与餐品配送规划问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    depth, base, horizon = (2, 2, 32) if smoke else (5, 5, 57) if medium else (8, 8, 83)
    n = 2 ** (depth + 1) - 1
    epoch = np.r_[1, 3 + np.cumsum(rng.integers(1, 4, depth))]
    release = np.r_[
        np.sort(rng.choice(np.arange(1, 23), base, replace=False)),
        8 * epoch[np.floor(np.log2(np.arange(2, n + 1))).astype(int)] - rng.integers(1, 7, n - 1),
    ]
    total = len(release)
    # Directed integer eighth-minute journeys keep the service windows exact.
    x, y = rng.integers(-19, 20, (2, total))
    outbound = 10 + np.abs(x) + np.abs(y) + rng.integers(0, 7, total)
    inbound = 8 + np.abs(x) + np.abs(y) + rng.integers(0, 8, total)
    food = rng.integers(0, 3, total)
    food[1] = food[0]  # concurrent same-skill orders in every history
    data = dict(
        epoch=epoch,
        release=release,
        food=food,
        prep=rng.integers(1, 6, total),
        xy=np.c_[x, y],
        outward=outbound,
        inward=inbound,
        street=rng.integers(1, 8, total),
        freshness=np.array([58, 67, 79]),
        cooks=rng.integers(2, 4, 3),
        leaf_mass=rng.integers(1, 26, 2**depth),
    )
    d = dict(
        base_orders=base,
        depth=depth,
        horizon=horizon,
        vehicles=3 if smoke else 4,
        capacity=2,
        promise_ticks=38,
        model_scope="多阶段随机厨房备餐和共享车辆送餐；有限情景树上的原论文式(5)非预知政策",
        paper_difference="采用主文的同车有序双订单配送，按实际路线修订 A9–A10 漏掉车辆索引、式(4)漏去程及到单时刻边界。采用 A5 非严格新鲜度、A4 括号内完整备餐工时和 A14 严格放单后起工。式(2)成本保留原印式不含第一段出库行驶；实际到客和回库含第一段。整数分钟起工/出库配合八分之一分钟路程与下单。情景概率由输入给出，没有未来订单的先验承诺。",
    )
    return d, data


def histories(d):
    n = 2 ** (d["depth"] + 1) - 1
    base = d["base_orders"]
    paths = []
    orders = []
    for node in range(n):
        par = (node - 1) // 2
        paths.append((paths[par] if node else []) + [node])
        orders.append((orders[par] + [base + node - 1]) if node else list(range(base)))
    return paths, orders


def _dispatch_size(d, a, paths, orders):
    """Count dispatch columns and nonempty freshness rows before model assembly.

    Shared histories are counted once. A dispatch is indexed by departure
    time and ordered trip. The freshness row groups all trips for the same
    order, time and allowable holding period. Cook, fleet and terminal rows,
    and all preparation columns, are intentionally omitted from these bounds.
    """
    horizon = d["horizon"]
    ready = a["release"] // 8 + 1 + a["prep"]
    fresh = a["freshness"][a["food"]]
    age_count = 1 + int(fresh.max()) // 8
    dispatches = rows = 0
    for node, path in enumerate(paths):
        level = len(path) - 1
        start = int(a["epoch"][level])
        end = int(a["epoch"][level + 1]) if level < d["depth"] else horizon + 1
        o = np.asarray(orders[node])
        first, second = np.indices((len(o), len(o))).reshape(2, -1)
        i, j = o[first], o[second]
        # A diagonal entry represents a single delivery.
        road = np.abs(a["xy"][i] - a["xy"][j]).sum(axis=1) + a["street"][i] + 2
        arrival = a["outward"][i] + np.where(i == j, 0, road)
        trip = arrival + a["inward"][j]
        age_i = (fresh[i] - a["outward"][i]) // 8
        age_j = (fresh[j] - arrival) // 8
        lo = np.maximum(start, np.maximum(ready[i], ready[j]))
        hi = np.minimum(end, horizon + 1 - (trip + 7) // 8)
        feasible = (age_i >= 0) & (age_j >= 0) & (lo < hi)
        dispatches += int((hi - lo)[feasible].sum())
        # Union the departure intervals, so alternatives sharing one row
        # cannot inflate the size test.
        diff = np.zeros((len(o), age_count, end - start + 1), dtype=np.int32)
        for ix, age, take in ((first, age_i, feasible), (second, age_j, feasible & (i != j))):
            np.add.at(diff, (ix[take], age[take], lo[take] - start), 1)
            np.add.at(diff, (ix[take], age[take], hi[take] - start), -1)
        rows += int(np.count_nonzero(diff.cumsum(axis=2)))
    return dispatches, rows


def structure(d, a):
    paths, orders = histories(d)
    first = len(paths) // 2
    r = a["release"]
    sig = [
        tuple(
            (
                int(r[i]),
                int(a["prep"][i]),
                int(a["food"][i]),
                int(a["outward"][i]),
                int(a["inward"][i]),
                *map(int, a["xy"][i]),
            )
            for i in o
        )
        for o in orders[first:]
    ]
    food = a["food"][:d["base_orders"]]
    ready = a["release"] // 8 + 1 + a["prep"]
    travel = (a["outward"][0] + np.abs(a["xy"][0] - a["xy"][1]).sum()
              + a["street"][0] + 2)
    checks = dict(
        same_skill_parallel=any(a["cooks"][k] >= 2 and np.sum(food == k) >= 2 for k in set(food)),
        viable_bundle=bool(
            d["capacity"] >= 2 and travel <= a["freshness"][food[1]]
            and 8 * max(ready[:2]) + travel + a["inward"][1] <= 8 * d["horizon"]
        ),
        distinct_recourse_histories=len(set(sig)) == len(sig),
        distinct_observation_epochs=len(a["epoch"]) == d["depth"] + 1
        and bool(np.all(np.diff(a["epoch"]) > 0)),
        heterogeneous_meals=bool(np.ptp(a["prep"]) and np.ptp(a["outward"]) and np.ptp(a["inward"])),
        positive_nondegenerate_law=bool(np.all(a["leaf_mass"] > 0) and len(a["leaf_mass"]) > 1),
        multiple_couriers_and_bundling=d["capacity"] == 2 and d["vehicles"] > 1,
    )
    if d["depth"] >= 8:
        dispatches, rows = _dispatch_size(d, a, paths, orders)
        checks.update(
            million_dispatch_options=dispatches > 1_000_000,
            million_nonempty_freshness_rows=rows > 1_000_000,
        )
    return checks


PROBLEM = "P0461"
EXTENSION = False
SCOPE = "多阶段随机厨房备餐和共享车辆送餐；有限情景树上的原论文式(5)非预知政策"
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
