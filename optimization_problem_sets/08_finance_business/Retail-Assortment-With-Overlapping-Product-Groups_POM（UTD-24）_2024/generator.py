#!/usr/bin/env python3
"""P0095 · 按交叉商品群偏好选择销售商品

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

LAYOUT = "heterogeneous-overlap-v2"


def _ranked_assortment_population(data):
    if data["assortment_direct_layout"] != LAYOUT or data["dimensions"]["N"] != 3:
        raise ValueError("Unsupported assortment input")
    m = data["dimensions"]["m"]
    rng = np.random.Generator(np.random.PCG64(data["seed"]))
    shelf = rng.integers(1, 9, m, dtype=np.int8)
    masks = rng.random((m, 3)) < [0.39, 0.37, 0.36]
    alpha = rng.uniform(0.1, 1.5, (m, 3))
    alpha /= alpha.sum(axis=1, keepdims=True)
    utility = alpha * rng.uniform(0.5, 2.0, (m, 1))
    price = rng.uniform(0.6, 3.0, m)
    base = price * (0.7 + 0.05 * shelf + 0.13 * masks.sum(axis=1))
    group_value = price[:, None] * utility * rng.uniform(0.55, 1.4, (m, 3))
    returns = rng.uniform(-0.28, 0.38, (3, 3))
    den = rng.uniform(0.08, 0.31, (3, 3))
    delta = utility.sum(axis=0) / 3
    return (
        np.column_stack((base, utility, group_value)),
        np.column_stack((np.ones(m, dtype=np.int8), shelf, masks)),
        delta,
        returns,
        den,
    )


def _draw(rng, small, size=None, medium=False):
    n = (18 if small else 1009 if medium else 1000003) if size is None else size
    if n < 12:
        raise ValueError("At least 12 SKUs are required")
    d = dict(
        assortment_direct_layout=LAYOUT,
        dimensions={"m": n, "N": 3},
        seed=int(rng.integers(1, 2**31)),
        time_limit_seconds=3600,
    )
    d["resource_limits"] = dict(
        sku_count=max(2, (22 if n < 40 else 25) * n // 100),
        shelf_units=n,
        overlapping_quotas=[max(1, q * n // 1000) for q in (94, 89, 85)],
    )
    items, resource, delta, returns, den = _ranked_assortment_population(d)
    edges = []
    for _ in range(2):
        p = rng.permutation(n).astype("i4")
        edges.append(np.sort(np.column_stack((p, np.roll(p, 1))), axis=1))
    pairs = np.unique(np.vstack(edges), axis=0)
    desc = dict(
        assortment=d,
        model="general linear assortment budgets",
        pair_max=1,
        assortment_direct_layout=d["assortment_direct_layout"],
    )
    return (
        desc,
        dict(items=items, resource=resource, delta=delta, returns=returns, den=den, pairs=pairs),
    )


def _budget_tradeoff(resource, pairs, cap, row):
    """Exhibit a violation of just this row. Never use revenue or retain a witness."""
    n = len(resource)
    shelf = resource[:, 1]
    memberships = resource[:, 2:].sum(axis=1, dtype=np.int32)
    if row == 0:
        score = 4 * memberships + shelf
    elif row == 1:
        score = 2 * memberships - shelf
    else:
        score = 8 * memberships + shelf
    order = np.argsort(score, kind="stable")
    left, right = pairs.T
    if n < 26:
        # On tiny catalogs try other prefixes if the first one violates
        # multiple limits. All quantities are nonnegative.
        conflicts = [set() for _ in range(n)]
        for u, v in pairs:
            conflicts[u].add(v)
            conflicts[v].add(u)
        candidates = order[resource[order, row] > 0]

        def visit(start, omitted, use):
            for pos in range(start, len(candidates)):
                item = candidates[pos]
                if item in omitted:
                    continue
                total = use + resource[item]
                if np.count_nonzero(total > cap) > int(total[row] > cap[row]):
                    continue
                if total[row] > cap[row] or visit(pos + 1, omitted | conflicts[item], total):
                    return True
            return False

        return visit(0, set(), np.zeros_like(cap))
    # A parallel greedy independent set. Include only strict local minima in
    # this round, then exclude their neighbors before considering more SKUs.
    rank = np.empty(n, dtype=np.int32)
    rank[order] = np.arange(n, dtype=np.int32)
    rank[resource[:, row] == 0] = n
    selected = np.zeros(n, dtype=bool)
    while np.any(rank < n):
        best = rank.copy()
        np.minimum.at(best, left, rank[right])
        np.minimum.at(best, right, rank[left])
        added = (rank < n) & (rank == best)
        selected |= added
        rank[added] = n
        rank[left[added[right]]] = n
        rank[right[added[left]]] = n
        chosen = order[selected[order]]
        running = resource[chosen, row].cumsum()
        if len(chosen) and running[-1] > cap[row]:
            stop = np.searchsorted(running, cap[row], side="right") + 1
            use = resource[chosen[:stop]].sum(axis=0)
            if np.count_nonzero(use > cap) == 1:
                return True
    return False


def _ranked_assortment_limits(data):
    r = data["resource_limits"]
    values = [r["sku_count"], r["shelf_units"], *r["overlapping_quotas"]]
    if (
        len(values) != 5
        or any((type(v) is not int or v < 0 for v in values))
        or (not 0 < values[0] <= data["dimensions"]["m"])
    ):
        raise ValueError("Invalid cardinality, shelf or overlapping resource limit")
    return np.array(values, dtype=np.int64)


def structure(d, a):
    n = len(a["items"])
    p = a["pairs"]
    deg = np.bincount(p.ravel(), minlength=n)
    r = a["resource"]
    cap = _ranked_assortment_limits(d["assortment"])
    return dict(
        heterogeneous_attractions=bool(np.all(np.ptp(a["items"][:, 1:4], axis=0) > 0)),
        competing_sku_pairs=bool(
            d["pair_max"] == 1 and len(p) > n and (deg.min() >= 2) and np.all(p[:, 0] < p[:, 1])
        ),
        overlapping_categories=bool(np.any(r[:, 2:].sum(axis=1) >= 2)),
        positive_shelf_and_costs=bool(np.all(r[:, 1] > 0) and np.all(a["items"][:, 0] > 0)),
        individual_products_fit=bool(np.all(r.max(axis=0) <= cap)),
        sku_count_can_bind=_budget_tradeoff(r, p, cap, 0),
        shelf_can_bind=_budget_tradeoff(r, p, cap, 1),
        each_quota_can_bind=all((_budget_tradeoff(r, p, cap, j) for j in (2, 3, 4))),
    )


PROBLEM = "P0095"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = "在交叉品类、货架与商品数约束下加入两组互斥边。资源上限独立于收益和选品决策，抽样后分别检查五项预算的作用。"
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
