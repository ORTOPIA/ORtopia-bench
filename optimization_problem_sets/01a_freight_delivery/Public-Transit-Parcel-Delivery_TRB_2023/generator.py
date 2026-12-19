#!/usr/bin/env python3
"""P0279 · 利用公交车队线路与站点运输包裹

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, B, L, F, k = (
        (55, 19, 10, 3, 6)
        if smoke
        else (10007, 151, 56, 7, 10) if medium else (1_000_003, 1601, 509, 43, 24)
    )

    # Each line traverses all its boarding stops before all its discharge stops.
    # Cover every station once, then randomize the rest of the service pattern.
    def calls():
        grid = np.empty((L, k), dtype="i4")
        permutation = rng.permutation(B)
        for l in range(L):
            mandatory = permutation[l::L]
            other = np.setdiff1d(np.arange(B), mandatory, assume_unique=True)
            grid[l] = rng.permutation(
                np.r_[mandatory, rng.choice(other, k - len(mandatory), replace=False)]
            )
        return grid

    incoming, outgoing = calls(), calls()
    start = np.empty((n, 2), dtype="i4")
    end = np.empty_like(start)
    todo = np.arange(n)
    while len(todo):
        a = rng.integers(L, size=len(todo))
        b = (a + rng.integers(1, L, size=len(todo))) % L
        for col, line in enumerate([a, b]):
            start[todo, col] = incoming[line, rng.integers(k, size=len(todo))]
            end[todo, col] = outgoing[line, rng.integers(k, size=len(todo))]
        todo = todo[(start[todo, 0] == start[todo, 1]) | (end[todo, 0] == end[todo, 1])]
    fleet = rng.permutation(np.arange(L) % F).astype("i4")
    cost = np.r_[rng.uniform(0.4, 1.6, 2 * B), rng.uniform(5, 14, L), rng.uniform(14, 28, F)]
    return dict(
        model_scope="原模型内变参",
        paper_difference="按各订单允许的起讫站与真实线路停靠表取完整交集。车队、线路、站点的启用和容量互相制约。",
        b=B,
        f=F,
        budget=float(0.48 * cost.sum()),
        count=[max(2, int(1.47 * B)), max(2, int(0.68 * L)), max(1, int(0.72 * F))],
    ), dict(
        start=start,
        end=end,
        incoming=incoming,
        outgoing=outgoing,
        fleet=fleet,
        cost=cost,
        demand=rng.integers(2, 15, n, dtype="i2"),
        linecap=np.maximum(3, rng.uniform(0.54, 1.35, L) * n * 8 / L).astype("i4"),
        stationcap=np.maximum(4, rng.uniform(0.6, 1.45, 2 * B) * n * 8 / B).astype("i4"),
    )


def paths(d, a):
    B = d["b"]
    inc, out = a["incoming"], a["outgoing"]
    L, k = inc.shape
    keys = (inc[:, :, None] * B + out[:, None, :]).ravel()
    sr = np.argsort(keys, kind="stable")
    sorted_keys = keys[sr]
    line_ids = (sr // (k * k)).astype("i4")
    customers = []
    services = []
    board = []
    alight = []
    for xs in a["start"].T:
        for ys in a["end"].T:
            requested = xs * B + ys
            left = np.searchsorted(sorted_keys, requested, side="left")
            num = np.searchsorted(sorted_keys, requested, side="right") - left
            for offset in range(int(num.max())):
                use = np.flatnonzero(num > offset).astype("i4")
                customers.append(use)
                services.append(line_ids[left[use] + offset])
                board.append(xs[use])
                alight.append(B + ys[use])
    return tuple(np.concatenate(v) for v in (customers, services, board, alight))


def structure(d, a):
    orders, lines, _, _ = paths(d, a)
    # Distinct station labels for one and the same line are not a routing choice.
    first = np.full(len(a["demand"]), len(a["fleet"]), dtype="i4")
    last = np.full_like(first, -1)
    np.minimum.at(first, orders, lines)
    np.maximum.at(last, orders, lines)
    # Opening the largest allowed subset of lines must not serve all demand.
    max_capacity = np.sort(a["linecap"])[-d["count"][1] :].sum()
    n = len(a["demand"])
    opts = np.sort(a["start"], axis=1)
    exit_ = np.sort(a["end"], axis=1)
    signatures = np.c_[opts, exit_]
    return dict(
        multiple_admissible_paths=bool(np.all(first < last)),
        line_capacity_tradeoff=bool(np.all(a["linecap"] > 0) and max_capacity < a["demand"].sum()),
        heterogeneous_station_sets=bool(len(np.unique(signatures, axis=0)) >= 0.97 * n),
        fleet_and_station_competition=bool(
            d["count"][0] < 2 * d["b"] and d["count"][1] < len(a["fleet"]) and d["count"][2] < d["f"]
        ),
        insufficient_funds_to_open_all=bool(d["budget"] < a["cost"].sum()),
    )


PROBLEM = "P0279"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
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
