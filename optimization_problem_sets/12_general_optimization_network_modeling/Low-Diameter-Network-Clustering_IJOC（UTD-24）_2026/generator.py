#!/usr/bin/env python3
"""P0198 · 按内部短路径划分网络群组

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n = 17 if small else 4093 if medium else 1_000_019
    cycle = np.arange(n, dtype="i4")
    occupied = np.zeros(n, bool)
    starts = np.arange(0, n - 5, 7, dtype="i4")
    widths = rng.integers(2, 5, len(starts))
    widths[: min(3, len(widths))] = [2, 4, 3][: min(3, len(widths))]
    starts = starts + rng.integers(0, 2, len(starts))
    ends = starts + widths
    occupied[starts] = True
    occupied[ends] = True
    free = rng.permutation(cycle[~occupied])
    free = free[: 2 * (len(free) * 3 // 8)].reshape(-1, 2)
    free = free[(np.abs(free[:, 0] - free[:, 1]) > 1) & (np.abs(free[:, 0] - free[:, 1]) != n - 1)]
    edges = np.vstack(
        [np.column_stack([cycle, np.roll(cycle, -1)]), np.column_stack([starts, ends]), free]
    )
    relabel = rng.permutation(n).astype("i4")
    return dict(
        model_scope="原论文完整 2-club 集合划分",
        vertices=n,
        s=2,
        paper_difference="使用一个连通的无向合成图，环边、不同长度的局部弦和随机跨区边共同决定直径。保留全部可行诱导子图和每个顶点的覆盖等式。",
    ), dict(edges=np.sort(relabel[edges], axis=1))


def neighbors(d, a):
    n = d["vertices"]
    e = a["edges"]
    node = e.T.ravel()
    other = e[:, ::-1].T.ravel()
    degree = np.bincount(node, minlength=n)
    ix = np.argsort(node, kind="stable")
    row = node[ix]
    slot = np.arange(len(row)) - np.repeat(np.cumsum(degree) - degree, degree)
    table = np.full((n + 1, 3), n, dtype="i4")
    table[row, slot] = other[ix]
    return table


def structure(d, a):
    n = d["vertices"]
    e = a["edges"]
    table = neighbors(d, a)
    order = np.empty(n, dtype="i4")
    # Consecutive edges in the initial spanning cycle share their true endpoint.
    prev = np.roll(e[:n], 1, axis=0)
    u = np.where((e[:n, 0] == prev[:, 0]) | (e[:n, 0] == prev[:, 1]), e[:n, 0], e[:n, 1])
    order[u] = np.arange(n)
    span = np.abs(order[e[n:, 0]] - order[e[n:, 1]])
    span = np.minimum(span, n - span)
    return dict(
        connected_spanning_cycle=bool(
            len(np.unique(u)) == n and np.all(np.any(e[:n] == np.roll(u, -1)[:, None], axis=1))
        ),
        heterogeneous_degrees=bool(np.any(table[:n, 2] == n) and np.any(table[:n, 2] != n)),
        cycles_beyond_paths=bool(np.any(span == 2) and np.any(span == 4)),
        cross_region_edges=bool(np.max(span) > n // 4),
    )


PROBLEM = "P0198"
EXTENSION = False
SCOPE = "原论文完整 2-club 集合划分"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1000001"}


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
