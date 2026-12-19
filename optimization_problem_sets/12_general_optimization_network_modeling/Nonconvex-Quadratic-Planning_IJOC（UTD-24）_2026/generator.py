#!/usr/bin/env python3
"""P0197 · 利用固定参考区间评估有界作业方案

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import combinations
import numpy as np


def _draw(rng, small, medium=False):
    side = 2 if small else 24 if medium else 160
    n = side * side
    if small:
        edges = np.array(list(combinations(range(n), 2)), dtype="i4")
    else:
        site = np.arange(n, dtype="i4").reshape(side, side)
        shifts = ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1))
        layers = [np.column_stack((site.ravel(), np.roll(site, s, axis=(0, 1)).ravel())) for s in shifts]
        layers.append(rng.permutation(n).reshape(-1, 2))
        random_links=rng.integers(n,size=(n,2))
        layers.append(random_links[random_links[:,0]!=random_links[:,1]])
        edges = np.unique(np.sort(np.vstack(layers), axis=1), axis=0).astype("i4")
    i, j = edges.T
    e = len(i)
    signed = rng.uniform(0.45, 1.8, e) * np.where(rng.random(e) < 0.78, 1.0, -1.0)
    # On binaries, 2W-x_i-x_j is the negative cut indicator. Perturbing
    # linear costs and positive diagonal curvature preserves continuous choices.
    linear = (
        rng.uniform(-1.6, 1.6, n)
        - np.bincount(i, weights=signed, minlength=n)
        - np.bincount(j, weights=signed, minlength=n)
    )
    groups = 1 if small else n // 32
    pool = rng.permutation(n) % groups
    epool = pool[np.where(rng.integers(2, size=e), i, j)]
    resource = rng.uniform(0.5, 1.7, n)
    pair_resource = rng.uniform(0.28, 1.25, e)
    diag_resource = rng.uniform(.13,.41,n)
    points = np.column_stack([np.zeros(n),rng.uniform(.21,.43,n),rng.uniform(.57,.80,n),np.ones(n)])
    xs = np.bincount(pool, weights=resource, minlength=groups)
    ws = np.bincount(epool, weights=pair_resource, minlength=groups)+np.bincount(pool,weights=diag_resource,minlength=groups)
    lo = rng.uniform(0.30, 0.42, groups) * xs
    hi = rng.uniform(0.49, 0.57, groups) * xs + rng.uniform(0.24, 0.32, groups) * ws
    return dict(
        model_scope="归档共享分段 McCormick 有界 QCQP 松弛",
        paper_difference="合成二维相互作用图、远程边、异质断点、带正负号的二次费用和跨变量的线性/二次资源行。每变量三个区间，partition_points 为全部断点。每组资源行的上下界同时约束线性、双线性项与 diag_resource 加权的 W_ii，对角项保留原上下界。",
    ), dict(
        edges=edges,
        breakpoint=points[:,1], partition_points=points, diag_resource=diag_resource,
        linear=linear,
        edge_cost=2 * signed,
        curvature=rng.uniform(0.20, 1.10, n),
        pool=pool,
        edge_pool=epool,
        resource=resource,
        pair_resource=pair_resource,
        low=lo,
        high=hi,
    )


def structure(d, a):
    n = len(a["linear"])
    i, j = a["edges"].T
    g = len(a["low"])
    res = np.bincount(a["pool"], weights=a["resource"], minlength=g)
    pair = np.bincount(a["edge_pool"], weights=a["pair_resource"], minlength=g)+np.bincount(a["pool"],weights=a["diag_resource"],minlength=g)
    # The same deterministic interior test point is available to the reviewer
    # but is neither a generation witness for the bounds nor a solver start.
    return dict(
        non_chain_graph=bool(len(i) > n and np.min(np.bincount(np.r_[i, j], minlength=n)) >= 3),
        intersecting_partition_interactions=bool(
            len(np.unique(a["breakpoint"])) == n
            and np.all((a["breakpoint"] > 0) & (a["breakpoint"] < 1))
        ),
        real_diagonal_curvature=bool(np.all(a["curvature"] > 0) and np.ptp(a["curvature"]) > 0),
        nontrivial_shared_resources=bool(np.all(a["high"] < res + pair) and np.all(a["low"] > 0)),
        interior_point_feasible=bool(
            np.all(0.45 * res >= a["low"]) and np.all(0.45 * res + 0.45**2 * pair <= a["high"])
        ),
    )


PROBLEM = "P0197"
EXTENSION = False
SCOPE = "归档共享分段 McCormick 有界 QCQP 松弛"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--priced-chain": None, "--size": "1000002"}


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
