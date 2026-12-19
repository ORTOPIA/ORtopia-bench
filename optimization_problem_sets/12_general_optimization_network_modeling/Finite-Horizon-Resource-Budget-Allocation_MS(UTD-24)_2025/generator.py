#!/usr/bin/env python3
"""P0453 · 资源分配与各期行动安排问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 38 if smoke else 4021 if medium else 1_000_003
    g = 4 if smoke else 23 if medium else 157
    group = rng.permutation(np.arange(n) % g).astype("i4")
    revenue = rng.uniform(0.41, 0.96, (n, 3))
    curvature = rng.uniform(0.08, 0.32, (n, 3))
    use = rng.uniform(0.13, 0.94, (3, n, 3))
    contract = rng.uniform(0.16, 0.89, (n, 3))
    budget = n * np.array([0.25, 0.31, 0.28])
    return dict(
        model_scope="原模型内变参",
        paper_difference="保留有限期 PCP 的紧凸动作集、逐期凹回报及共享资源预算；每期的收益曲率与用量独立生成。",
    ), dict(
        revenue=revenue,
        curvature=curvature,
        use=use,
        contract=contract,
        group=group,
        budget=budget,
        quota=np.bincount(group) * rng.uniform(0.18, 0.42, g),
    )


def structure(d, a):
    n = len(a["revenue"])
    preferred = a["revenue"].argmax(axis=1)
    loads = a["use"][:, np.arange(n), preferred].sum(axis=1)
    return dict(
        distinct_revenue_profiles=bool(np.unique(a["revenue"][:, 0]).size == n),
        infeasible_all_local_favorites=bool(np.any(loads > a["budget"])),
        bounded_resource_reward_ratio=bool(np.min(a["use"]) > 0.1 and np.min(a["contract"]) > 0.1),
        strictly_concave=bool(np.all(a["curvature"] > 0)),
    )


PROBLEM = "P0453"
EXTENSION = False
SCOPE = "原模型内变参"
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
