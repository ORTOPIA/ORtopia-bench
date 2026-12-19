#!/usr/bin/env python3
"""P0045 · 群体政策约束下的个性化营销

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, g = (40, 3) if smoke else (9500, 11) if medium else (1_000_003, 21)
    group = np.column_stack(
        [rng.permutation(np.arange(n) % g), g + rng.permutation(np.arange(n) % g)]
    ).astype("i4")
    propensity = rng.uniform(0.1, 0.9, (n, 3))
    propensity[:, 0] += 0.24 + 0.1 * (group[:, 0] % 3)
    cost = rng.uniform(0.35, 1.4, (n, 3)) * (1 + np.array([0.85, 0.22, 0.04]))
    effect = rng.uniform(0.25, 1.25, (n, 3))
    K = 2 * g
    return dict(
        model_scope="原模型内变参",
        paper_difference="保留个体层面全部计数、费用及两类组间差异限制。地区和渠道群体交叠，受资金和投放额度约束。",
    ), dict(
        group=group,
        propensity=propensity / 1.45,
        cost=cost,
        effect=effect,
        low=rng.uniform(0.025, 0.055, (K, 3)),
        high=rng.uniform(0.27, 0.45, (K, 3)),
        mincost=rng.uniform(0.05, 0.12, K),
        maxcost=rng.uniform(0.49, 0.73, K),
        lambda_=rng.uniform(0.92, 1.09, (K, K, 3)),
        margin=rng.uniform(0.035, 0.105, (K, K, 3)),
        gamma=rng.uniform(0.93, 1.13, (K, K)),
        allow=rng.uniform(0.07, 0.2, (K, K)),
    )


def scores(a, x):
    group = a["group"]
    k = int(group.max()) + 1
    count = np.bincount(group.ravel(), minlength=k)
    matrix = np.c_[x, np.sum(x * a["cost"], axis=1), np.sum(x * a["effect"], axis=1)]
    result = np.zeros((k, 5))
    for col in group.T:
        np.add.at(result, col, matrix)
    return result / count[:, None]


def structure(d, a):
    p = a["propensity"]
    naive = np.eye(3)[p.argmax(axis=1)]
    views = scores(a, naive)
    return dict(
        personalized_profits=bool(np.unique(p[:, 0]).size == len(p)),
        overlapping_groups=bool(np.all(a["group"][:, 0] != a["group"][:, 1])),
        individual_choices_exceed_quotas=bool(np.any(views[:, :3] > a["high"])),
        individual_choices_exceed_budgets=bool(np.any(views[:, 3] > a["maxcost"])),
    )


PROBLEM = "P0045"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "333336"}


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
