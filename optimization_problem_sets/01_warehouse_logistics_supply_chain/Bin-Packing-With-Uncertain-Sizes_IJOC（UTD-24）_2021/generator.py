#!/usr/bin/env python3
"""P0029 · 尺寸不确定时的开箱与物品分配

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, m, periods, classes = (
        (30, 5, 7, 4) if smoke else (1220, 12, 13, 7) if medium else (40_003, 26, 17, 13)
    )
    group = rng.integers(classes, size=n)
    baseline = rng.uniform(5, 22, n)
    common = rng.uniform(0.73, 1.32, (periods, classes))
    sizes = np.maximum(
        1, np.rint(baseline * common[:, group] * rng.uniform(0.8, 1.2, (periods, n)))
    ).astype("i2")
    mass = rng.uniform(0.6, 1.4, periods)
    mass /= mass.sum()
    sites = rng.uniform(0, 1, (m, 2))
    customers = rng.uniform(0, 1, (n, 2))
    quote = rng.uniform(0.4, 1.8, (n, m)) + 4 * np.linalg.norm(customers[:, None] - sites, axis=2)
    quote += rng.uniform(0, 0.9, (classes, m))[group]
    quote[:, 0] *= 0.54
    costs = rng.uniform(0.5, 1.3, m) * n / m
    expected = np.dot(mass, sizes.sum(axis=1))
    cap = np.ceil(expected / m * rng.uniform(0.86, 1.27, m)).astype("i8")
    cap[-1] += int(np.ceil(expected * 0.11))
    # Extra reserve capacity has its own positive opening charge and individual
    # handling prices; assignments into the reserve still incur ordinary risk.
    costs[-1] *= 1.7
    return dict(
        model_scope="原模型内变参",
        epsilon=0.19,
        paper_difference="保留 CBP-IP 全部箱柜、物品与有限支撑概率约束。各物品的体积受货类与个体情景冲击影响，固定开箱费及装箱报价独立生成。",
    ), dict(size=sizes, probability=mass, opening=costs, quote=quote, capacity=cap)


def loads(assign, sizes, m):
    return np.vstack([np.bincount(assign, weights=row, minlength=m) for row in sizes])


def structure(d, a):
    n, m = a["quote"].shape
    used = loads(a["quote"].argmin(axis=1), a["size"], m)
    success = a["probability"] @ (used <= a["capacity"])
    return dict(
        all_item_bin_quotes=bool(np.all(np.ptp(a["quote"], axis=1) > 0)),
        independent_cheapest_assignment_infeasible=bool(np.any(success < 1 - d["epsilon"])),
        chance_constraint_can_ignore_some_scenarios=bool(np.min(a["probability"]) < d["epsilon"]),
        distinct_joint_histories=bool(len(np.unique(a["size"], axis=0)) == len(a["size"])),
        five_items_fit_together_in_all_scenarios=bool(
            np.sort(a["size"].max(axis=0))[:5].sum() <= np.max(a["capacity"])
        ),
    )


PROBLEM = "P0029"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--common-bin-capacity": None, "--size": "2008"}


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
