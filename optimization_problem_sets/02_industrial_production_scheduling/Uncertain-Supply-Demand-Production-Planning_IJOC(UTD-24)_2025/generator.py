#!/usr/bin/env python3
"""P0006 · 产量选择影响供需分布的多工厂生产与销售安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, h = (6, 3) if smoke else (280, 4) if medium else (10_007, 4)
    f = 3
    patterns = ((np.arange(8)[:, None] >> np.arange(f)) & 1).astype("i1")
    lo = rng.uniform(1.9, 4.2, (n, f))
    hi = lo + rng.uniform(1.6, 4.8, (n, f))
    yields = rng.uniform(0.45, 1.32, (n, 8, h, f)) + 0.19 * patterns[None, :, None, :]
    local_demand = rng.uniform(3, 14, (n, 1, 1))
    demand = (
        local_demand
        * rng.uniform(0.50, 1.44, (n, 8, h))
        * (1 + 0.07 * patterns.sum(axis=1)[None, :, None])
    )
    prob = rng.uniform(0.35, 1.8, (n, 8, h))
    prob /= prob.sum(axis=2, keepdims=True)
    price = rng.uniform(2.3, 5.3, n)
    discount = price * rng.uniform(0.12, 0.46, n)
    return dict(
        model_scope="原模型内变参",
        paper_difference="保留附录 A 全部生产档位、分布选择与不确定产销条件；三家工厂的可用产能独立于各产品的定价和产量决策。",
    ), dict(
        pattern=patterns,
        threshold=lo,
        maximum=hi,
        yield_rate=yields,
        demand=demand,
        prob=prob,
        price=price,
        discount=discount,
        cost=rng.uniform(0.65, 2.38, (n, f)),
        budget=n * rng.uniform(1.60, 2.40, f),
    )


def structure(d, a):
    n = len(a["price"])
    return dict(
        full_configuration_set=bool(len(np.unique(a["pattern"], axis=0)) == 2 ** a["cost"].shape[1]),
        conflicting_production_capacity=bool(np.all(a["threshold"].sum(axis=0) > a["budget"])),
        heterogeneous_scenario_distributions=bool(
            np.unique(a["demand"][:, 0, 0]).size == n and np.all(np.ptp(a["yield_rate"], axis=2) > 0)
        ),
        positive_salvage_discount=bool(np.all((a["discount"] > 0) & (a["discount"] < a["price"]))),
    )


PROBLEM = "P0006"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--shared-factory-catalog": None, "--size": "500002"}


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
