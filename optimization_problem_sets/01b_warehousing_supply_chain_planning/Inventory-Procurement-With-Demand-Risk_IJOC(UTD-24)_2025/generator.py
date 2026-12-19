#!/usr/bin/env python3
"""P0036 · 需求分布不确定时的库存采购安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    N, K = (43, 4) if smoke else (2048, 6) if medium else (337003, 8)
    base = rng.uniform(18, 31, K)
    loading = rng.uniform(-1.5, 2.4, (3, K))
    weather = rng.normal(0, 1, (N, 3))
    local = rng.normal(0, 2.8, (N, K))
    demand = np.maximum(0.2, base + weather @ loading + local)
    limit = base + np.sqrt((loading**2).sum(axis=0) + 2.8**2) * 3.15
    return (
        dict(
            model_scope="原模型内变参",
            epsilon=0.15,
            radius=0.075,
            common_dual_norm=1.0,
            paper_difference="沿用每个库存的采购上界和联合需求的 Wasserstein 风险条件。每条观测同时含共同市场因素与独立品种冲击，保留逐场景的可服务选择。已将论文透视式中由二元选择唯一确定的分量代回。",
            projection="For z=1, u=x,w=0; for z=0, u=0,w=x. Bound s <= z*min_i(cap_i-demand_ji) comes from the stated procurement box; with s>=0 this also excludes unserviceable observations.",
        ),
        dict(demand=demand, cost=rng.uniform(0.8, 3.0, K), cap=limit),
    )


def lower_tail(margin, eps):
    a = np.sort(np.maximum(margin, 0))
    mass = eps * len(a)
    k = int(mass)
    return float((a[:k].sum() + (mass - k) * a[k]) / len(a))


def structure(d, a):
    obs = a["demand"]
    centered = obs - obs.mean(axis=0)
    cap = a["cap"]
    eps = d["epsilon"]
    theta = d["radius"]
    return dict(
        full_rank_joint_demand=bool(np.linalg.matrix_rank(centered.T @ centered) == obs.shape[1]),
        stock_specific_shocks=bool(np.all(np.std(np.diff(obs, axis=1), axis=0) > 1.0)),
        feasible_risk_at_capacity=bool(lower_tail((cap - obs).min(axis=1), eps) > theta),
        mean_purchase_exposes_risk=bool(lower_tail((obs.mean(axis=0) - obs).min(axis=1), eps) < theta),
        heterogeneous_prices=bool(np.ptp(a["cost"]) > 0),
    )


PROBLEM = "P0036"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--joint-catalog": None, "--size": "1000002"}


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
