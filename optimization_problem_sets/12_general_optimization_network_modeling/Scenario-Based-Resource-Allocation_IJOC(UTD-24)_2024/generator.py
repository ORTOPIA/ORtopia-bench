#!/usr/bin/env python3
"""P0060 · 依据给定情景评估进行资源配置

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, m, k = (31, 56, 8) if smoke else (4733, 8419, 13) if medium else (360_011, 640_003, 20)
    ids = np.column_stack([rng.permutation(np.arange(m) % n) for j in range(k)]).astype("i4")
    for j in range(1, k):
        bad = (ids[:, :j] == ids[:, j, None]).any(axis=1)
        while bad.any():
            ids[bad, j] = rng.integers(n, size=bad.sum())
            bad = (ids[:, :j] == ids[:, j, None]).any(axis=1)
    cost = rng.uniform(0.85, 1.18, n)
    a = dict(
        cost=cost,
        benefit=rng.uniform(0.55, 1.4, n),
        ids=ids,
        observed=rng.uniform(0.5, 2.7, (m, k)),
        axis=rng.uniform(0.63, 1.1, (m, k)),
        extra=rng.uniform(-1, 1, (2, m, k)),
        slope=rng.uniform(0.12, 0.30, (2, m)),
        delta=rng.uniform(-0.2, 0.2, (2, m, k)),
    )
    # A signed diagonal difference in the last two cuts, independent of
    # the allocation choices and of the budget. Other entries are zero.
    a["delta"][0] += rng.uniform(0.16, 0.56, (m, 1))
    count=rng.integers(max(4,k//2),k+1,m)
    inactive=np.arange(k)>=count[:,None]
    a["axis"][inactive]=0.
    a["extra"][:,inactive]=0.
    a["delta"][:,inactive]=0.
    return (
        dict(
            model_scope="原模型内变参",
            paper_difference="沿用已归档模型式 (25) 的外生系数输入。各情景影响数目可变的项目，axis 为零处为填充，公共预算与风险价格跨情景耦合，预算和截距独立于最优分配。",
            budget=float(1.55 * n),
            theta=float(0.12 * m),
        ),
        a,
    )


def coefficients(a):
    axis = a["axis"]
    m = len(axis)
    zero = np.zeros(m)
    for w, coef, shift in (
        (axis, zero, zero),
        (-axis, zero, zero),
        (a["extra"][0], a["slope"][0], a["delta"][0].sum(axis=1)),
        (a["extra"][1], -a["slope"][1], a["delta"][1].sum(axis=1)),
    ):
        yield w, coef, shift - np.sum(w * a["observed"], axis=1)


def epigraph(a, x, beta):
    local = x[a["ids"]]
    return np.maximum.reduce(
        [np.sum(w * local, axis=1) - rate * beta + offset for w, rate, offset in coefficients(a)]
    )


def structure(d, a):
    ids = a["ids"]
    n = len(a["cost"])
    axis = a["axis"]
    reference = np.sum(axis * a["observed"], axis=1)
    # A portfolio concentrated in project i has absolute-deviation cost at
    # least reference.sum() plus its supported slope, less twice the affected
    # references. This is a lower bound for every beta, since two cuts have
    # zero beta slope and the price of beta is positive.
    response = np.bincount(ids.ravel(), weights=axis.ravel(), minlength=n)
    rebates = np.bincount(ids.ravel(), weights=((axis>0)*reference[:,None]).ravel(), minlength=n)
    lower = reference.sum() + d["budget"] * (response - a["benefit"]) / a["cost"] - 2 * rebates
    spread = np.full(n, d["budget"] / a["cost"].sum())
    feasible = float(epigraph(a, spread, 0).sum() - a["benefit"] @ spread)
    return dict(
        no_single_project_can_be_optimal=bool(lower.min() > feasible),
        participation=bool(np.all(response > 0)),
        distinct_observations=bool(len(np.unique(a["observed"][:, 0])) == len(ids)),
        opposed_risk_slopes=bool(np.min(a["slope"]) > 0),
    )


PROBLEM = "P0060"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--project-market": None, "--size": "1000002"}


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
