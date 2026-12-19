#!/usr/bin/env python3
"""P0008 · 诊断样本与检测结果的每日运输和处理安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    n, T = (5, 5) if smoke else (58, 12) if medium else (248, 32)
    xy = rng.uniform(0, 48, (n, 2))
    xy[0] = [23, 24]
    distance = np.ceil(cdist(xy, xy)).astype(np.int16)
    if smoke:
        radius = np.full(T, 2 * int(distance[0].max()) + 15)
        courier = np.full(T, 2)
        stops = np.full(T, 2)
    else:
        radius = rng.integers(58, 96, T)
        courier = rng.integers(8, 15, T)
        stops = rng.integers(4, 8, T)
    initial = rng.integers(0, 6, (n - 1, 7))
    new = rng.poisson(rng.uniform(0.15, 3.1, (1, n - 1)), (T, n - 1))
    alpha = np.zeros((3, T, T))
    hist = np.zeros((T, n - 1, 3))
    for k in range(3):
        temp = rng.integers(1, 7, (T, 4))
        temp = temp / temp.sum(axis=1, keepdims=True)
        for t in range(T):
            qty = min(4, T - t)
            alpha[k, t, t : t + qty] = temp[t, :qty]
        tail = rng.uniform(0.08, 0.22, (3, n - 1))
        hist[:3, :, k] = tail * initial[:, 2 * k + 1]
    cap = radius * courier
    penalty = rng.integers(1, 11, 7)
    return dict(
        locations=n,
        days=T,
        budget=int(cap.sum() * 0.63),
        week_budget=int(cap[:7].sum() * 0.53),
        paper_scope="Full flexible OST, seven stage inventories and terminal return of results, variable completion calendars and day-specific feasible clinic tours.",
    ), dict(
        distance=distance,
        radius=radius,
        couriers=courier,
        max_stops=stops,
        initial=initial,
        arrivals=new,
        completion=alpha,
        history=hist,
        penalty=penalty,
    )


def structure(d, a):
    n, T = d["locations"], d["days"]
    checks = dict(
        coverage_competes_daily=bool(np.any(a["couriers"] * a["max_stops"] < n - 1) or n <= 5),
        two_mileage_budgets=bool(
            d["budget"] < sum(a["radius"] * a["couriers"])
            and d["week_budget"] < sum(a["radius"][:7] * a["couriers"][:7])
        ),
        heterogeneous_lab_delays=bool(np.ptp(np.diagonal(a["completion"], axis1=1, axis2=2)) > 0.05),
        heterogeneous_terminal_penalties=bool(np.ptp(a["penalty"]) > 0),
        analyte_processing_spans_days=bool(np.any(a["completion"][:, 0, 2] > 0)),
    )
    if n == 248:
        # Each directed arc between reachable nonterminal clinics contributes
        # one route binary and both stop-count and mileage inequalities.
        reachable = (2 * a["distance"][0, 1:-1] <= a["radius"][:, None]).sum(axis=1)
        checks["large_model_size"] = bool(np.sum(reachable * (reachable - 1)) > 1_000_000)
    return checks


PROBLEM = "P0008"
EXTENSION = False
SCOPE = "多阶段样本与检验结果取送"
DIFFERENCE = "保留七个阶段库存和末端结果返送，诊所可行路线及完成日历按日变化。"
RETIRED_OPTIONS = {"--clinics": "340", "--days": "9"}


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
