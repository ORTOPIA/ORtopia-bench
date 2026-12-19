#!/usr/bin/env python3
"""P0025 · 多院区手术日麻醉医师常规与候召安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import combinations
from itertools import product
import numpy as np


def _draw(rng, smoke, medium=False):
    I, S = (7, 3) if smoke else (47, 7) if medium else (313, 12)
    eligible = rng.random((I, S)) < 0.37
    eligible[np.arange(I), rng.integers(S, size=I)] = True
    order = rng.permutation(I)
    pred = []
    for i in range(2, I):
        if rng.random() < 0.70 or i == 2:
            previous = rng.choice(order[:i], size=1 + int(i > 4 and rng.random() < 0.47), replace=False)
            pred.extend((int(p), int(order[i])) for p in previous)
    mean = np.maximum(2, np.rint((I / S) * rng.uniform(0.91, 1.09, S))).astype("i4")
    return (
        dict(
            model_scope="原模型内变参",
            paper_difference="恢复事前候召名单和需求揭示后的逐院区调用顺序约束。联合需求不确定预算为 2，各院区有独立的账单工时上下界，包含全部可行整数报告。",
            regular_hours=7.5,
            call_hours=5.25,
            called_cost=4.6,
            standby_cost=0.95,
            overtime=5.1,
            idle=1.7,
            beta_low=6.6,
            beta_high=7.65,
            tau=2,
        ),
        dict(
            eligible=eligible,
            precedence=np.asarray(pred, dtype="i4"),
            mean=mean,
            low_offset=rng.uniform(0.1, 0.9, S),
            high_offset=rng.uniform(1.1, 2.5, S),
        ),
    )


def demand_set(mean):
    n = len(mean)
    values = [mean.copy()]
    for size in (1, 2):
        for chosen in combinations(range(n), size):
            for change in product((-1, 1), repeat=size):
                d = mean.copy()
                d[list(chosen)] += change
                values.append(d)
    return np.asarray(values)


def limits(d, a):
    demand = demand_set(a["mean"])
    return d["beta_low"] * demand + a["low_offset"], d["beta_high"] * demand + a["high_offset"]


def structure(d, a):
    g = a["precedence"]
    eligible = a["eligible"]
    I, S = eligible.shape
    low, high = limits(d, a)
    checks = dict(
        nonempty_precedence=bool(len(g) > 0 and np.all(g[:, 0] != g[:, 1])),
        consequential_ordering=bool(np.any(eligible[g[:, 0]] != eligible[g[:, 1]])),
        diverse_site_assignments=bool(
            eligible.any(axis=0).all() and eligible.any(axis=1).all() and not np.all(eligible)
        ),
        all_budgeted_reports=bool(len(low) == 1 + 2 * S + 2 * S * (S - 1) and np.all(high > low)),
        reports_move_staffing_needs=bool(np.all(np.ptp(high, axis=0) > d["regular_hours"])),
    )
    if I == 313:
        # A precedence edge creates one standby row and one call row per
        # report and hospital. Count the actual sampled DAG before publication.
        reports = len(low)
        variables = I * S + I + reports * (I * S + S) + 1
        rows = I + len(g) + reports * (I + len(g) * S + 2 * S + 1)
        checks["large_model_size"] = min(variables, rows) > 1_000_000
    return checks


PROBLEM = "P0025"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "82"}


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
