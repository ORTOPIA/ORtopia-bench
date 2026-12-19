#!/usr/bin/env python3
"""P0431 · 预约排序与延迟风险控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    I, J, N = (5, 3, 14) if smoke else (23, 5, 515) if medium else (64, 7, 9001)
    count = np.bincount(np.r_[np.arange(J), rng.integers(J, size=I - J)], minlength=J)
    rare = np.zeros(N)
    rare[rng.permutation(N)[: max(1, round(0.065 * N))]] = 1
    base = rng.uniform(6.2, 7.6, J)
    z = (
        base[None, None, :]
        + rng.uniform(-0.6, 0.6, (1, I, J))
        + rng.uniform(-0.55, 0.55, (N, I, J))
        + 3.65 * rare[:, None, None]
    )
    return dict(
        model_scope="原模型内变参",
        paper_difference="在共同整数预约表上同时优化类型顺序。高负荷日保留每个时隙和患者类型的独立差异，所有顺序对部分高负荷日都有正加班。",
        horizon=int(7.95 * I),
        beta=0.22,
        phi=0.04,
        p=2,
    ), dict(service=z, type_count=count, tolerance=5 + I * rng.uniform(0.58, 0.72, J))


def risks(d, a, order, times):
    z = a["service"]
    N, I, J = z.shape
    finish = np.zeros(N)
    before = np.empty((N, I))
    for i, j in enumerate(order):
        before[:, i] = np.maximum(finish, times[i])
        finish = before[:, i] + z[:, i, j]
    return before, finish


def tail(values, beta):
    vals = np.sort(values, axis=0)[::-1]
    mass = beta * len(vals)
    k = int(mass)
    return (vals[:k].sum(axis=0) + (mass - k) * vals[k]) / mass


def structure(d, a):
    z = a["service"]
    N, I, J = z.shape
    # Earlier slots have a smaller accumulated delay. Check that an ordinary
    # equally spaced calendar serving the most delay-sensitive types first is
    # feasible. The solver receives neither this order nor appointment times.
    priority = np.argsort(a["tolerance"], kind="stable")
    order = np.repeat(priority, a["type_count"][priority])
    before, finish = risks(d, a, order, np.zeros(I))
    offsets = d["phi"] / d["beta"] * np.sqrt(np.arange(I))
    baseline = np.floor(np.linspace(0, d["horizon"], I))
    spaced, _ = risks(d, a, order, baseline)
    return dict(
        positive_overtime_for_every_order=bool(np.max(np.sum(z.min(axis=2), axis=1)) > d["horizon"]),
        observed_service_profiles_distinct=bool(np.unique(z[:, 0, 0]).size == N),
        zero_spacing_breaks_delay_limit=bool(
            np.any(tail(before, d["beta"])[1:] + offsets[1:] > a["tolerance"][order[1:]])
        ),
        ordinary_feasible_calendar=bool(
            np.all(
                tail(spaced - baseline[None, :], d["beta"])[1:] + offsets[1:]
                <= a["tolerance"][order[1:]]
            )
        ),
        nontrivial_sequencing=bool(np.all(a["type_count"] > 0) and J >= 3),
    )


PROBLEM = "P0431"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1002", "--scenarios": "3", "--individual-patients": None}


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
