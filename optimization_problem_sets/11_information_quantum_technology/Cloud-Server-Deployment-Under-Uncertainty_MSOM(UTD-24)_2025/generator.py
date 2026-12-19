#!/usr/bin/env python3
"""P0058 · 云服务器扩建与分阶段部署

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    S, D, F, L, J = (
        (4, 6, 5, 5, 4) if smoke else (84, 37, 25, 10, 7) if medium else (2303, 221, 105, 19, 13)
    )
    early, late = 2, 2
    G = np.column_stack((np.arange(L) % 3, 3 + np.arange(L) // 4))
    desc = dict(
        model_scope="原模型内变参",
        paper_difference="沿用两阶段行位扩容与服务器采购模型。每个晚到订单从多个兼容中心和供应商中选择，容量、交付时点和重叠吞吐组在同一情景内共享。第一阶段决策跨全部情景共用。",
        scenarios=S,
        centers=L,
        suppliers=J,
        early=early,
        late=late,
        alpha=0.8,
    )
    a = dict(
        groups=G,
        free=rng.integers(max(1, F // (2 * L)), max(2, 1 + F // L), L),
        expansion=rng.integers(max(2, D // (2 * L)), max(3, 2 + D // L), L),
        build_cost=rng.uniform(9, 34, L),
        inventory=np.maximum(1, np.floor((D + F) / J * rng.uniform(0.67, 0.95, J))).astype("i4"),
    )
    group_size = np.bincount(G.ravel())
    a["throughput"] = np.maximum(
        1,
        np.ceil(
            group_size[:, None]
            * rng.uniform(0.42, 0.84, (len(group_size), early + late))
            * (D + F)
            / (L * (early + late))
        ),
    ).astype("i4")
    for phase, s, n, t in [("known", 1, F, early + late), ("new", S, D, late)]:

        def options(total, num):
            return np.argpartition(rng.random((s, n, total)), num - 1, axis=-1)[:, :, :num].astype("i2")

        a[phase + "_center"] = options(L, min(4, L))
        a[phase + "_supplier"] = options(J, min(3, J))
        due = rng.integers(t, size=(s, n, 1))
        a[phase + "_dock"] = rng.uniform(1, 4, (s, n, 1)) + abs(np.arange(t) - due) * rng.uniform(
            3, 13, (s, n, t)
        )
        a[phase + "_penalty"] = rng.uniform(24, 115, (s, n))
        a[phase + "_ship"] = rng.uniform(2, 26, (s, n, min(3, J)))
    return desc, a


def structure(d, a):
    new = a["new_center"]
    S, N, R = new.shape
    return dict(
        recourse_orders_and_choices=bool(N >= 5 and R >= 3 and a["new_supplier"].shape[2] >= 2),
        distinct_uncertainty=bool(len(np.unique(a["new_penalty"][:, 0])) == S),
        shared_scarce_capacity=bool(
            a["inventory"].sum() < N + a["known_center"].shape[1] and a["expansion"].min() > 0
        ),
        multiple_eligible_centers=bool(np.all(np.diff(np.sort(new, axis=-1), axis=-1) > 0)),
        intersecting_throughput_groups=bool(
            np.unique(a["groups"], axis=0).shape[0] > len(np.unique(a["groups"][:, 0]))
        ),
    )


PROBLEM = "P0058"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--observed-orders": None, "--size": "150002"}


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
