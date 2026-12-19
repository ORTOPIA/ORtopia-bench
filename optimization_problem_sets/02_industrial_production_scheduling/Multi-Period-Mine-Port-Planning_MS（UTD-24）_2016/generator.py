#!/usr/bin/env python3
"""P0215 · 多期矿山计划选择与港口矿石配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    mines, plans, grades, T = (4, 2, 2, 3) if small else (105, 3, 2, 18) if medium else (2303, 3, 2, 73)
    dims = (mines, plans, grades, T)
    volume = rng.uniform(0.65, 1.45, (mines, 1, grades, 1)) * rng.uniform(0.7, 1.4, dims)
    volume *= np.linspace(0.62, 1.48, plans)[None, :, None, None]
    assay = (
        rng.uniform(40, 65, (mines, 1, grades, 1, 1))
        + rng.uniform(-7, 7, (*dims, 2))
        + np.array([0.0, 6.0])[None, None, None, None, :]
        + np.linspace(-5, 4, plans)[None, :, None, None, None]
    )
    price = np.linspace(1.0, 2.15, plans) * rng.uniform(0.96, 1.04, (mines, plans))
    # Independent port budgets sit strictly between lower-output and
    # production-intensive aggregate supply over the horizon.
    total = volume[:, 0].sum(axis=(0, 1))
    cap = np.stack([total * rng.uniform(0.70, 0.91, T), total * rng.uniform(0.89, 1.02, T)])
    mid = rng.uniform(43, 62, (3, grades, T, 2))
    mid[:, :, :, 1] += 6
    half = rng.uniform(0.7, 2.4, mid.shape)
    return dict(
        model_scope="原模型内变参",
        window=1,
        weight_value=0.37,
        paper_difference="每矿须选一个全期生产方案。每批分粒度产品可在当期或下一期发往两港，第一港有两个可选产品，第二港有一个。两个独立化验指标、吨位和各港逐期吞吐能力共同约束分配。目标保留逐期计入方案价值的原式。",
    ), dict(
        tons=volume,
        assay=assay,
        value=price,
        port=np.array([0, 0, 1], dtype="i4"),
        cap=cap,
        lo=mid - half,
        hi=mid + half,
        penalty=np.array([1.0, 1.6]),
    )


def structure(d, a):
    v = a["tons"]
    q = a["assay"]
    p = a["value"]
    n = len(p)
    richest = v[np.arange(n), p.argmax(axis=1)]
    direct = np.zeros(v.shape, dtype=bool)
    for b in range(len(a["port"])):
        for delay in (0, 1):
            origin = slice(None, -1) if delay else slice(None)
            quality = q[:, :, :, origin, :]
            direct[:, :, :, origin] |= np.all(
                (quality >= a["lo"][b, :, delay:]) & (quality <= a["hi"][b, :, delay:]), axis=-1
            )
    return dict(
        highest_value_plans_jointly_infeasible=bool(richest.sum() > a["cap"].sum()),
        feasible_lower_throughput=bool(np.all(v[:, 0].sum(axis=(0, 1)) < a["cap"].sum(axis=0))),
        overlapping_shipping_windows=bool(v.shape[-1] >= 2),
        distinct_production_histories=bool(np.unique(v.reshape(n, -1), axis=0).shape[0] == n),
        competing_product_specs=bool(np.any(a["lo"][0] > a["hi"][1])),
        actual_blending_required_for_zero_penalty=bool(
            np.any(np.all(np.any(~direct, axis=(2, 3)), axis=1))
        ),
    )


PROBLEM = "P0215"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "40002"}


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
