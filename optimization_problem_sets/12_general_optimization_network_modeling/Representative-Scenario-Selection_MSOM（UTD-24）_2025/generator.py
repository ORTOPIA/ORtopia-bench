#!/usr/bin/env python3
"""P0427 · 用共享代表场景拟合分组观测

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, k, g, count = (12, 3, 2, 3) if smoke else (10007, 4, 8, 4) if medium else (1_000_003, 4, 17, 5)
    groups = rng.permutation(np.arange(n) % g).astype("i4")
    mix = rng.normal(size=(k, k)) * 0.19 + np.eye(k)
    obs = rng.normal(size=(n, k)) @ mix + rng.uniform(0.2, 2.0, (g, k))[groups]
    return dict(
        model_scope="原模型内变参",
        representatives=count,
        paper_difference="使用多维连续观测、多组分布和多个待估代表点。保留全部连续指派权重、非负代表点和组内概率。",
    ), dict(observations=obs, groups=groups)


def structure(d, a):
    v = a["observations"]
    return dict(
        multidimensional=bool(np.linalg.matrix_rank(np.cov(v.T)) == v.shape[1] and v.shape[1] >= 3),
        multiple_representatives=d["representatives"] >= 3,
        distinct_observations=bool(len(np.unique(v[:, 0])) == len(v)),
    )


PROBLEM = "P0427"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "502000"}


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
