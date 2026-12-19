#!/usr/bin/env python3
"""P0099 · 从有无特征中选择简短分类规则

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, f, k, width = (52, 11, 3, 4) if smoke else (1850, 23, 4, 5) if medium else (150_013, 67, 7, 9)
    # Every observation has a random set of missing features. Index order has
    # no implication for the prediction rule or the solve.
    count=rng.integers(width-2,width+3,n)
    width+=2
    missing = np.empty((n, width), dtype="i2")
    for offset in range(0, n, 5000):
        h = min(5000, n - offset)
        sample = rng.random((h, f))
        missing[offset : offset + h] = np.sort(
            np.argpartition(sample, width - 1, axis=1)[:, :width], axis=1
        )
    # Sample a uniformly random subset of the requested cardinality.
    missing=rng.permuted(missing,axis=1)
    missing[np.arange(width)>=count[:,None]]=-1
    missing=np.sort(missing[:,::-1],axis=1)[:,::-1].copy()
    influence = rng.normal(size=f)
    scores = np.where(missing>=0,influence[missing],0.).sum(axis=1) / np.sqrt(count) + rng.normal(0, 0.8, n)
    label = (scores > np.median(scores)).astype("i1")
    weight = rng.uniform(0.18, 2.8, n)
    return dict(
        model_scope="原模型内变参",
        features=f,
        clauses=k,
        max_width=3 if smoke else 6,
        paper_difference="保留带权 DNF 分类和每条合取规则的长度限制。缺失数量逐行变化，前 missing_count 列为有效索引，负值为补齐。带噪评分生成标签，未预设冲突。",
    ), dict(missing=missing, missing_count=count, label=label, weight=weight)


def structure(d, a):
    m = a["missing"]
    return dict(
        variable_missing_count=bool(np.ptp(a["missing_count"])>1),
        two_classes=bool(np.ptp(a["label"])>0 and np.min(a["weight"])>0),
        diverse_observations=bool(np.unique(m,axis=0).shape[0]>.82*len(m)),
        multiple_clauses_and_feature_choices=bool(
            d["clauses"] >= 3 and d["features"] > 2 * d["max_width"]
        ),
    )


PROBLEM = "P0099"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "96", "--features": "1000005"}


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
