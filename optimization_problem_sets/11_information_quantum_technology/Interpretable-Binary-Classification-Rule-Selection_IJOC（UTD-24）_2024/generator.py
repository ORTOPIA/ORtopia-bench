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
    missing = np.empty((n, width), dtype="i2")
    for offset in range(0, n, 5000):
        h = min(5000, n - offset)
        sample = rng.random((h, f))
        missing[offset : offset + h] = np.sort(
            np.argpartition(sample, width - 1, axis=1)[:, :width], axis=1
        )
    influence = rng.normal(size=f)
    scores = influence[missing].sum(axis=1) / np.sqrt(width) + rng.normal(0, 0.8, n)
    label = (scores > np.median(scores)).astype("i1")
    pairs = max(1, n // 95)
    missing[-pairs:] = missing[:pairs]
    label[-pairs:] = 1 - label[:pairs]
    weight = rng.uniform(0.18, 2.8, n)
    return dict(
        model_scope="原模型内变参",
        features=f,
        clauses=k,
        max_width=3 if smoke else 6,
        conflicting_pairs=pairs,
        paper_difference="保留带权 DNF 分类和每条合取规则的长度限制。重叠类别中存在少量同特征异标签的正权记录，不能再用零误分类证书。",
    ), dict(missing=missing, label=label, weight=weight)


def structure(d, a):
    m = a["missing"]
    p = d["conflicting_pairs"]
    return dict(
        unavoidable_weighted_classification_errors=bool(
            np.array_equal(m[:p], m[-p:])
            and np.all(a["label"][:p] != a["label"][-p:])
            and np.min(a["weight"]) > 0
        ),
        diverse_nonpaired_observations=bool(np.unique(m[:-p], axis=0).shape[0] > 0.82 * (len(m) - p)),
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
