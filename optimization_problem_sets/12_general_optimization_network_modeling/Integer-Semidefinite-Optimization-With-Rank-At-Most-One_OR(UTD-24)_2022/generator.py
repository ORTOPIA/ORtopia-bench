#!/usr/bin/env python3
"""P0543 · Integer-Semidefinite-Optimization-With-Rank-At-Most-One

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, g = (12, 2) if smoke else (128, 8) if medium else (1440, 24)
    left, right = np.triu_indices(n, k=1)
    partitions = np.column_stack([rng.permutation(np.arange(n) % g) for _ in range(2)]).astype("i2")
    coefficient = rng.uniform(-1, 1, len(left))
    coefficient += 0.17 * (partitions[left, 0] == partitions[right, 0]) - 0.13 * (
        partitions[left, 1] == partitions[right, 1]
    )
    return dict(
        model_scope="原模型内变参",
        order=n,
        paper_difference="去掉单位对角，固定总迹和两组重叠平衡测量。可行解允许非单位对角，保留所有交叉成本。",
        measurement="trace(X)=trace_target; sum(X_ij over i,j in each group)=0 for both partitions. C_ij=C_ji=bond_ij/2; C_ii=0.",
        trace_target=n,
    ), dict(group=partitions, bond=coefficient)


def structure(d, a):
    n = d["order"]
    left, right = np.triu_indices(n, k=1)
    desired = -np.sign(a["bond"])
    base = np.r_[1, desired[: n - 1]]
    other = left > 0
    return dict(
        full_pairwise_costs=bool(len(a["bond"]) == n * (n - 1) // 2 and np.all(a["bond"] != 0)),
        conflicting_pairwise_optima=bool(
            np.any(base[left[other]] * base[right[other]] != desired[other])
        ),
        group_measurements_span_many_vertices=bool(
            all(np.min(np.bincount(v)) >= 4 for v in a["group"].T)
        ),
        balanced_overlapping_groups=bool(
            all(np.all(np.bincount(v) % 2 == 0) for v in a["group"].T)
            and len(np.unique(a["group"], axis=0)) > len(np.unique(a["group"][:, 0]))
        ),
    )


PROBLEM = "P0543"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {}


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
