#!/usr/bin/env python3
"""P0532 · Distorted-Optimal-Transport

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 4 if smoke else 96 if medium else 1003

    # Integer endpoints preserve exact distinct sum levels and bin masses.
    def partition(total):
        size = rng.uniform(0.5, 1.5, n)
        exact = total * size / size.sum()
        widths = np.floor(exact).astype("i8")
        residual = total - widths.sum()
        widths[np.argsort(widths - exact)[:residual]] += 1
        return widths

    return dict(
        model_scope="论文连续模型的不等宽有限离散化",
        paper_difference="保留两个标准均匀边际、加性成本和原逆 S 形扭曲函数。以不等宽区间的中点和区间长度离散均匀边际，允许全部分数耦合。主容器报告有限模型的目标和界，目标单位为原值的一千万分之一。原连续最优值与离散最优值的误差至多为两侧最大区间半宽之和。",
        mass_scale=1000,
        objective_scale=10000000,
    ), dict(left=partition(100003), right=partition(100019))


def levels(a):
    l, r = a["left"], a["right"]
    nx, ny = l.sum(), r.sum()
    sums = (2 * np.cumsum(l) - l)[:, None] * ny + (2 * np.cumsum(r) - r) * nx
    unique, inv = np.unique(sums, return_inverse=True)
    return unique / (2.0 * nx * ny), inv.ravel()


def structure(d, a):
    x, y = a["left"], a["right"]
    z, _ = levels(a)
    return dict(
        unequal_bin_widths=bool(np.ptp(x) > 0 and np.ptp(y) > 0),
        positive_masses=bool(x.min() > 0 and y.min() > 0),
        fractional_assignments_required=bool(
            not np.any((x * y.sum())[:, None] == (y * x.sum())[None, :])
        ),
        diverse_sum_thresholds=bool(len(z) > 0.96 * len(x) * len(y)),
        both_distortion_branches=bool(z[0] < 1 < z[-1]),
    )


PROBLEM = "P0532"
EXTENSION = False
SCOPE = "论文连续模型的不等宽有限离散化"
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
