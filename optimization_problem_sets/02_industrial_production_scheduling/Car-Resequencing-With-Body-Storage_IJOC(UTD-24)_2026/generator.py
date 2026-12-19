#!/usr/bin/env python3
"""P0020 · 涂装车身存储中的生产排序、车道分配与总装衔接

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n,b,m,w = (10,2,3,5) if small else (90,4,6,10) if medium else (720,5,7,15)
    distinct=int(.8*n)
    ids = rng.permutation(np.r_[np.arange(distinct),rng.integers(distinct,size=n-distinct)])
    body = rng.choice(b,distinct,p=np.linspace(2,1,b)/np.linspace(2,1,b).sum())[ids]
    color = rng.choice(m,distinct,p=np.linspace(1,3,m)/np.linspace(1,3,m).sum())[ids]
    signatures = rng.choice(np.arange(1,2**(w-1)-1),size=distinct,replace=False)[ids]
    requirements = np.c_[body==0,(signatures[:,None]>>np.arange(w-1))&1].astype("i1")
    return dict(
        cars=n,
        bodies=b,
        colors=m,
        lanes=3 if small else 4 if medium else 6,
        options=w,
        lane_capacity=1 if small else 2 if medium else 5,
        paint_limit=2 if small else 2 if medium else 4,
        weights=[5, 3, 4],
        model_scope="Guo et al. Supplement 1, complete painted-body-storage model (CF).",
        paper_difference="Demand expanded into per-car IDs with repeated configurations, a body-specific option and independently sampled other options and paint colours. Both sequences, the lane assignments and the timed releases are optimized. Ranked output positions encode FIFO, and matching unique car IDs encodes the upstream/downstream product exactly.",
    ), dict(body=body, color=color, requirements=requirements)


def structure(d, a):
    n = d["cars"]
    req = a["requirements"]
    count = np.bincount(a["color"], minlength=d["colors"])
    checks = dict(
        repeated_configurations=1<len(np.unique(req,axis=0))<n,
        colors_unbalanced=bool(np.ptp(count)>1),
        multiple_bodies=len(np.unique(a["body"]))==d["bodies"],
        multiple_paint_colors=np.all(count > 0).item(),
        paint_limit_can_bind=bool(count.max() > d["paint_limit"]),
        paint_sequence_exists=bool(count.max() <= d["paint_limit"] * (n - count.max() + 1)),
        shared_buffer=bool(d["lanes"] > 1 and 0 < d["lane_capacity"] * d["lanes"] < n),
        body_specific_option=bool(np.array_equal(req[:, 0], a["body"] == 0)),
    )
    if n > 10:
        # A car can advance by at most total lane capacity in downstream rank.
        # All prefix option counts therefore differ from the corresponding
        # upstream counts by at most that capacity. A complete contiguous block
        # of body 0 cannot then keep assembly use within 1/2 of its ideal rate.
        first = int(req[:, 0].sum())
        cap = d["lanes"] * d["lane_capacity"]
        checks["body_minimum_incompatible_with_option_prefix_lower_bound"] = bool(
            first * (1 - first / n) > 2 * cap + 1
        )
    return checks


PROBLEM = "P0020"
EXTENSION = False
SCOPE = "Guo et al. Supplement 1, complete painted-body-storage model (CF)."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--car-wave": None, "--size": "1008"}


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
