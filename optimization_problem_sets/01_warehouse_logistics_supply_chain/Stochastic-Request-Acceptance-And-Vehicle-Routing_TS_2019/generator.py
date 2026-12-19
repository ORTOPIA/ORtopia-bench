#!/usr/bin/env python3
"""P0459 · 单车服务请求接受、路径选择与等待决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    if smoke:
        early = [(2, 0), (0, 2)]
        first_count = 2
        second_count = 3
        radius = 4
        horizon = 14
    else:
        early = [(7, 4), (-5, 6)]
        first_count = 54 if medium else 470
        second_count = 146 if medium else 1120
        radius = 115
        horizon = 306
    pts = np.array(
        [
            (x, y)
            for x in range(-radius, radius + 1)
            for y in range(-radius, radius + 1)
            if (x, y) not in [(0, 0), *early]
        ]
    )
    r = np.sum(abs(pts), axis=1)
    first = rng.choice(np.flatnonzero(r <= (3 if smoke else 138)), first_count, replace=False)
    available = np.setdiff1d(np.arange(len(pts)), first)
    # A realized second call batch consists of two distinct concrete addresses.
    # Both may be accepted; their joint law retains geography and travel tradeoffs.
    if smoke:
        ids = rng.choice(available, 2 * second_count, replace=False)
    else:
        # Later calls shift toward an eastern activity district while a
        # minority are dispersed through the whole city.
        east = available[
            (pts[available, 0] >= 32) & (pts[available, 0] <= 90) & (abs(pts[available, 1]) <= 38)
        ]
        district = rng.choice(east, int(0.82 * 2 * second_count), replace=False)
        other = rng.choice(
            np.setdiff1d(available, district), 2 * second_count - len(district), replace=False
        )
        ids = rng.permutation(np.r_[district, other])
    xy = np.vstack(([(0, 0), *early], pts[first], pts[ids]))
    distance = sum(map(abs, early[0]))
    extra=1 if smoke else 3 if medium else 6
    candidates=np.setdiff1d(available,ids)
    candidates=candidates[r[candidates]<=(3 if smoke else 90)]
    alternatives=2 if smoke else 6 if medium else 12
    late=pts[rng.choice(candidates,size=(extra,alternatives),replace=False)]
    doc = dict(
        first=first_count,
        second=second_count,
        horizon=horizon,
        wait=1,
        early_distance=distance,
        first_release=1,
        second_release=distance + 1,
        scope="First two independent stochastic release epochs with nonuniform finite distributions; two mandatory early stops, one first call and two simultaneous later calls on an integer city grid. Each additional_release row adds one stochastic request drawn independently from additional_xy with normalized additional_weight. Uses the archive's interpretation of waiting and service on departure and tests full route existence. All zero-future-arrival continuations are optimized over every remaining service order.",
    )
    return doc, dict(
        xy=xy,
        additional_xy=late,
        additional_weight=rng.integers(1,10,late.shape[:2]),
        additional_release=distance+1+np.arange(1,extra+1)*(2 if smoke else 10),
        first_weight=rng.integers(1, 10, first_count),
        second_weight=rng.integers(1, 10, second_count),
    )


def structure(d, a):
    # Each short first call can be accepted at either early stop. Waiting
    # there or serving it and moving to the other stop gives four distinct
    # post-decision states, each with a feasible rejection for every late call.
    r = np.abs(a["xy"][3 : 3 + d["first"]]).sum(axis=1)
    short = np.count_nonzero(4 * d["early_distance"] + 2 * r + d["wait"] <= d["horizon"])
    return dict(
        continuation_scale=d["first"] < 470 or 4 * short * d["second"] > 1_000_000,
        distinct_addresses=len(np.unique(a["xy"], axis=0)) == len(a["xy"]),
        city_grid=int(np.linalg.matrix_rank(a["xy"])) == 2,
        real_release_epochs=d["early_distance"] >= 2,
        competing_late_calls=d["second"] >= 2,
        positive_joint_probability=bool(
            np.all(a["first_weight"] > 0) and np.all(a["second_weight"] > 0)
        ),
    )


PROBLEM = "P0459"
EXTENSION = False
SCOPE = "First two independent stochastic release epochs with nonuniform finite distributions; two mandatory early stops, one first call and two simultaneous later calls on an integer city grid. Each additional_release row adds one stochastic request drawn independently from additional_xy with normalized additional_weight. Uses the archive's interpretation of waiting and service on departure and tests full route existence. All zero-future-arrival continuations are optimized over every remaining service order."
DIFFERENCE = "取两个随机释放时点；到单后判断实际后续服务顺序及路线能否完成。"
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
