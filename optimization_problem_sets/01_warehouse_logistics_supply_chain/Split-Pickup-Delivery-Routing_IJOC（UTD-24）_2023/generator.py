#!/usr/bin/env python3
"""P0051 · 单种货物可分批取送的车辆行驶安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    m, k, Q, T = (4, 2, 10, 65.0) if smoke else (76, 3, 24, 157.0) if medium else (508, 4, 24, 215.0)
    n = m + 2
    half = m // 2
    xy = rng.uniform(0.0, 1.0, (n, 2))
    xy[0] = [0.46, 0.52]
    xy[-1] = [0.475, 0.50]
    p = rng.integers(3, 7 if smoke else 17, half)
    p[:: (half if smoke else 23)] = rng.integers(Q + 1, Q + 4, size=len(p[:: (half if smoke else 23)]))
    # Independent volumes on the delivery side with exactly balanced total commodity.
    weights = rng.uniform(0.6, 1.5, half)
    target = weights / weights.sum() * (p.sum() - 2 * half)
    v = 2 + np.floor(target).astype(int)
    order = np.argsort(-(target - np.floor(target)))
    v[order[: int(p.sum() - v.sum())]] += 1
    q = np.r_[0, p, -v, 0]
    return dict(
        customers=m,
        vehicles=k,
        capacity=Q,
        route_duration=T,
        scope="EC.2 closed directed network including both depot copies; all customer-subset inequalities represented exactly by an oriented forest.",
    ), dict(xy=xy, quantity=q)


def arc_metrics(xy, i, j):
    delta = xy[j] - xy[i]
    dist = np.sqrt((delta * delta).sum(axis=-1))
    cost = 9.2 * dist + 2.3 * np.abs(delta[..., 0]) + 1.7 * np.maximum(delta[..., 1], 0) + 0.12
    time = 8.8 * dist + 3.6 * np.abs(delta[..., 1]) + 2.0 * np.maximum(delta[..., 0], 0) + 0.24
    return cost, time


def structure(d, a):
    q = a["quantity"]
    m = d["customers"]
    n = m + 2
    return dict(
        distinct_locations=bool(len(np.unique(a["xy"], axis=0)) == n),
        positive_and_negative_service=bool(
            np.all(q[1 : 1 + m // 2] > 0) and np.all(q[1 + m // 2 : -1] < 0) and q.sum() == 0
        ),
        parcel_split_required=bool(
            np.max(abs(q)) > d["capacity"] and np.max(abs(q)) < d["capacity"] * d["vehicles"]
        ),
        multi_stop_routes_possible=bool(
            d["route_duration"] > 4 * max(arc_metrics(a["xy"], 0, np.arange(1, n))[1])
        ),
        variable_node_demands=bool(np.ptp(abs(q[1:-1])) > 3),
        finite_directed_arc_times=bool(
            np.all(np.isfinite(a["xy"])) and np.isfinite(d["route_duration"]) and d["route_duration"] > 0
        ),
    )


PROBLEM = "P0051"
EXTENSION = False
SCOPE = "EC.2 closed directed network including both depot copies; all customer-subset inequalities represented exactly by an oriented forest."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--vehicles": "17003"}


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
