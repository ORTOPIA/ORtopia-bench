#!/usr/bin/env python3
"""P0415 · 行驶速度随时间变化时的取送路线选择

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    r = 4 if smoke else 67 if medium else 660
    H = 100.0
    depot = np.array([0.48, 0.5])
    xy = rng.uniform(0.0, 1.0, (2 * r, 2))
    early = rng.uniform(0, 43, r)
    lo = np.r_[early, early + rng.uniform(4, 23, r)]
    hi = np.r_[early + rng.uniform(19, 47, r), np.minimum(H - 2, lo[r:] + rng.uniform(24, 50, r))]
    times = np.linspace(0.0, H, 8)
    speed = np.array([1.2, 0.69, 1.55, 0.88, 1.41, 0.75, 1.19]) * rng.uniform(0.92, 1.08, 7)
    return dict(
        requests=r,
        vehicles=2 if smoke else 5 if medium else 36,
        capacity=7,
        horizon=H,
        time_cost=0.36,
        vehicle_cost=2.3,
        scope="One independent seven-zone speed scenario of the archived Fix,Prof formulation with free waiting, paired requests, optional admission, and paid depot returns.",
    ), dict(
        xy=xy,
        depot=depot,
        lower=lo,
        upper=hi,
        service=rng.uniform(0.35, 1.25, 2 * r),
        demand=rng.integers(2, 7, r),
        profit=rng.uniform(4.0, 24.0, r),
        breaks=times,
        speed=speed,
    )


def integral(a, t):
    br = a["breaks"]
    v = a["speed"]
    idx = np.clip(np.searchsorted(br, t, side="right") - 1, 0, len(v) - 1)
    return np.r_[0, np.cumsum(np.diff(br) * v)][idx] + (t - br[idx]) * v[idx]


def arcs(d, a):
    r = d["requests"]
    n = 2 * r
    xy = a["xy"]
    dist = 16 * np.linalg.norm(xy[:, None] - xy[None, :], axis=2)
    available = (
        integral(a, a["upper"])[None, :] >= integral(a, a["lower"] + a["service"])[:, None] + dist
    )
    np.fill_diagonal(available, False)
    available[np.arange(r) + r, np.arange(r)] = False
    i, j = np.nonzero(available)
    return i.astype(np.int32), j.astype(np.int32), dist[i, j]


def inverse(a, val):
    br = a["breaks"]
    v = a["speed"]
    meter = np.r_[0, np.cumsum(np.diff(br) * v)]
    idx = np.clip(np.searchsorted(meter, val, side="right") - 1, 0, len(v) - 1)
    return br[idx] + (val - meter[idx]) / v[idx]


def structure(d, a):
    r = d["requests"]
    i, j, length = arcs(d, a)
    # Verify the existence of real three-request tours, including the
    # depot and paired visits. The search is only an input test and no
    # customer ordering is recorded in the generated instance.
    size = min(r, 16)
    u, v, w = np.indices((size, size, size))
    keep = (u != v) & (v != w) & (u != w)
    p, q, k = u[keep], v[keep], w[keep]
    # Sequential and interleaved pickup/delivery patterns.
    seq = np.vstack(
        (
            np.column_stack((p, p + r, q, q + r, k, k + r)),
            np.column_stack((p, q, p + r, q + r, k, k + r)),
            np.column_stack((p, q, p + r, k, q + r, k + r)),
        )
    )
    loads = np.cumsum(np.r_[a["demand"], -a["demand"]][seq], axis=1)
    possible = np.max(loads, axis=1) <= d["capacity"]
    prev = a["depot"]
    leave = np.zeros(len(seq))
    for visit in seq.T:
        dest = a["xy"][visit]
        arrive = inverse(a, integral(a, leave) + 16 * np.linalg.norm(prev - dest, axis=1))
        start = np.maximum(a["lower"][visit], arrive)
        possible &= start <= a["upper"][visit]
        prev, leave = dest, start + a["service"][visit]
    possible &= integral(a, leave) + 16 * np.linalg.norm(prev - a["depot"], axis=1) <= integral(
        a, d["horizon"]
    )
    return dict(
        three_request_tours=bool(possible.any()),
        distinct_requests=bool(len(np.unique(a["xy"], axis=0)) == 2 * r),
        positive_fifo_speeds=bool(len(a["speed"]) == 7 and min(a["speed"]) > 0),
        prices_and_speed_periods_vary=bool(np.ptp(a["profit"]) > 2 and np.ptp(a["speed"]) > 0.5),
        flexible_time_windows=bool(min(a["upper"] - a["lower"]) > 1 and np.ptp(a["lower"]) > 5),
        load_competition=bool(max(a["demand"]) <= d["capacity"] and sum(a["demand"]) > d["capacity"]),
        many_feasible_next_stops=bool(len(i) > 2 * r and max(np.bincount(i, minlength=2 * r)) >= 3),
    )


PROBLEM = "P0415"
EXTENSION = False
SCOPE = "One independent seven-zone speed scenario of the archived Fix,Prof formulation with free waiting, paired requests, optional admission, and paid depot returns."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1000002"}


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
