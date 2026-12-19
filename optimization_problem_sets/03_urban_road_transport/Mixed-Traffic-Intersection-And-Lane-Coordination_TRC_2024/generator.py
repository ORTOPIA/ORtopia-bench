#!/usr/bin/env python3
"""P0190 · 混合交通交叉口的信号与到达车道安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

MAX_THETA = 288

MIN_THETA = 80

PHASES = np.array([[0, 1], [4, 5], [2, 3], [6, 7]])

TICK = 8


def _draw(rng, smoke, medium=False):
    scenarios, n = (2, 6) if smoke else (256, 16) if medium else (16384, 16)
    groups = scenarios * len(PHASES)
    # Use distinct ordered gaps and home-lane patterns at each approach.
    distance = np.cumsum(rng.integers(5, 18, size=(groups, n), dtype="i2"), axis=1, dtype="i2")
    home = (np.argsort(rng.random((groups, n)), axis=1) < n // 2).astype("i1")
    cav = rng.random((groups, n)) < 0.79
    headway = rng.integers(14, 23, size=groups, dtype="i2")
    desc = dict(
        model="NEMA signal and approach-lane scheduling under traffic forecast uncertainty",
        scope="Substantive extension of the deterministic high-level problem (1)-(50). Every forecast uses the original four-approach signal and lane equations. The eight continuous phase durations must agree across forecasts; lane and stop-line arrival decisions use the observed traffic. The objective is the uniform expected sum of vehicular delays and lane changes.",
        scenarios=scenarios,
        approaches=len(PHASES),
        vehicles_per_approach=n,
        ticks_per_second=TICK,
        speed_metres_per_second=8,
        min_duration_ticks=MIN_THETA,
        max_duration_ticks=MAX_THETA,
        lost_time_ticks=8,
        clearance_metres=8,
        phase_for_lane=(PHASES + 1).tolist(),
        phase_equations="Eight-phase NEMA two-ring barriers. Green phases 1 and 5 at time zero; elapsed green is zero. One movement per receiving gap.",
        movement="All recorded vehicles travel at the passing and limit speed. OVs keep lane. CAVs may keep lane or enter an adjacent lane satisfying nearest-front and nearest-rear safety. Both lanes continue along the route. No mandatory change or no-change zone is assumed in this instance.",
    )
    return desc, dict(distance=distance, home=home, cav=cav, headway=headway)


def geometry(d, a):
    dist = a["distance"]
    home = a["home"]
    rows, n = dist.shape
    movable = a["cav"].copy()
    labels = np.empty_like(home, dtype="i2")
    # A gap is identified by receiving lane and number of receiving cars ahead.
    for origin in (0, 1):
        target = home != origin
        front = np.maximum.accumulate(np.where(target, dist, -30000), axis=1)
        rear = np.minimum.accumulate(np.where(target, dist, 30000)[:, ::-1], axis=1)[:, ::-1]
        select = ~target
        safe = (dist.astype("i4") - front >= d["clearance_metres"]) & (
            rear.astype("i4") - dist >= d["clearance_metres"]
        )
        movable[select] &= safe[select]
        gaps = origin * (n + 1) + np.cumsum(target, axis=1)
        labels[select] = gaps[select]
    return movable, labels


def structure(d, a):
    movable, _ = geometry(d, a)
    g = d["approaches"]
    patterns = a["distance"].reshape(d["scenarios"], g, -1)
    lane = a["home"]
    return dict(
        heterogeneous_traffic=bool(d["scenarios"] > 1 and np.any(patterns[0] != patterns[1])),
        distinct_arrivals=bool(np.all(np.diff(a["distance"], axis=1) > 0)),
        lane_decisions_in_both_directions=bool(
            np.any(movable & (lane == 0)) and np.any(movable & (lane == 1))
        ),
        multiple_approaches_with_maneuvers=bool(
            np.count_nonzero(movable.reshape(d["scenarios"], g, -1).any(axis=(0, 2))) >= 2
        ),
        non_autonomous_traffic=bool(np.any(~a["cav"])),
        variable_phase_allocation=bool(
            d["min_duration_ticks"] < d["max_duration_ticks"]
            and np.unique(d["phase_for_lane"]).size == 2 * g
        ),
    )


PROBLEM = "P0190"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Substantive extension of the deterministic high-level problem (1)-(50). Every forecast uses the original four-approach signal and lane equations. The eight continuous phase durations must agree across forecasts; lane and stop-line arrival decisions use the observed traffic. The objective is the uniform expected sum of vehicular delays and lane changes.\n将确定性的信号与车道高层决策扩为多预测情景。八项相位时长必须事前统一，车道及到线决策可随观测变化。"
RETIRED_OPTIONS = {"--size": "500002"}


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
