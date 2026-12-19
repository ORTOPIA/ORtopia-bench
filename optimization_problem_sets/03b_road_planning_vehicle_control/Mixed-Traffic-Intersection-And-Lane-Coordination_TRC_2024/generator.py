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
    limit, passing, accel, decel = 13.,8.,2.5,3.
    v = rng.uniform(5.5,12.,distance.shape)
    cav[:3,0] = [True,False,False]
    v[:3,0] = [7.,6.,10.]
    da=(limit**2-v**2)/(2*accel)
    dd=(limit**2-passing**2)/(2*decel)
    # Equations (42)-(45) use seconds, while the signal clock uses ticks.
    long=distance>=da+dd
    cruise=(distance-da-dd)/limit+(limit-v)/accel+(limit-passing)/decel
    near=distance/np.where(cav,8.,np.maximum(7.5,v))
    earliest=np.where(long,cruise,near)*TICK
    desc = dict(
        model="NEMA signal and approach-lane scheduling under traffic forecast uncertainty",
        scope="Substantive extension of the deterministic high-level problem (1)-(50). Every forecast uses the original four-approach signal and lane equations. The eight continuous phase durations must agree across forecasts; lane and stop-line arrival decisions use the observed traffic. The objective is the uniform expected sum of vehicular delays and lane changes.",
        scenarios=scenarios,
        approaches=len(PHASES),
        vehicles_per_approach=n,
        ticks_per_second=TICK,
        speed_metres_per_second=limit,
        passing_speed=passing, acceleration=accel, deceleration=decel,
        average_CAV_speed=8., average_OV_speed=7.5,
        earliest_time_field="earliest_arrival_ticks",
        min_duration_ticks=MIN_THETA,
        max_duration_ticks=MAX_THETA,
        lost_time_ticks=8,
        clearance_metres=5.,
        safety_headway_seconds=.55,
        lane_change_speed=6.,
        phase_for_lane=(PHASES + 1).tolist(),
        phase_equations="Eight-phase NEMA two-ring barriers. Green phases 1 and 5 at time zero; elapsed green is zero. One movement per receiving gap.",
        movement="Per-car speed and kinematic bounds use equations (42)-(45). OVs keep lane. CAVs may keep lane or enter an adjacent lane satisfying nearest-front and nearest-rear safety. Both lanes continue along the route. No mandatory change or no-change zone is assumed in this instance.",
    )
    return desc, dict(distance=distance, home=home, cav=cav, headway=headway,
                      speed=v,acceleration_distance=da,deceleration_distance=np.full_like(v,dd),
                      earliest_arrival_ticks=earliest)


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
        # Only existing neighbors enter (17)-(21). The sentinel distances
        # dominate any finite stopping requirement for a missing neighbor.
        rank = np.arange(n,dtype="i2")
        fi = np.maximum.accumulate(np.where(target,rank,-1),axis=1)
        ri = np.minimum.accumulate(np.where(target,rank,n)[:,::-1],axis=1)[:,::-1]
        speed = a["speed"]
        vf = np.take_along_axis(speed,np.maximum(fi,0),axis=1)
        vr = np.take_along_axis(speed,np.minimum(ri,n-1),axis=1)
        dr = d["clearance_metres"]
        desired = dr+d["safety_headway_seconds"]*speed
        f_need = np.maximum(desired,dr+(speed**2-vf**2)/(2*d["deceleration"]))
        r_need = np.maximum(desired,dr+(vr**2-speed**2)/(2*d["deceleration"]))
        safe = ((speed>=d["lane_change_speed"])
                & (dist.astype("i4")-front>=f_need)
                & (rear.astype("i4")-dist>=r_need))
        movable[select] &= safe[select]
        gaps = origin * (n + 1) + np.cumsum(target, axis=1)
        labels[select] = gaps[select]
    return movable, labels


def structure(d, a):
    movable, _ = geometry(d, a)
    short = a["distance"] < a["acceleration_distance"]+a["deceleration_distance"]
    g = d["approaches"]
    patterns = a["distance"].reshape(d["scenarios"], g, -1)
    lane = a["home"]
    return dict(
        short_and_long_arrivals=bool(short.any() and (~short).any()),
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
