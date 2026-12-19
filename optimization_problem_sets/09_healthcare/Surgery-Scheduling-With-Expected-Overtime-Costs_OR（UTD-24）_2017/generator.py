#!/usr/bin/env python3
"""P0181 · 手术、麻醉师与手术室联合排程

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import combinations
import numpy as np


def _draw(rng, small, medium=False):
    count, resources, samples = (6, 4, 9) if small else (20, 10, 321) if medium else (48, 18, 12001)
    cohort = rng.permutation(np.arange(count) % resources)
    staff = np.column_stack((cohort, (cohort + 1) % resources))
    neighbor = np.where(np.arange(count) % 2, 1, -1)
    room = np.column_stack((cohort, (cohort + neighbor) % resources))
    def eligibility():
        x=np.empty((count,3),dtype=int)
        for j in range(count):
            x[j,0]=cohort[j]
            other=np.delete(np.arange(resources),cohort[j])
            x[j,1:]=rng.choice(other,2,replace=False)
        return x
    staff,room=eligibility(),eligibility()
    call = np.zeros(resources, dtype=bool)
    call[[2] if small else [2, 6, 9]] = True
    # Common operating-day workload and independent surgery-specific variation.
    shock = rng.uniform(0.88, 1.08, samples)
    peak = rng.choice(samples, max(1, samples // 7), replace=False)
    shock[peak] = rng.uniform(1.55, 1.72, len(peak))
    duration = shock[:, None] * rng.uniform(96, 120, count) * rng.uniform(0.88, 1.12, (samples, count))
    shift_start = rng.uniform(0, 26, resources)
    shift_end = shift_start + rng.uniform(150, 185, resources)
    desc = dict(
        model_scope="原模型内变参",
        room_end=175.0,
        paper_difference="保留原有限样本均值、共同分配排序、房间开启和人员启用；采用合成资格图、班次、成本和时长。按归档原式，启用待命麻醉师会松弛其加班项。消去可还原的排班辅助变量，未加入日程初解。",
    )
    return desc, dict(
        staff=staff,
        room=room,
        on_call=call,
        duration=duration,
        shift_start=shift_start,
        shift_end=shift_end,
        staff_open=rng.uniform(55, 125, resources),
        room_open=rng.uniform(38, 90, resources),
        staff_ot=rng.uniform(1.1, 3.3, resources),
        room_ot=rng.uniform(1.7, 4.5, resources),
    )


def conflicts(a):
    staff, room = a["staff"], a["room"]
    return [
        (i, j)
        for i, j in combinations(range(len(staff)), 2)
        if np.intersect1d(staff[i], staff[j]).size or np.intersect1d(room[i], room[j]).size
    ]


def structure(d, a):
    staff, room, duration = a["staff"], a["room"], a["duration"]
    connected = {0}
    pairs = conflicts(a)
    for _ in range(len(staff)):
        for i, j in pairs:
            if i in connected or j in connected:
                connected.update((i, j))
    return dict(
        multiple_staff_and_room_choices=bool(
            np.all(np.diff(staff, axis=1) != 0) and np.all(np.diff(room, axis=1) != 0)
        ),
        shared_assignment_and_sequence_graph=bool(
            len(connected) == len(staff)
            and np.all(np.bincount(staff.ravel()) >= 2)
            and np.all(np.bincount(room.ravel()) >= 1)
        ),
        regular_and_on_call_choices=bool(np.any(a["on_call"][staff] != a["on_call"][staff][:, :1])),
        every_surgery_has_sample_risk=bool(
            np.linalg.matrix_rank(duration) == len(staff)
            and np.unique(duration[:, 0]).size == len(duration)
        ),
        peak_day_forces_room_overtime=bool(
            duration.sum(axis=1).max() > len(a["room_open"]) * d["room_end"]
        ),
        shifts_and_costs_differ=bool(np.ptp(a["shift_start"]) > 0 and np.ptp(a["room_ot"]) > 0),
    )


PROBLEM = "P0181"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--observed-durations": None, "--size": "1000002"}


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
