#!/usr/bin/env python3
"""P0087 · 考虑手术时长不确定性的手术室与麻醉师安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import combinations
import numpy as np


def _surgery181_generate(rng, small, medium=False):
    count, resources, samples = (4, 3, 6) if small else (20, 10, 214) if medium else (20, 10, 28001)
    cohort = rng.permutation(np.arange(count) % resources)
    staff = np.column_stack((cohort, (cohort + 1) % resources))
    neighbor = np.where(np.arange(count) % 2, 1, -1)
    room = np.column_stack((cohort, (cohort + neighbor) % resources))
    staff = rng.permutation(resources)[staff]
    room = rng.permutation(resources)[room]
    call = np.zeros(resources, dtype=bool)
    call[[2] if small else [2, 6, 9]] = True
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
    return (
        desc,
        dict(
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
        ),
    )


def _draw(rng, small, medium=False):
    d, a = _surgery181_generate(rng, small, medium)
    if small:
        a["duration"] = a["duration"][:, :3].copy()
        for name in ("shift_start", "shift_end", "staff_open", "room_open", "staff_ot", "room_ot"):
            a[name] = a[name][:2].copy()
        a["on_call"] = np.array([False, True])
        a["staff"] = np.array([[0, 1], [1, 0], [0, 1]])
        a["room"] = np.array([[1, 0], [1, 0], [0, 1]])
    a["staff_idle"] = rng.uniform(0.25, 1.35, len(a["on_call"]))
    a["room_idle"] = rng.uniform(0.35, 1.85, len(a["room_open"]))
    a["wait_cost"] = rng.uniform(0.7, 3.8, len(a["staff"]))
    d.update(
        gamma=0.68 if small else 0.88,
        model_scope="原有限样本 CVaR 模型内变参",
        paper_difference="使用合成的随机手术时长、重叠资格、班次，以及逐人、逐房和逐病人的成本。保留共同的计划时刻、分配与排序及跨情景风险成本。按归档原式启用待命人员松弛其加班项。以等价投影消去等待、闲置和资源顺序辅助量。",
    )
    return (d, a)


def conflicts(a):
    staff, room = a["staff"], a["room"]
    return [
        (i, j)
        for i, j in combinations(range(len(staff)), 2)
        if np.intersect1d(staff[i], staff[j]).size or np.intersect1d(room[i], room[j]).size
    ]


def _surgery181_structure(d, a):
    staff, room, duration = (a["staff"], a["room"], a["duration"])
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


def structure(d, a):
    checks = _surgery181_structure(d, a)
    tail_mass = len(a["duration"]) * (1.0 - d["gamma"])
    checks.update(
        multiple_tail_outcomes=bool(1.0 < tail_mass < len(a["duration"]) / 2),
        heterogeneous_wait_and_idle_tradeoffs=bool(
            np.ptp(a["wait_cost"]) > 0
            and np.min(a["room_idle"]) > 0
            and (np.min(a["staff_idle"]) > 0)
            and (np.ptp(a["staff_idle"]) > 0)
        ),
        planned_starts_have_slack=bool(np.max(a["shift_start"]) < d["room_end"]),
    )
    return checks


PROBLEM = "P0087"
EXTENSION = False
SCOPE = "原有限样本 CVaR 模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--morning-observations": None, "--size": "500002"}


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
