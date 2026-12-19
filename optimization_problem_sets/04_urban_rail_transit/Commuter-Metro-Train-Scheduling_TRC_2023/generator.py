#!/usr/bin/env python3
"""P0154 · 市郊铁路与地铁的列车时刻和速度安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    sizes = (4, 3) if smoke else (32, 31) if medium else (158, 157)
    N = sum(sizes)
    S = 4 if smoke else 17
    direction = np.repeat(np.arange(2), sizes)
    kind = np.zeros(N, dtype="i1")
    for g, count in enumerate(sizes):
        interval = np.flatnonzero(direction == g)
        kind[rng.choice(interval, max(1, round(0.41 * count)), False)] = 1
    length = rng.integers(390, 720, S)
    road = rng.uniform(10.2, 14.5, S)
    train = rng.uniform(0.85, 1.16, N)
    extra = rng.integers(-4, 5, (N, S))
    run = np.maximum(34, np.rint(length[None, :] / (train[:, None] * road)).astype(int) + extra)
    # Endpoint sections include the departure from rest and final braking time.
    run[:, 0] += 14
    run[:, -1] += 14
    move = np.array([s % 4 in (0, 1) for s in range(S)])
    speed = rng.uniform(19.7, 24.5, S).round(5)
    d = dict(
        hmin=23,
        hmax=460 if not smoke else 290,
        clearance=3,
        max_accel=1.10,
        max_brake=1.22,
        emergency=1.65,
        model_scope="论文式(1)–(34)、官方附录 C 的城轨时刻与三阶段连续速度模型",
        paper_difference="各列车使用论文索引 n[k,s] 的独立规定运行时间，保留两个方向的独立轨道、两类列车后继规则及定、移动闭塞。前后速度连续，整数秒切换与连续速度乘积用二元位精确线性化。附录六组安全式由始终激活的加速—制动指标对精确统辖。",
    )
    return d, dict(
        direction=direction,
        through=kind,
        runtime=run.astype("i4"),
        length=length.astype("i4"),
        moving=move,
        limit=speed,
    )


def conflicts(a):
    m = a["moving"]
    return [(s, s if m[s] else s + 1) for s in range(len(m)) if m[s] or s + 1 < len(m) and not m[s + 1]]


def structure(d, a):
    N, S = a["runtime"].shape
    groups = np.unique(a["direction"])
    run = a["runtime"]
    lo = a["length"][None, :] / run
    # With both endpoints at rest, the best triangular speed profile (even
    # without a cruise limit) travels at most this distance in the permitted time.
    rest = run**2 / (2 * (1 / d["max_accel"] + 1 / d["max_brake"]))
    return dict(
        heterogeneous_prescribed_train_running_times=bool(
            np.max(np.ptp(run, axis=0)) > 4 and len(np.unique(run, axis=0)) == N
        ),
        both_block_types=bool(a["moving"].any() and (~a["moving"]).any()),
        linked_nonzero_section_speeds=bool(np.any(rest < a["length"])),
        origin_order_and_type_choice=all(
            0 < a["through"][a["direction"] == i].sum() < (a["direction"] == i).sum() for i in groups
        ),
        varying_safety_and_distance=bool(np.ptp(lo) > 1 and np.ptp(a["length"]) > 1),
        moving_and_successive_fixed_conflict_tuples=any(x != y for x, y in conflicts(a))
        and any(x == y for x, y in conflicts(a)),
    )


PROBLEM = "P0154"
EXTENSION = False
SCOPE = "论文式(1)–(34)、官方附录 C 的城轨时刻与三阶段连续速度模型"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--transit-calendar": None, "--size": "27804"}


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
