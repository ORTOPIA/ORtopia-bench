#!/usr/bin/env python3
"""P0477 · 信号控制干道上的预测节能驾驶

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(r, smoke, medium=False):
    v, t, n = (2, 5, 10) if smoke else (48, 64, 64) if medium else (4096, 256, 256)
    m = np.zeros((n, 4), np.int8)
    for row in m:
        ix = r.choice(4, r.integers(1, 4), replace=False)
        row[ix] = r.choice([-1, 1], len(ix))
    L = np.tril(r.integers(-2, 3, (n, 4, 4))).astype(np.int16)
    L[:, np.arange(4), np.arange(4)] = r.integers(3, 7, (n, 4))
    # 8 equally likely joint observations per type: L (m +/- 2 e_i)/4.
    # Independent local traffic forecasts change as a vehicle travels.
    ids = r.integers(n, size=(t, v), dtype=np.int16)
    for h in range(1, t):
        keep = r.random(v) < 0.78
        ids[h, keep] = ids[h - 1, keep]
    offset = r.integers(0, 75, v)
    th = np.arange(t)[:, None] + offset
    red = th % 42 < 11
    safety = (
        128 + r.integers(0, 97, (t, v), dtype=np.int16) + (np.abs(th % 40 - 20) * 3).astype(np.int16)
    )
    head = r.integers(160, 344, size=v, dtype=np.int16)
    vmax = r.integers(46, 86, (t, v), dtype=np.int16)
    data = dict(
        profile=ids,
        whitened_mean=m,
        observation_factor=L,
        initial_speed32=r.integers(3, 14, v, dtype=np.int16),
        preceding_mean128=safety + 256 + 64,
        headway_margin128=np.full((t, v), 64, np.int16),
        raw_margin128=np.full((t, v), 80, np.int16),
        red=red,
        physical_gap_margin128=head,
        speed_limit32=vmax,
    )
    d = dict(
        vehicles=v,
        stages=t,
        dt=0.5,
        tau=1,
        base_speed=12,
        jam=2,
        gamma1=0.5,
        gamma2=0.5,
        gamma3=1,
        gamma4=5,
        acceleration_limit=1,
        scope="原文式(68)–(78)松弛正半定模型的多车实质扩展，保留两个非嵌套椭球及两项锥支撑。",
        paper_difference="将单个自动驾驶车辆扩展成同一连续车流的协同规划，相邻车辆增加实际预测车头时距约束并排除倒车。各车使用沿车道按每秒12米前进的局部位置/速度坐标，记录原式在此坐标的均值与协方差（原印式本身不具平移不变性）。保留修复4×2交叉项、无额外秩链接、终端动力学、信号约束与式(68)目标；仅针对所列松弛 SDP 给界。",
    )
    return d, data


def parameters(a):
    m = a["whitened_mean"].astype(np.int64)
    L = a["observation_factor"].astype(np.int64)
    mu = np.einsum("pij,pj->pi", L, m)
    tr = 5 * (L * L).sum(axis=(1, 2)) - (mu * mu).sum(axis=1)
    return m, L, mu, tr


def structure(d, a):
    m, L, _, _ = parameters(a)
    rho = (m * m).sum(axis=1)
    # After whitening, the centers are m/2 and 2m; both ellipsoids
    # have a strictly common point m. Their farthest axial points each
    # lie strictly outside the opposite ellipsoid at rho in {1,2,3}.
    delta = 1.5 * np.sqrt(rho)
    r1 = np.sqrt(5 - 0.75 * rho)
    return dict(
        full_rank_sample_covariances=bool(np.all(np.diagonal(L, axis1=1, axis2=2) > 0)),
        both_moment_ellipsoids_essential=bool(
            np.all((delta + r1 > 2) & (delta + 2 > r1) & (delta < r1 + 2))
        ),
        correlated_observation_components=bool(np.any(np.tril(L, -1))),
        mixed_red_and_green=bool(a["red"].any() and (~a["red"]).any()) if d["stages"] > 10 else True,
        connected_multi_vehicle_headway=d["vehicles"] > 1,
        positive_and_negative_controls=d["acceleration_limit"] > 0,
    )


PROBLEM = "P0477"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "将单个自动驾驶车辆扩展成同一连续车流的协同规划，相邻车辆增加实际预测车头时距约束并排除倒车。各车使用沿车道按每秒12米前进的局部位置/速度坐标，记录原式在此坐标的均值与协方差（原印式本身不具平移不变性）。保留修复4×2交叉项、无额外秩链接、终端动力学、信号约束与式(68)目标；仅针对所列松弛 SDP 给界。\n原文式(68)–(78)松弛正半定模型的多车实质扩展，保留两个非嵌套椭球及两项锥支撑。\n将原式 (68)–(78) 的单车半正定松弛扩为多车协同规划，加入预测车头时距和禁止倒车的限制；所得界针对扩展后的松弛模型。"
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
