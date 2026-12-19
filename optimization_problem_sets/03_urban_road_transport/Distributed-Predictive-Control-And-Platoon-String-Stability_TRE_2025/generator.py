#!/usr/bin/env python3
"""P0482 · 联网车队的分布式管束预测控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

DT = 1 / 16


def _draw(r, smoke, medium=False):
    blocks = 2 if smoke else 128 if medium else 31251
    size = 32 * blocks
    d = dict(
        stages=size,
        dt=DT,
        follower=2,
        predecessors=[0, 1],
        nearest=1,
        beta=0.75,
        l=6,
        headway=1,
        integral_gain=0.5,
        base_speed=12,
        disturbance_radius=1 / 64,
        feedback=[-256, -32],
        kd=0.5,
        driver_steps=1,
        paper_difference="求解非匀速运行中一个实际控制时刻的完整局部问题(14)，输出一个实际反馈动作及式(16)–(17)的末端传播。原归档另将相同长度的巡航窗口重复多次。本例只执行一次反馈，未对窗口之后的闭环结果声称全局最优。给原式未指定的扰动紧缩系数取1/2，并构造可独立核验的不变管。",
    )
    # Three previously communicated physical assumed trajectories. Predictions
    # in the optimization have an independently free input in every time slot.
    refs = r.integers(-98, 99, size=(blocks, 3), dtype=np.int16)
    history = r.integers(-17, 18, size=2, dtype=np.int16)
    if 3 * int(history[1]) == 4 * int(history[0]):
        history[0] += 1
    a = dict(
        assumed_block_accel128=refs,
        history256=history,
        actual_error_generators256=np.array([64, -48], np.int16),
        disturbance256=np.array(r.integers(-4, 5)),
        actual_input_half=1 + 3.5 / 64,
        actual_position_pad=2 + DT * DT / 64,
        actual_speed_half=0.5 + 2 * DT / 64,
    )
    return d, a


E = 65536


def pattern():
    pulse = np.repeat([1, -1, -1, 1], 8).astype(np.int64)
    v = np.r_[0, np.cumsum(pulse)]
    p = np.r_[0, np.cumsum(v[:-1])]
    if v[-1] or p[-1]:
        raise ValueError("Reference segments fail to join")
    return pulse, p[:-1], v[:-1]


def forecasts(d, a):
    pulse, pp, vv = pattern()
    amp = a["assumed_block_accel128"].astype("i8")
    # Published assumed states expressed in a frame travelling at the base speed.
    # One position tick is 1/32768 m and one speed tick is 1/2048 m/s.
    t = lambda factor: np.vstack(
        [(amp[:, None, :] * factor[None, :, None]).reshape(-1, 3), np.zeros((1, 3), np.int64)]
    )
    p = t(pp)
    v = t(vv)
    e = 2 * (p[:, 1] - p[:, 0]) + 32 * v[:, 1]
    sf = 32 * e + int(a["history256"][1]) * (32 * E // 256) + np.cumsum(e)
    sf[-1] = 0  # communicated terminal extension of the upstream sliding trajectory
    return p, v, sf


def tube(d, a):
    w = d["disturbance_radius"]
    dt = d["dt"]
    A = np.array([[1, dt], [0, 1]])
    B = np.array([0, dt])
    K = np.array(d["feedback"])
    Ac = A + np.outer(B, K)
    G = np.stack([B * w, Ac @ B * w], axis=1)
    if not np.array_equal(Ac @ Ac, np.zeros((2, 2))):
        raise ValueError("Tube certificate is not RPI")
    # Minkowski interval support for both actual input tightening terms and state widths.
    limit = float(a["actual_input_half"] - abs(K @ G).sum() - abs(d["kd"]) * w)
    xmax = float(a["actual_position_pad"] - abs(G[0]).sum())
    vmax = float(a["actual_speed_half"] - abs(G[1]).sum())
    return G, limit, xmax, vmax


def structure(d, a):
    _, limit, pmax, vmax = tube(d, a)
    pp, vv, sf = forecasts(d, a)
    return dict(
        all_controls_free=limit > 0,
        positive_tube_and_both_input_tightenings=d["disturbance_radius"] > 0
        and d["kd"] != 0
        and pmax > 0
        and vmax > 0,
        distinct_upstream_trajectories=bool(np.any(pp[:, 0] != pp[:, 1])),
        nonconstant_assumed_own_speed=bool(vv[:, 2].min() < vv[:, 2].max()),
        upstream_sliding_surface_changes=bool(np.ptp(sf) > 0),
        nonzero_initial_sliding_cost=3 * int(a["history256"][1]) != 4 * int(a["history256"][0]),
        source_two_distinct_in_neighbors=(d["predecessors"] == [0, 1]),
        history_dependent_tracking=bool(
            d["integral_gain"] != 0 and np.ptp(sf) > 0 and len(sf) == d["stages"] + 1
        ),
    )


PROBLEM = "P0482"
EXTENSION = False
SCOPE = "非匀速车队的一次分布式预测控制"
DIFFERENCE = ""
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
