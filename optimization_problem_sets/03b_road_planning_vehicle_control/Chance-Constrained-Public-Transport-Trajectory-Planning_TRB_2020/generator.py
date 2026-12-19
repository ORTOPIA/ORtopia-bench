#!/usr/bin/env python3
"""P0476 · 站间公交车速度的概率约束规划

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

SCOPE = "table_one_shockwaves_two_stage_multisignal_extension"


def _draw(rng, smoke, medium=False):
    states = 12 if smoke else 128 if medium else 8192
    N = 144
    prefix = 12

    # A prediction to the next bus stop, with three independently timed intersections.
    # Distinct messages report downstream timing and an empirical four-atom count law.
    lights = np.array([322, 652, 908], "i2")
    destination = 1152
    period = rng.integers(48, 76, (states, 3), dtype="i2")
    red = rng.integers(17, 29, (states, 3), dtype="i2")
    phase = rng.integers(0, 100, (states, 3), dtype="i2") % period
    base = rng.integers(3, 8, (states, 3), dtype="i2")
    counts=base[:,:,None]+np.array([0,1,2,4,6,8],dtype='i2')
    mass=rng.permutation([1,2,2,3,4,4])
    tolerance=int(rng.integers(2,6))
    # Enough green time for the wave to clear before the next red, even for the highest count.
    # Increase period, keeping every arrival below saturation.
    period = np.maximum(period, red * 2 + 14).astype("i2")
    phase %= period
    t = np.arange(1, N + 1)
    target = (
        np.interp(t, [1, 23, 46, 70, 88, 120, 144], [0, 186, 388, 596, 745, 962, destination])
        .round()
        .astype("i2")
    )
    q = rng.choice([1, 2, 4], N).astype("i2")
    r = rng.choice([1, 2, 4], N).astype("i2")
    d = dict(
        scenarios=states,
        periods=N,
        common_periods=prefix,
        probability="uniform observation states and six count atoms weighted by count_mass/16 conditional on each observed traffic message",
        chance_level=f"{16-tolerance}/16",
        delta_t=2,
        driver_tau=2,
        legal_speed=14,
        critical_speed=10,
        terminal_epsilon=2,
        destination=destination,
        initial_position=0,
        initial_speed=0,
        objective="Expected equation (33), retaining the omitted position-error constant exactly as in equation (28).",
        model_scope=SCOPE,
        source_difference="Table 1/Fig. 3 undersaturated signal polygons resolve the printed (29)-(30) inconsistent cycle references and jam/discharge labels. Three signal approaches and one new forecast observation after the common approach extend the single-horizon source. Each subsequent control depends only on that observation. All position/velocity trajectories are continuous in the mathematical problem. Controls throughout the horizon obey the legal and bottleneck cap. Strict region and terminal inequalities are used.",
    )
    return d, dict(
        count_mass=mass,light=lights, period=period, red=red, phase=phase, count=counts, reference=target, Q=q, R=r
    )


def structure(d, a):
    # Compare the unconstrained tracking minimizer against the four-atom traffic law.
    # Jam and discharge interiors are strict. Ignore numerically close boundaries.
    from scipy.linalg import solve_banded

    n = d["periods"]
    q = a["Q"].astype(float)
    r = a["R"].astype(float)
    diag = q.copy()
    diag[1:] += r[:-1] / 4
    diag[:-1] += r[:-1] / 4
    band = np.zeros((3, n - 1))
    band[1] = diag[1:]
    band[0, 1:] = -r[1:-1] / 4
    band[2, :-1] = -r[1:-1] / 4
    x = np.r_[0.0, solve_banded((1, 1), band, (q * a["reference"])[1:])]
    violated = np.zeros(d["scenarios"], bool)
    partial = False
    period = a["period"].astype("i8")
    red = a["red"].astype("i8")
    A = 20 * a["count"].astype("i8")
    B = 3 * period[:, :, None] - 2 * a["count"]
    for k, v in enumerate(np.diff(x) / d["delta_t"]):
        dist = a["light"].astype(float) - x[k]
        if not np.any((dist > 0) & (dist < 250)):
            continue
        s = ((2 * (k + 1) + a["phase"]) % period)[:, :, None]
        y = dist[None, :, None]
        f = 5 * (s - red[:, :, None])
        jam = ((y > 1e-7) & (y * B + 1e-7 < A * s) & (y > f + 1e-7)) @ a["count_mass"]
        discharge = (
            (y > 1e-7)
            & (y + 1e-7 < f)
            & ((y + 10 * s) * (5 * B - A) + 1e-7 < 5 * red[:, :, None] * (A + 10 * B))
        ) @ a["count_mass"]
        violated |= np.any(
            ((jam > 16-int(d["chance_level"].split("/")[0])) & (abs(v) > 1e-7)) | ((discharge > 16-int(d["chance_level"].split("/")[0])) & (abs(v - 10) > 1e-7)), axis=1
        )
        partial |= bool(np.any(((jam > 0) & (jam < 16)) | ((discharge > 0) & (discharge < 16))))
        if violated.sum() >= 2 and partial:
            break
    return dict(
        traffic_changes_free_trajectory=bool(violated.sum() >= 2),
        count_dependent_wave=bool(partial),
        uncertain_forecast=bool(
            np.all(np.diff(a["count"], axis=2) > 0) and np.all(np.ptp(a["phase"], axis=0) > 0)
        ),
        common_approach=0 < d["common_periods"] < n,
    )


PROBLEM = "P0476"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Table 1/Fig. 3 undersaturated signal polygons resolve the printed (29)-(30) inconsistent cycle references and jam/discharge labels. Three signal approaches and one new forecast observation after the common approach extend the single-horizon source. Each subsequent control depends only on that observation. All position/velocity trajectories are continuous in the mathematical problem. Controls throughout the horizon obey the legal and bottleneck cap. Strict region and terminal inequalities are used.\ntable_one_shockwaves_two_stage_multisignal_extension\n以表 1 和图 3 的交通状态解释修订式 (29)–(30)，另增加三个信号进口和首段共同轨迹后的预测观测，形成两阶段追索。"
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
