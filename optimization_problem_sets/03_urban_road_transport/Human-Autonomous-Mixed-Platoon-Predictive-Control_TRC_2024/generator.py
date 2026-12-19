#!/usr/bin/env python3
"""P0479 · 人车混合编队的预测控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

BASE = 660

GP = dict(
    c=[-2.0, 1.5625, -0.65625, 0.140625],
    b=[0.09375, -0.359375, 0.4140625, -0.1015625],
    L=[[4, 0.5], [0.5, 2]],
    signal=1 / 64,
    noise=1 / 32,
    training=[
        [9.34375, 9.4375],
        [9.59375, 12.25],
        [9.84375, 11.5],
        [9.9375, 9.125],
        [10.34375, 8.875],
        [10.40625, 11.4375],
        [10.75, 8.8125],
        [11.09375, 9.125],
    ],
    residual=[-0.0625, -0.03125, 0.0, -0.03125, 0.0, 0.09375, 0.0625, -0.125],
)

TRAINING_HASH = "d19ee372e9c2e35a7499d3d0ca0a8480e35d907ea0c5f2cd3f58c0306514ba98"

UNIT = 64


def _draw(rng, smoke, medium=False):
    m, N = (5, 24) if smoke else (256, 128) if medium else (4096, 256)

    # Distinct observations and references, all expressed exactly as dyadic ticks.
    v = BASE + rng.integers(-32, 33, m, dtype="i4")
    band = min(128, m - 1)
    v[-1 - band : -1] = BASE + rng.integers(-85, -54, band, dtype="i4")
    v[-1] = BASE
    # The first position increment is fixed by the observed velocities. Give
    # faster followers their unavoidable first-step distance and a small buffer.
    slack = np.maximum(0, np.diff(v)) + rng.integers(6, 14, m - 1, dtype="i4")
    gap = 20 * 4 * UNIT + slack
    pos = np.r_[np.int64(0), -np.cumsum(gap, dtype="i8")].astype("i4")
    t = np.arange(1, N + 1)
    wave = np.abs((t % 64) - 32) - 16
    ref = (BASE + 3 * wave + rng.integers(-8, 9, N)).astype("i4")
    data = dict(
        platoon_size=m,
        horizon=N,
        step="1/4",
        units=UNIT,
        weights=[2, 12, 25],
        safe_distance=20,
        quantile_probability="0.95",
        minimum_speed=0,
        maximum_speed=24,
        min_acceleration=-5,
        max_acceleration=5,
        human_extra_ticks=int(rng.integers(68, 91) if smoke else rng.integers(594, 656)),
        hv_history=[650, 652, 654, 656],
        av_history=[652, 654, 656, 658],
        gp=GP,
        training_artifact_sha256=TRAINING_HASH,
        scope="One human follows one single connected AV platoon. Reuse the archived four-lag ARX and learned two-dimensional Gaussian process. Optimize all accelerations, propagate human mean and variance after each observation and enforce all adjacent and tail safety constraints. As in the benchmark edition, the N future states enter the tracking objective.",
    )
    return data, dict(initial=v, position=pos, reference=ref)


def gp_predictor(d):
    g = d["gp"]
    p = np.array(g["training"])
    metric = np.linalg.inv(np.array(g["L"]))

    def kernel(x):
        shift = np.asarray(x)[:, None, :] - p[None, :, :]
        return g["signal"] * np.exp(-0.5 * np.einsum("nsi,ij,nsj->ns", shift, metric, shift))

    A = kernel(p) + g["noise"] * np.eye(len(p))
    beta = np.linalg.solve(A, np.array(g["residual"]))
    inv = np.linalg.inv(A)

    def posterior(points):
        k = kernel(points)
        return k @ beta, g["signal"] - np.einsum("ti,ij,tj->t", k, inv, k)

    return posterior


def risk(d, tail_speed):
    from scipy.special import ndtri

    v = np.r_[np.asarray(d["av_history"]) / UNIT, tail_speed]
    h = np.empty(len(v))
    h[:4] = np.array(d["hv_history"]) / UNIT
    c = np.array(d["gp"]["c"])
    b = np.array(d["gp"]["b"])
    for t in range(4, len(v)):
        h[t] = b @ v[t - 4 : t][::-1] - c @ h[t - 4 : t][::-1]
    mean, var = gp_predictor(d)(np.c_[h[3:-2], v[3:-2]])
    nominal = np.r_[0.0, np.cumsum((h[4:-1] - tail_speed[:-1]) / 4)]
    full = (
        nominal
        + np.r_[
            0.0,
            np.cumsum(mean / 4) + ndtri(float(d["quantile_probability"])) * np.sqrt(np.cumsum(var / 16)),
        ]
    )
    return nominal, full


def stable_witness(d, a):
    n = d["horizon"]
    v = np.empty((n + 1, d["platoon_size"]), "i2")
    v[0] = a["initial"]
    for t in range(n):
        v[t + 1] = v[t] + np.clip(BASE - v[t], -80, 80)
    return v


def unconstrained(d, a):
    from scipy.linalg import eigh_tridiagonal, solveh_banded

    n = d["horizon"]
    m = d["platoon_size"]
    R, Q, B = d["weights"]
    initial = a["initial"] / UNIT
    ref = a["reference"] / UNIT
    # Exact temporal diagonalization of the strictly convex quadratic objective.
    diag = np.full(n, 2.0)
    diag[-1] = 1
    vals, U = eigh_tridiagonal(diag, -np.ones(n - 1))
    rhs = np.outer(U[0] * (16 * R), initial)
    rhs[:, 0] += Q * (U.T @ ref)
    bd = np.full(m, 2.0 * B)
    bd[0] = B + Q
    bd[-1] = B
    band = np.zeros((2, m))
    band[0, 1:] = -B
    for t in range(n):
        band[1] = bd + vals[t] * (16 * R)
        rhs[t] = solveh_banded(band, rhs[t], lower=False, check_finite=False)
    return np.vstack((initial, U @ rhs))


def diagnostic(d, a):
    v = unconstrained(d, a)
    safe = stable_witness(d, a) / UNIT
    nominal, r = risk(d, v[:, -1])
    _, s = risk(d, safe[:, -1])
    extra = d["human_extra_ticks"] / (4 * UNIT)
    p = np.r_[
        a["position"][None, :] / (4 * UNIT),
        a["position"][None, :] / (4 * UNIT) + np.cumsum(v[:-1] / 4, axis=0),
    ]
    p2 = np.r_[
        a["position"][None, :] / (4 * UNIT),
        a["position"][None, :] / (4 * UNIT) + np.cumsum(safe[:-1] / 4, axis=0),
    ]
    return dict(
        free_nominal_human_gap_required=float(nominal.max()),
        free_full_human_gap_required=float(r.max()),
        free_human_gap_violated_nodes=int((r > extra).sum()),
        free_human_excess=float(r.max() - extra),
        free_av_gap_violations=int((p[:, :-1] - p[:, 1:] < 20 - 1e-9).sum()),
        safe_human_extra_required=float(s.max()),
        safe_av_gap_margin=float((p2[:, :-1] - p2[:, 1:] - 20).min()),
        independent_accelerations=d["horizon"] * d["platoon_size"],
        control_dependent_adjacency_rows=(d["horizon"] - 1) * (d["platoon_size"] - 1),
    )


def structure(d, a):
    # Reject the case if removing either type of spacing constraint is innocuous
    # at the free tracking trajectory. No witness is included in the public input.
    z = diagnostic(d, a)
    return dict(
        interacting_vehicles=bool(z["free_av_gap_violations"] > 0),
        active_risk=bool(z["free_human_excess"] > 1e-6),
        stable_motion_fits=bool(
            z["safe_av_gap_margin"] >= 0
            and z["safe_human_extra_required"] + 1e-6 < d["human_extra_ticks"] / (4 * UNIT)
        ),
        changing_reference=bool(np.ptp(a["reference"]) > 0),
    )


PROBLEM = "P0479"
EXTENSION = False
SCOPE = "One human follows one single connected AV platoon. Reuse the archived four-lag ARX and learned two-dimensional Gaussian process. Optimize all accelerations, propagate human mean and variance after each observation and enforce all adjacent and tail safety constraints. As in the benchmark edition, the N future states enter the tracking objective."
DIFFERENCE = "沿用归档的八段训练观测与四阶滞后，按原批准版本计入 N 个未来速度；对全部 N+1 个快照核对车间距及人类车辆风险。"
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
