#!/usr/bin/env python3
"""P0506 · 并行服务网络的布朗工作量反射控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(r, smoke, medium=False):
    n = 5 if smoke else 4099 if medium else 1000033

    def sample(low, high, shape):
        return r.integers(low, high, shape, dtype=np.int16)

    d = dict(
        pools=n,
        discount=1,
        case_section="7.2 Case I cycle",
        service_activities=5 * n,
        classes=2 * n,
        servers=2 * n,
        paper_difference="选取论文第7节允许的 Case I。所有服务树连成一个有向环，每树两类、两服务器、三个基本服务、一个低效内部非基本服务和一个跨树服务。原连续布朗控制目标保持无限期。另给相同原语四个有限更新网络标度的解析界，明确区分两种目标。",
    )
    a = dict(
        server_weight4=sample(1, 4, n),
        class_workload2=2 ** sample(0, 3, (n, 2)),
        local_cost_scale=2 ** sample(0, 3, n),
        row_scale=2 ** sample(0, 3, n),
        second_class_fraction4=sample(1, 4, n),
        internal_efficiency8=sample(3, 8, n),
        external_processing_server=sample(0, 2, n),
        external_consumption_class=sample(0, 2, n),
        least_cost_class=sample(0, 2, n),
        other_holding_premium4=sample(1, 4, n),
        external_loss4096=sample(2, 18, n),
        arrival_variation4=sample(1, 5, (n, 2)),
        service_variation4=sample(1, 5, (n, 5)),
        rate_offset32=sample(-3, 4, (n, 2)),
    )
    return d, a


A = 4096

Q = 65536


def physical(a):
    z = a["server_weight4"] / 4
    z1 = 1 - z
    ya, yb = (a["class_workload2"] / 2).T
    share = a["second_class_fraction4"] / 4
    t = a["local_cost_scale"].astype("f8")
    c = a["row_scale"]
    alpha = 1 - a["external_loss4096"] / A
    yk = np.stack((ya, yb), axis=1)
    zext = np.where(a["external_processing_server"] == 0, z, z1)
    idx = np.arange(len(z))
    next_y = np.roll(yk, -1, axis=0)[idx, a["external_consumption_class"]]
    ext = zext / next_y * alpha * t / np.roll(t, -1)
    rates = np.stack((z / ya, z1 / ya, z1 / yb, z / yb * a["internal_efficiency8"] / 8, ext), axis=1)
    flow = np.stack((rates[:, 0], rates[:, 1] * (1 - share), rates[:, 2] * share), axis=1)
    lam = np.stack((flow[:, 0] + flow[:, 1], flow[:, 2]), axis=1)
    return yk, z, z1, t, c, zext, alpha, rates, flow, lam


def moments(a):
    y, z, z1, t, c, zext, alpha, rates, flow, lam = physical(a)
    bm = flow * a["service_variation4"][:, :3] / 4
    variance = lam * a["arrival_variation4"] / 4 + np.stack((bm[:, 0] + bm[:, 1], bm[:, 2]), axis=1)
    drift = t * np.sum(y * (lam * a["rate_offset32"] / 32), axis=1)
    var = t * t * np.sum(y * y * variance, axis=1)
    # All primitives, rates, and the following scaled Brownian moments are dyadic.
    scale = lambda v: np.rint(v * Q).astype(np.int64)
    dm, vv = scale(drift), scale(var)
    if not np.array_equal(dm / Q, drift) or not np.array_equal(vv / Q, var):
        raise ValueError("Nonintegral moment representation")
    return dm, vv, A - a["external_loss4096"].astype("i8")


def structure(d, a):
    y, z, z1, t, c, zext, alpha, rates, flow, lam = physical(a)
    m, var, _ = moments(a)
    zz = np.stack((z, z1), axis=1)
    weights = np.where(
        a["least_cost_class"][:, None] == np.arange(2), 1, 1 + a["other_holding_premium4"][:, None] / 4
    )
    holding = t[:, None] * y * weights
    diagonal = c * zext
    nxt = (np.arange(len(t)) + 1) % len(t)
    other = np.roll(c, -1) * rates[:, 4] * y[nxt, a["external_consumption_class"]]
    return dict(
        connected_strongly_cyclic=(len(t) > 1 and len(np.unique(nxt)) == len(t)),
        positive_unique_interior_basic_workload=bool(
            np.all(flow > 0) and np.array_equal(np.sum(y * lam, axis=1), np.ones(len(t)))
        ),
        positive_strict_nonbasic_dual_slacks=bool(
            np.all(z - y[:, 1] * rates[:, 3] > 0) and np.all(t * zext * (1 - alpha) > 0)
        ),
        original_holding_lift=bool(np.array_equal(np.min(holding / (c[:, None] * y), axis=1), t / c)),
        weighted_cost_increasing_controls=bool(
            np.array_equal(diagonal * t / c - other * np.roll(t / c, -1), t * zext * (1 - alpha))
        ),
        strictly_positive_brownian_variances=bool(np.all(var > 0)),
        all_external_columns_active=bool(np.all(other > 0)),
        heterogeneous_primitive_rates=bool(np.ptp(rates) > 0),
        genuine_finite_network=(d["classes"] == 2 * len(t) and d["service_activities"] == 5 * len(t)),
    )


PROBLEM = "P0506"
EXTENSION = False
SCOPE = "原文第 7 节 Case I 的无限期布朗控制"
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
