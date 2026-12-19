#!/usr/bin/env python3
"""P0151 · 考虑车辆周转及候车队列的列车编组调度

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    ns, nk, periods = (3, 3, 3) if small else (24, 22, 4) if medium else (145, 100, 5)
    direction = np.arange(nk) % 2
    base = rng.integers(1, 3, ns - 1)
    extra = (rng.random(ns - 1) < 0.18).astype(int)
    extra[ns // 2 - 1] = 1
    duration = np.array([np.r_[base, 1], np.r_[base[::-1], 1]])
    delta = np.array([np.r_[extra, 0], np.r_[extra[::-1], 0]])
    if small:
        single = np.array([0])
        horizon, unit = 15, 2
    else:
        single = np.array([ns // 4, ns // 2, 3 * ns // 4])
        # Sufficient horizon for alternating directional batches even when
        # every shared block is cleared before the opposing batch starts.
        horizon = 10 * (int(base.sum()) + 34)
        unit = 6 if medium else 60
    origin, dest = np.triu_indices(ns, 1)
    rate = (
        rng.uniform(1.3, 2.8, (2, len(origin), periods))
        if small
        else rng.uniform(0.028, 0.095, (2, len(origin), periods))
    )
    rate *= rng.uniform(0.70, 1.43, (2, ns, periods))[:, origin, :]
    d = dict(
        model_scope="归档有限时域列车编组与完整 OD 等候目标",
        horizon=horizon,
        period_length=(horizon + periods - 1) // periods,
        unit_capacity=unit,
        headway=1,
        couple=1,
        decouple=1,
        turnaround=1,
        dwell=1,
        paper_difference="双向走廊含双线和单线会车区段，参数、逐期 OD 到达率与库存均为合成数据。保留完整时域、编组选择、车辆周转和未上车客流；按原 OD 服务顺序累积每次上车量，等价消去前序等候的重复变量。",
    )
    return d, dict(
        direction=direction,
        duration=duration,
        extra=delta,
        single=single,
        initial=np.array([2, 2]) if small else np.array([14, 13]),
        origin=origin,
        dest=dest,
        rate=rate,
    )


def arrivals(d, rates, t):
    length = d["period_length"]
    return (
        rates * np.clip(np.asarray(t)[..., None] - length * np.arange(rates.shape[-1]), 0, length)
    ).sum(axis=-1)


def structure(d, a):
    origin = a["origin"]
    bound = 0.0
    for direction in range(2):
        earliest = 1 + d["dwell"] + np.r_[0, np.cumsum(a["duration"][direction, :-1])]
        values = arrivals(d, a["rate"][direction], earliest[origin])
        bound = max(bound, (np.bincount(origin, weights=values) - 2 * d["unit_capacity"]).max())
    return dict(
        positive_unavoidable_first_service_backlog=bool(bound > 0),
        meaningful_vehicle_reuse=bool(
            any(2 * np.sum(a["direction"] == j) > a["initial"][j] for j in (0, 1))
        ),
        opposing_single_track_conflicts=bool(len(a["single"]) and len(np.unique(a["direction"])) == 2),
        formation_changes_running_time=bool(np.any(a["extra"])),
        time_varying_distinct_od_flows=bool(
            np.all(np.ptp(a["rate"], axis=2) > 0)
            and np.unique(a["rate"][:, :, 0]).size == a["rate"][:, :, 0].size
        ),
    )


PROBLEM = "P0151"
EXTENSION = False
SCOPE = "归档有限时域列车编组与完整 OD 等候目标"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--platoon-demand": None, "--balanced-fleet": None, "--size": "49008"}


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
