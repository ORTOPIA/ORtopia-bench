#!/usr/bin/env python3
"""P0013 · 双结算电力市场中的发电与储能售电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    periods = 6 if smoke else 11 if medium else 17
    nodes = 2**periods - 1
    stage = np.floor(np.log2(np.arange(1, nodes + 1))).astype("i2")
    left_probability = rng.uniform(0.43, 0.57, nodes // 2)
    # Sibling prices share market history while their realized shocks differ.
    shock = rng.normal(0, 9, nodes)
    for t in range(1, periods):
        layer = np.arange(2**t - 1, 2 ** (t + 1) - 1)
        shock[layer] += 0.48 * shock[(layer - 1) // 2]
    spot = np.clip(64 + 30 * np.sin((stage - 0.85) * np.pi / 2) + shock, 12, 124)
    wind = np.clip(35 - 0.33 * shock + rng.normal(0, 7, nodes), 10, 60)
    return dict(
        model_scope="原模型内变参",
        periods=periods,
        up=3,
        down=2,
        paper_difference="原双结算随机自调度，完整二叉情景树保留启停、跨情景爬坡、凸分段燃料成本、储能损耗与末端库存下限。现货报价沿路径反复升降。",
        min_output=12.0,
        max_output=65.0,
        ramp=19.0,
        start_ramp=23.0,
        charge_limit=20.0,
        discharge_limit=19.0,
        capacity=58.0,
        end_floor=14.0,
        efficiency_in=0.92,
        efficiency_out=0.91,
        start_cost=120.0,
        stop_cost=36.0,
        charge_fee=1.4,
        discharge_fee=2.0,
        interval_hours=1.0,
        initial_on=0,
        initial_mw=0.0,
        initial_mwh=0.0,
    ), dict(
        stage=stage,
        branch=left_probability,
        spot=spot,
        wind=wind,
        day_ahead=64 + 21 * np.sin((np.arange(periods) - 0.9) * np.pi / 2) + rng.normal(0, 4, periods),
        knot=np.array([0.0, 20.0, 40.0, 65.0]),
        fuel=np.array([0.0, 760.0, 1760.0, 3560.0]),
    )


def probabilities(d, a):
    p = np.ones(len(a["stage"]))
    branch = a["branch"]
    for t in range(d["periods"] - 1):
        h = np.arange(2**t - 1, 2 ** (t + 1) - 1)
        p[2 * h + 1] = p[h] * branch[h]
        p[2 * h + 2] = p[h] * (1 - branch[h])
    return p


def structure(d, a):
    spot = a["spot"]
    p = probabilities(d, a)
    stage = a["stage"]
    T = d["periods"]
    mean = np.bincount(stage, weights=p * spot)
    spread = np.diff(mean)
    return dict(
        branch_probabilities_positive=bool(np.all((a["branch"] > 0) & (a["branch"] < 1))),
        both_profitable_and_unprofitable_charge_windows=bool(
            np.any(spread > 18) and np.any(spread < -18)
        ),
        distinct_node_realizations=bool(
            len(np.unique(np.column_stack((spot, a["wind"])), axis=0)) > 0.99 * len(spot)
        ),
        costly_final_charge_in_some_histories=bool(np.any(spot[stage == T - 1] > mean.min() + 15)),
        thermal_marginal_cost_changes=bool(
            np.min(spot) < 38
            and np.max(spot) > 72
            and np.ptp(np.diff(a["fuel"]) / np.diff(a["knot"])) > 20
        ),
    )


PROBLEM = "P0013"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--observable-tree": None, "--size": "19"}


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
