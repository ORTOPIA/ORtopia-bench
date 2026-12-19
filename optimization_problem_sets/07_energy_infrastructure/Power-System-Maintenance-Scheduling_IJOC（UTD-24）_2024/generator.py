#!/usr/bin/env python3
"""P0214 · 依据可靠性与费用记录安排电力设备维护

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import product
import numpy as np


def _draw(rng, smoke, medium=False):
    H, K = (6, 12) if smoke else (8, 10400) if medium else (10, 1_040_000)
    T = 3
    risk = np.column_stack(
        [rng.integers(2, 7, H), rng.integers(10, 21, H), rng.integers(28, 43, H)]
    ).astype(np.uint8)
    # Independent operating scenarios each expose two monitored transmission corridors.
    # A shared emergency reserve must cover either corridor's excess requirement.
    asset = np.empty((K, 2, 2), dtype=np.uint8)
    for begin in range(0, K, 24000):
        part = asset[begin : begin + 24000]
        draw = rng.random((len(part), H))
        part[:] = np.argsort(draw, axis=1)[:, :4].reshape(-1, 2, 2)
    period = rng.integers(0, T + 1, (K, 2, 2), dtype=np.uint8)
    loss = rng.integers(12, 76, (K, 2, 2), dtype=np.uint8)
    reserve = rng.integers(7, 22, (K, 2), dtype=np.uint8)
    cost = rng.integers(4, 14, (H, T + 1)).astype(float) + np.linspace(4, -4, T + 1)
    return dict(
        components=H,
        generators=H // 2,
        periods=T,
        scenarios=K,
        generator_failure_limit=1,
        line_failure_limit=1,
        required_reliability_percent=90 if smoke else 85 if medium else 80,
        probability_denominator=100,
        formulation="Source cut-based maintenance master. Reliability requires the joint probability of at most one generator and one line failure. One reserve dispatch must cover either stressed corridor in each operating scenario. Asset identities, outage windows, capacity loss and reserve margins vary independently across scenarios.",
    ), dict(risk=risk, scheduled_cost=cost, asset=asset, period=period, loss=loss, reserve=reserve)


def success(probs, allowed, denominator):
    # Coefficients of the Poisson-binomial generating polynomial, truncated
    # above the allowed number of failures. All values are exact integers.
    coeffs = [1] + [0] * allowed
    for probability in probs:
        p = int(probability)
        coeffs = [v * (denominator - p) + (coeffs[i - 1] * p if i else 0) for i, v in enumerate(coeffs)]
    return sum(coeffs)


def risk_table(d, a):
    T, H, G, D = (d[k] for k in ("periods", "components", "generators", "probability_denominator"))
    p = a["risk"]
    parts = []
    for start, stop, limit in ((0, G, d["generator_failure_limit"]), (G, H, d["line_failure_limit"])):
        parts.append(
            [
                success([p[h, t] for h, t in enumerate(epochs, start)], limit, D)
                for epochs in product(range(T), repeat=stop - start)
            ]
        )
    joint = np.multiply.outer(np.asarray(parts[0], dtype=object), np.asarray(parts[1], dtype=object))
    return np.array(joint * 100 < d["required_reliability_percent"] * D**H, dtype=bool).reshape((T,) * H)


def structure(d, a):
    r = risk_table(d, a)
    return dict(
        nonzero_tolerated_outages=0 < d["generator_failure_limit"] < d["generators"]
        and 0 < d["line_failure_limit"] < d["components"] - d["generators"],
        binding_probability=bool(r.any() and not r.all()),
        increasing_asset_failure_risk=bool(np.all(np.diff(a["risk"].astype(int), axis=1) > 0)),
        overlapping_recourse_actions=bool(
            np.all(a["loss"] > 0)
            and np.all(a["reserve"] > 0)
            and np.unique(a["asset"]).size == d["components"]
        ),
        genuinely_different_emergency_scenarios=bool(np.ptp(a["loss"]) > 0 and np.ptp(a["reserve"]) > 0),
    )


PROBLEM = "P0214"
EXTENSION = False
SCOPE = "停运维护主问题及联合可靠性约束"
DIFFERENCE = "采用一台发电机和一条线路的故障容许数，共享备用调度须覆盖受压通道；停运窗口、容量损失及裕度随情景变化。"
RETIRED_OPTIONS = {"--maintenance-fleet": None, "--size": "333336"}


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
