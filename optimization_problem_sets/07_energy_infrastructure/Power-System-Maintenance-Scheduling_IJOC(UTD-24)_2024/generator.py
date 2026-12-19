#!/usr/bin/env python3
"""P0214 · 依据可靠性与费用记录安排电力设备维护

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import product
import numpy as np


def _draw(rng, smoke, medium=False):
    H, K, T, C, W = (8,18,4,3,2) if smoke else (16,10400,5,3,3) if medium else (26,1_040_000,6,4,3)
    risk=np.linspace(1,33,T).astype('u1')[None,:]+rng.integers(0,3,(H,T),dtype='u1')
    asset=np.empty((K,C,W),dtype="u1")
    for begin in range(0,K,24000):
        part=asset[begin:begin+24000]
        draw=rng.random((len(part),H))
        part[:]=np.argsort(draw,axis=1)[:,:C*W].reshape(-1,C,W)
    period=rng.integers(0,T+1,asset.shape,dtype='u1')
    loss=rng.integers(12,76,asset.shape,dtype='u1')
    reserve=rng.integers(7,22,(K,C),dtype='u1')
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
        formulation="Source cut-based maintenance master. Reliability requires the joint probability of at most one generator and one line failure. One reserve dispatch must cover every stressed corridor in each operating scenario. Asset identities, outage windows, capacity loss and reserve margins vary independently across scenarios.",
    ), dict(risk=risk, scheduled_cost=cost, asset=asset, period=period, loss=loss, reserve=reserve)


def success(probs, allowed, denominator):
    # Coefficients of the Poisson-binomial generating polynomial, truncated
    # above the allowed number of failures. All values are exact integers.
    coeffs = [1] + [0] * allowed
    for probability in probs:
        p = int(probability)
        coeffs = [v * (denominator - p) + (coeffs[i - 1] * p if i else 0) for i, v in enumerate(coeffs)]
    return sum(coeffs)


def reliability_fails(d,a,epochs):
    """Exact per-schedule indicator, without allocating a T**H table."""
    g=d["generators"]
    D=d["probability_denominator"]
    prob=[a["risk"][i,min(int(t),d["periods"]-1)] for i,t in enumerate(epochs)]
    good=success(prob[:g],d["generator_failure_limit"],D)*success(prob[g:],d["line_failure_limit"],D)
    return good*100 < d["required_reliability_percent"]*D**d["components"]


def structure(d,a):
    # Reliability is monotone in independent component failure probabilities.
    early=reliability_fails(d,a,[0]*d["components"])
    late=reliability_fails(d,a,[d["periods"]-1]*d["components"])
    return dict(
        nonzero_tolerated_outages=0 < d["generator_failure_limit"] < d["generators"]
        and 0 < d["line_failure_limit"] < d["components"] - d["generators"],
        binding_probability=bool(late and not early),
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
