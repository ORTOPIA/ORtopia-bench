#!/usr/bin/env python3
"""P0062 · 储能设备的充电与发电时段安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    T = 16 if smoke else 2880 if medium else 200017
    tick = np.arange(T)
    phase = 8 if smoke else 288
    forecast = 44 + 24 * np.sin(2 * np.pi * tick / phase) + 16 * np.sin(4 * np.pi * tick / phase + 1.8)
    noise = rng.normal(0, 5, T)
    spikes = rng.random(T) < 0.04
    price = forecast + noise + spikes * rng.uniform(-45, 75, T)
    # Revenue and charging expense include different transaction fees.
    return dict(
        model_scope="原模型内变参",
        paper_difference="单库调度覆盖连续五分钟结算期，充放电各有正的开机最小功率，最大流量只覆盖库容的一小部分。按原式用每期能量和电价计费，期末库存有目标。",
        interval_minutes=5,
        alpha=0.93,
        beta=1 / 0.91,
        pmin=1.71,
        pmax=5.63,
        gmin=1.53,
        gmax=6.29,
        floor=7.0,
        ceiling=109.0,
        initial=54.25,
        terminal=53.10,
    ), dict(buy=price + rng.uniform(0.35, 1.6, T), sell=price - rng.uniform(0.35, 1.4, T))


def structure(d, a):
    span = d["ceiling"] - d["floor"]
    return dict(
        limited_recharge=d["alpha"] * d["pmax"] < 0.1 * span,
        limited_discharge=d["beta"] * d["gmax"] < 0.1 * span,
        nonzero_commitment_thresholds=d["pmin"] > 0 and d["gmin"] > 0,
        heterogeneous_prices=bool(np.unique(a["buy"]).size == len(a["buy"])),
        storage_arbitrage=bool(d["alpha"] / d["beta"] * a["sell"].max() > a["buy"].min()),
    )


PROBLEM = "P0062"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "500012"}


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
