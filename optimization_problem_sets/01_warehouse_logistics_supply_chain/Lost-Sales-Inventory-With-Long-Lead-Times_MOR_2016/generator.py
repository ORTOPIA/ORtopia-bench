#!/usr/bin/env python3
"""P0490 · 有限期失销库存系统的订货策略优化

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    T, L = (5, 2) if small else (7, 3) if medium else (10, 3)
    demand = np.r_[0.0, rng.uniform(1.1, 2.2), rng.uniform(4.1, 5.6)]
    if not small:
        demand = np.r_[demand, rng.uniform(8.1, 10.2)]
    mass = rng.uniform(0.82, 1.18, len(demand))
    mass /= mass.sum()
    d = dict(
        model_scope="有限期固定交货提前期、非预知连续订货、缺货失销的原始期望总成本",
        paper_difference="在前 L 期空库存与零在途后，从第 L+1 期至 T+L 计费。保留连续非负订货，恢复真实多期管线和非等距多点需求。归档 t=0 与首期的衔接沿用其零起始库存和零初始管线，无额外的 0 期订货。未计费且不改变库存的最初 L 次需求观察不重复展开。",
        horizon=T,
        lead=L,
        holding=float(rng.uniform(0.7, 1.6)),
        penalty=float(rng.uniform(4.2, 8.5)),
    )
    return d, dict(demand=demand, probability=mass)


def structure(d, a):
    z = a["demand"]
    p = a["probability"]
    return dict(
        multiperiod_pipeline=bool(1 < d["lead"] < d["horizon"] - 1),
        many_nonequidistant_demands=bool(len(z) >= 3 and np.ptp(np.diff(z)) > 0.1),
        real_continuous_order_space=bool(
            np.all(np.diff(z) > 0) and np.any(np.abs(z - np.rint(z)) > 1.0e-3)
        ),
        positive_holding_and_shortage_prices=bool(d["holding"] > 0 and d["penalty"] > 0),
        full_iid_branching=bool(np.all(p > 0) and abs(p.sum() - 1.0) < 1e-12 and np.ptp(p) > 0),
    )


PROBLEM = "P0490"
EXTENSION = False
SCOPE = "有限期固定交货提前期、非预知连续订货、缺货失销的原始期望总成本"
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
