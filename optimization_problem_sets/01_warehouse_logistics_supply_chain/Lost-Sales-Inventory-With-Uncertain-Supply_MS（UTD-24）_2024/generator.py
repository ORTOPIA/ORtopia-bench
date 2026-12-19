#!/usr/bin/env python3
"""P0488 · 具有随机到货和销售流失的有限期库存订货问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    lead, periods, maximum = (2, 7, 3) if small else (3, 12, 5) if medium else (4, 18, 7)
    low = int(rng.integers(1, max(2, maximum // 2)))
    high_demand = int(rng.integers(maximum, maximum + 3))
    data = dict(
        demands=np.array([0, high_demand], dtype="i4"),
        capacities=np.array([low, maximum], dtype="i4"),
        costs=np.array([rng.integers(100, 301), rng.integers(700, 1101)], dtype="i4"),
    )
    desc = dict(
        periods=periods,
        lead=lead,
        maximum_order=maximum,
        objective="Equation (1) minimizes expected cumulative holding plus lost-sales cost over all periods in cents.",
        supply="Formulation 2: actual receipt is the smaller of the matured order and supplier capacity.",
        information="Initial inventory and pipeline are zero. Observe receipt before ordering, then observe only sales. The sufficient observable state is available stock and the remaining pipeline.",
        paper_difference="Known independent two-point i.i.d. laws, equiprobable outcomes for both demand and capacity. Orders are restricted to a disclosed unit grid on [0,maximum_order]. Global optimality covers this finite-grid control problem. The paper also studies unknown distributions, unrestricted physical order quantities and an online-learning regret criterion.",
    )
    return desc, data


def structure(d, a):
    cap = a["capacities"]
    return dict(
        positive_lead=d["lead"] >= 2,
        adaptive_horizon=d["periods"] > 2 * d["lead"] + 1,
        capacity_can_bind=bool(0 < cap[0] < cap[1] == d["maximum_order"]),
        demand_can_be_censored=bool(a["demands"][0] == 0 < a["demands"][1]),
        marginal_sales_value=bool(a["costs"][1] > a["costs"][0] > 0),
        terminal_tradeoff=bool((d["periods"] - 2 * d["lead"]) * d["maximum_order"] > a["demands"][1]),
    )


PROBLEM = "P0488"
EXTENSION = False
SCOPE = "已知分布下的有限订货格点控制"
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
