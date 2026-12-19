#!/usr/bin/env python3
"""P0455 · 生产商批发定价与零售商金融对冲采购决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def market(p, up_move, depth):
    prob = np.ones(1)
    stock = np.array([100.0])
    off = 0
    for _ in range(depth):
        size = len(prob)
        sl = slice(off, off + size)
        up = p[sl]
        v = up_move[sl]
        off += size
        # The two distinct asset returns have conditional discounted mean one.
        prob = np.column_stack([prob * (1 - up), prob * up]).ravel()
        stock = np.column_stack([stock * (1 - up * (1 + v)) / (1 - up), stock * (1 + v)]).ravel()
    return prob, stock


def _draw(rng, smoke, medium=False):
    depth = 3 if smoke else 11 if medium else 20
    n = 2**depth
    p = rng.uniform(0.36, 0.64, n - 1)
    v = rng.uniform(0.014, 0.057, n - 1)
    mass, asset = market(p, v, depth)
    c = 2.7
    mean = c + 4 + 0.11 * asset + 0.0005 * asset**2
    surprise = rng.uniform(0.04, 0.17, n) * mean
    return dict(
        model_scope="原模型内变参",
        paper_difference="采用状态依赖的非重组二叉金融市场。每个成交历史单独定批发价，全部历史共用预算与同一个乘子。各节点的两种证券收益和现金账户张成可交易索取权，市场需求另有不可交易扰动。",
        depth=depth,
        cost=c,
        xi=1.05,
        budget=22.0,
        demand_forecast="c + 4 + 0.11 X_tau + 0.0005 X_tau^2",
        timing="Zero-interest asset jumps at binary event times before procurement; residual demand is independent of traded information conditional on the terminal history.",
    ), dict(
        financial_up_probability=p,
        financial_up_return=v,
        probability=mass,
        asset=asset,
        terminal_low=mean - surprise,
        terminal_high=mean + surprise,
    )


def forecast(a):
    return (a["terminal_low"] + a["terminal_high"]) * 0.5


def structure(d, a):
    expected = forecast(a)
    c = d["cost"]
    xi = d["xi"]
    p, stock = market(a["financial_up_probability"], a["financial_up_return"], d["depth"])
    price = 0.5 * (expected + c)
    quantity = (expected - price) / (2 * xi)
    return dict(
        distinct_conditional_forecasts=bool(len(np.unique(expected)) == len(expected)),
        complete_binary_financial_tree=bool(
            np.allclose(p, a["probability"])
            and np.allclose(stock, a["asset"])
            and np.isclose(p.sum(), 1)
        ),
        residual_demand_risk=bool(
            np.all(a["terminal_high"] > a["terminal_low"]) and np.all(a["terminal_low"] > c)
        ),
        competing_cash_requirements=bool(p @ (price * quantity) > d["budget"]),
    )


PROBLEM = "P0455"
EXTENSION = False
SCOPE = "原模型内变参"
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
