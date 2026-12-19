#!/usr/bin/env python3
"""P0487 · 库存与期末债务下的商品定价问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations


def _draw(rng, small, medium=False):
    T, Y = (7, 4) if small else (11, 5) if medium else (19, 9)
    T+=int(rng.integers(0,4))
    Y+=int(rng.integers(0,2)) if T-Y>3 else 0
    cap = float(rng.uniform(1.7, 3.4))
    debt = float(
        cap
        * (
            rng.uniform(1.2, 1.7)
            if small
            else rng.uniform(1.85, 2.45) if medium else rng.uniform(3.5, 4.4)
        )
    )
    return (
        dict(
            model_scope="原单产品有限期连续定价与期末债务正部",
            paper_difference="采用独立连续幂分布支付意愿以及连续报价，按规模设置初始库存和销售期数。按式 (2)–(3) 的末期 Bellman 边界计入末期实际销售；只保留可达且仍可能超过债务的销售历史，不设置离散价目或预先计算最优报价。",
            horizon=T,
            inventory=Y,
            price_upper=cap,
            valuation_cdf="(p/price_upper)^shape on [0, price_upper]",
            shape=float(rng.uniform(1.15,2.8)),
            debt=debt,
        ),
        {},
    )


def structure(d, a):
    cap = d["price_upper"]
    debt = d["debt"]
    Y = d["inventory"]
    T = d["horizon"]
    return dict(
        continuous_power_willingness_to_pay=bool(cap > 0 and d["shape"]>1),
        sale_and_rejection_reachable=bool(0 < 0.5 * cap < cap),
        shortfall_and_profit_both_possible=bool(0 < debt < cap * min(Y, T)),
        variable_inventory_and_debt_histories=bool(2 < Y < T - 2),
    )


PROBLEM = "P0487"
EXTENSION = False
SCOPE = "原单产品有限期连续定价与期末债务正部"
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
