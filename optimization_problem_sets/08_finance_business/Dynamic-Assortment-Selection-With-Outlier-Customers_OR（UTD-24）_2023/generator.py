#!/usr/bin/env python3
"""P0469 · 零售商商品组合选择与顾客展示安排问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from fractions import Fraction as F
from itertools import combinations
import numpy as np


def _draw(rng, small, medium=False):
    n, K, T, B = (4, 2, 73, 1) if small else (9, 3, 4111, 13) if medium else (9, 3, 1000063, 193)
    prices = rng.integers(720, 976, n).tolist()
    d = dict(
        problem="P0469",
        periods=T,
        capacity=K,
        item_count=n,
        revenue_thousandths=prices,
        environment_count=8 if small else 16 if medium else 32,
        contamination_budget=B,
        declared_known_contamination_bound=str(F(B, T)),
        scope="The source (2) expected finite-horizon TOTE regret is bounded in every private environment for all A1/A2 contamination laws. One public policy serves all environments. Its worst-environment objective is an explicitly marked robust finite-family extension.",
        paper_difference="Multiple hidden MNL utility vectors share the same public revenues and capacity. The fitted learning policy uses singleton purchases and ordinary MNL menu maximization. The oracle objective is used only as the regret benchmark. The paper Algorithm 1 max/min and zero-denominator ambiguities are not altered or invoked.",
        data_file="data.npz",
    )
    return d, dict(
        public_r=np.array(prices, "<i4"),
        horizon_capacity_budget=np.array([T, K, B], "<i8"),
    )


def generate_oracle(rng,d,a):
    n=d['item_count']
    base=rng.integers(220,650,n)
    return dict(private_v=np.clip(base+rng.integers(-340,410,(d['environment_count'],n)),20,990))


def structure(d, a):
    n, k = d["item_count"], d["capacity"]
    return dict(
        private_utilities='utility_thousandths_private' not in d and 'private_v' not in a,
        limited_space=0 < k < n,
        positive_contamination=0 < d["contamination_budget"] < d["periods"],
    )


PROBLEM = "P0469"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Multiple hidden MNL utility vectors share the same public revenues and capacity. The fitted learning policy uses singleton purchases and ordinary MNL menu maximization. The oracle objective is used only as the regret benchmark. The paper Algorithm 1 max/min and zero-denominator ambiguities are not altered or invoked.\nThe source (2) expected finite-horizon TOTE regret is bounded in every private environment for all A1/A2 contamination laws. One public policy serves all environments. Its worst-environment objective is an explicitly marked robust finite-family extension.\n原 TOTE 遗憾在每个隐藏的 MNL 环境内计算。另要求一套公开策略覆盖有限个环境，并按最差环境的遗憾评价。"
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
