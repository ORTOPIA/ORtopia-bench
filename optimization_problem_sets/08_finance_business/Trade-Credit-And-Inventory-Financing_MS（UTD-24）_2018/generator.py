#!/usr/bin/env python3
"""P0440 · 供应商现金与赊购定价及零售商库存融资决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
import numpy as np


def pools(labels):
    return sparse.csr_matrix(
        (np.ones(len(labels)), (labels, np.arange(len(labels)))),
        shape=(int(labels.max()) + 1, len(labels)),
    )


def _draw(rng, smoke, medium=False):
    n, g = (4, 2) if smoke else (2503, 29) if medium else (160_003, 601)
    U = rng.uniform(1, 6, n)
    a = dict(
        U=U,
        shape=rng.uniform(1.15,3.6,n),
        c=rng.uniform(0.11, 0.56, n),
        K=U * rng.uniform(0.012, 0.29, n),
        alpha_b=rng.uniform(0.04, 0.8, n),
        alpha_t=rng.uniform(0.03, 0.73, n),
        warehouse=rng.permutation(np.arange(n) % g).astype("i4"),
        portfolio=rng.permutation(np.arange(n) % g).astype("i4"),
    )
    a["stocks"] = (pools(a["warehouse"]) @ U) * rng.uniform(0.15, 0.28, g)
    a["lines"] = (pools(a["portfolio"]) @ U) * rng.uniform(0.018, 0.065, g)
    return (
        dict(
            model_scope="实质扩展",
            markets=n,
            paper_difference="单一供应商—零售商合同扩展为多市场合同组合。各市场有独立的成本、现金、违约损耗及幂生存函数需求上界。供应商的多个仓库限供，授信组合约束市场间贸易信贷本金之和。",
            unit="q,qc,qt,b,t are expressed as fractions of the actual market demand support U. The trade-credit face value equals U*(t-b).",
            source_model="Equation (7). Survival S(x)=(1-x/U)^shape on [0,U]. Integral of S from 0 to x is U*(1-(1-x/U)^(1+shape))/(1+shape).",
        ),
        a,
    )


def structure(d, a):
    n = len(a["U"])
    K = a["K"] / a["U"]
    return dict(
        heterogeneous_cash_ratio=bool(len(np.unique(K)) == n),
        heterogeneous_losses=bool(np.ptp(a["alpha_b"]) > 0 and np.ptp(a["alpha_t"]) > 0),
        shared_stock=bool(np.min(np.bincount(a["warehouse"])) >= 2),
        shared_trade_credit=bool(np.min(np.bincount(a["portfolio"])) >= 2),
        restricted_stocks=bool(np.all(a["stocks"] < 0.3 * (pools(a["warehouse"]) @ a["U"]))),
    )


PROBLEM = "P0440"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "单一供应商—零售商合同扩展为多市场合同组合。各市场有独立的成本、现金、违约损耗及幂生存函数需求上界。供应商的多个仓库限供，授信组合约束市场间贸易信贷本金之和。\n原单一供应商与零售商合同扩展为多市场组合，仓库供给和贸易授信由多个市场共享。"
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
