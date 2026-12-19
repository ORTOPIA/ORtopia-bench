#!/usr/bin/env python3
"""P0513 · 持续努力的承诺效用控制与激励支付

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

S = 1000000

SCOPE = "unequal_discount_general_contracts_shared_promise_capital_extension"


def _draw(rng, smoke, medium=False):
    n = 96 if smoke else 4096 if medium else 1_000_004
    d = dict(
        projects=n,
        variables=n,
        constraints=n,
        money_unit=S,
        principal_discount=1,
        agent_discount=2,
        effort_intensity=7,
        baseline_intensity=5,
        scope=SCOPE,
        source_difference="Substantive multi-project extension. Every project retains the general continuous-time Poisson principal-agent contract, adapted nonnegative payments, arbitrary stopping, and obedience against all predictable hidden efforts. Each pair of neighboring projects uses the same facility for its initial promised utilities, and facilities overlap around a cycle. The objective is average principal value, including the original baseline salvage at termination.",
        cost="Two times the per-arrival reservation bonus beta, so beta=c/(7-5), and the reference promise 5*beta/2 is strictly greater than beta.",
        capacities="Initial utility w_i plus w_(i+1 mod N) cannot exceed cap_i. Contracts are individually adapted to their observed project arrivals; promises are coordinated centrally at issuance.",
    )
    beta = rng.choice(np.array([800000, 1600000], "i4"), n)
    revenue = 5 * beta + rng.permutation(n).astype("i4")
    cap = rng.integers(1100000, 1400001, n, dtype="i4")
    return d, dict(beta=beta, cap=cap, revenue=revenue)


def structure(d, a):
    beta = a["beta"].astype(np.int64)
    return dict(
        different_discounts=d["principal_discount"] != d["agent_discount"],
        effort_matters=d["effort_intensity"] > d["baseline_intensity"] > 0
        and bool(np.all(a["revenue"] >= d["baseline_intensity"] * beta)),
        heterogeneous_incentives=bool(
            np.ptp(beta) > 0 and np.ptp(a["cap"]) > 0 and np.ptp(a["revenue"] - 5 * beta) > 0
        ),
        overlapping_capacity=bool(
            len(beta) > 2 and np.all(a["cap"] > 0) and np.all(a["cap"] < beta + np.roll(beta, -1))
        ),
    )


PROBLEM = "P0513"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Substantive multi-project extension. Every project retains the general continuous-time Poisson principal-agent contract, adapted nonnegative payments, arbitrary stopping, and obedience against all predictable hidden efforts. Each pair of neighboring projects uses the same facility for its initial promised utilities, and facilities overlap around a cycle. The objective is average principal value, including the original baseline salvage at termination.\nunequal_discount_general_contracts_shared_promise_capital_extension\n不同折现率的连续时间激励合同扩为多项目，相邻项目共用初始承诺资金额度。全域界覆盖原到达历史下的适应合同；按所有项目的平均委托人收益评价。"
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
