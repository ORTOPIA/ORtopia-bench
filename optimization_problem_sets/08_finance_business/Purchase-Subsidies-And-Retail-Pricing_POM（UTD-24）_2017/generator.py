#!/usr/bin/env python3
"""P0441 · 产品采购补贴、销售定价与分销数量决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
import numpy as np


def regions(labels):
    return sparse.csr_matrix(
        (np.ones(len(labels)), (labels, np.arange(len(labels)))),
        shape=(int(labels.max()) + 1, len(labels)),
    )


def response(a, rate):
    A, B, c = a["A"], a["B"], a["cost"]
    k = c - rate
    # Maximize the optimized newsvendor margin by bisection on its
    # envelope derivative. CDF 1-(1-x/U)^alpha, U=(A-B*p)*exp(-rho*p).
    alpha,rho=a['alpha'],a['rho']
    low,high=c.copy(),A/B
    for _ in range(50):
        p=(low+high)/2
        z=(k/p)**(1/alpha)
        sales_ratio=(1-z**(alpha+1))/(alpha+1)
        margin=p*sales_ratio-k*(1-z)
        deriv=sales_ratio-(B/(A-B*p)+rho)*margin
        low=np.where(deriv>0,p,low)
        high=np.where(deriv>0,high,p)
    U=(A-B*p)*np.exp(-rho*p)
    q=U*(1-z)
    sales=U*sales_ratio
    return p, q, sales, q * rate


def _draw(rng, smoke, medium=False):
    n, g = (4, 2) if smoke else (2701, 31) if medium else (200_003, 701)
    price_scale = rng.uniform(1, 3, n)
    A = rng.uniform(2, 8, n)
    a = dict(
        A=A,
        alpha=rng.uniform(1.2,2.9,n),
        rho=rng.uniform(.1,.5,n)/price_scale,
        B=A / price_scale,
        cost=price_scale * rng.uniform(0.09, 0.42, n),
        territory=rng.permutation(np.arange(n) % g).astype("i4"),
        depot=rng.permutation(np.arange(n) % g).astype("i4"),
    )
    h, j = regions(a["territory"]), regions(a["depot"])
    _, q0, _, _ = response(a, 0)
    _, q1, _, bills = response(a, a["cost"])
    a["area_funds"] = (h @ bills) * rng.uniform(0.18, 0.53, g)
    a["storage"] = j @ q0 + (j @ (q1 - q0)) * rng.uniform(0.25, 0.72, g)
    desc = dict(
        model_scope="实质扩展",
        markets=n,
        national_budget=0.27 * float(bills.sum()),
        paper_difference="单个资助者和企业扩展为多个异质市场。各企业保留原文的内生定价与订货响应。资助者同时受中央总预算、地区预算和跨地区配送中心吞吐容量限制。",
        demand="D_i(p) survival (1-x/U_i)^alpha_i on [0,U_i] where U_i=(A_i-B_i p)*exp(-rho_i*p); p in [c_i, A_i/B_i].",
        subsidy_domain="0 <= r_i <= c_i, sponsor reimbursement policy.",
        pricing="Calibrate budgets using the optimized margin envelope derivative.",
    )
    return desc, a


def structure(d, a):
    _, q0, _, _ = response(a, 0)
    _, q1, _, bills = response(a, a["cost"])
    j = regions(a["depot"])
    return dict(
        individual_market_coefficients=bool(np.unique(a["B"]).size == len(bills)),
        full_subsidy_exceeds_shared_funds=bool(bills.sum() > d["national_budget"]),
        shared_distribution_binds_before_full_subsidy=bool(
            np.all((j @ q0 < a["storage"]) & (a["storage"] < j @ q1))
        ),
        each_pool_serves_multiple_markets=bool(
            np.min(np.bincount(a["depot"])) >= 2 and np.min(np.bincount(a["territory"])) >= 2
        ),
    )


PROBLEM = "P0441"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "单个资助者和企业扩展为多个异质市场。各企业保留原文的内生定价与订货响应。资助者同时受中央总预算、地区预算和跨地区配送中心吞吐容量限制。\n多个异质市场共同受中央预算、地区预算和配送中心吞吐容量限制；各企业仍内生决定价格和订货。"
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
