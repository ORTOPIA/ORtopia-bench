#!/usr/bin/env python3
"""P0456 · 供应商与零售商的利润分享、批发定价与容量规划问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import itertools
import numpy as np

TYPES = list(itertools.product(range(68,97),range(8,15),range(2,8),range(-4,5)))


def _draw(rng, small, medium=False):
    n, step = (13, 4) if small else (2503, 217) if medium else (1_000_003, 4999)
    ids = rng.integers(0, len(TYPES), n, dtype="i4")
    # Distinct short/long directed offsets, always less than n/2,
    # ensure each physical pair is represented once.
    endpoints=(np.arange(n)[None,:]+np.vstack((np.ones(n,dtype='i4'),rng.integers(2,n//2+1,n))))%n
    margins = rng.integers(78, 84, (2, n), dtype="u1")
    d = dict(
        markets=n,
        warehouse_offsets="Use warehouse_end[row,i] for the second endpoint paired with market i",
        price_mean=24,
        price_second_moment=676,
        moment_type_axes=[list(range(68,97)),list(range(8,15)),list(range(2,8)),list(range(-4,5))],
        demand_price_covariance="sigma * last type coordinate",
        original="Common-information profit-sharing contract, equations (3),(4),(16)-(22), positive capacity and strong Stackelberg response. All moment laws are unrestricted nonnegative joint measures with the stated five moments.",
        paper_difference="Substantive extension. A retailer negotiates with independent local suppliers. An edge is a regional facility used to fulfill orders from both incident markets. The retailer selects continuous implementable contracts under joint reservation limits; each price-to-capacity supplier/retailer response remains the original uncapacitated response. Feasibility constrains which contracts may be signed.",
        capacity="100 K_ij = 100(mu_i+mu_j)-margin_ij*(sigma_i+sigma_j). All edges have distinct physical endpoint pairs.",
        objective="Maximize summed retailer profit in (21) over the entire continuous implementable domain. The certificate uses rational feasible contracts and outward bounds over the continuum.",
    )
    return d, dict(market_type=ids, margin=margins, warehouse_end=endpoints.astype("i4"))


def structure(d, a):
    ids = a["market_type"]
    offsets = a["warehouse_end"]
    # Var(price)=100. Cov(D,P) = sd*k, |k| <= 2, hence the determinant is positive.
    return dict(
        heterogeneous_contracts=np.unique(ids).size >= 3,
        full_rank_moments=all(sd > 0 and 100 > k * k for mu, sd, f, k in TYPES),
        coupled_reservations=np.all((offsets-np.arange(len(ids)))%len(ids)>0),
        distinct_caps=np.ptp(a["margin"]) > 0 and a["margin"].shape == (len(offsets), len(ids)),
    )


PROBLEM = "P0456"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Substantive extension. A retailer negotiates with independent local suppliers. An edge is a regional facility used to fulfill orders from both incident markets. The retailer selects continuous implementable contracts under joint reservation limits; each price-to-capacity supplier/retailer response remains the original uncapacitated response. Feasibility constrains which contracts may be signed.\n单个零售商面对多个独立地区供应商；相邻市场共享区域设施，使可签合同受到联合预留容量限制。"
RETIRED_OPTIONS = {"--single-case": "I003", "--atom-count": "1000003"}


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
