#!/usr/bin/env python3
"""P0475 · 制造商生产、零售商订货与批发定价问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, m = (7, 3) if smoke else (4099, 5) if medium else (1_000_003, 6)
    # Each direction can have a different competitive influence. Regional
    # shortcuts need not be reciprocal. The two ring neighbors ensure reachability.
    jump = rng.integers(2, min(n // 2 + 1, 45), (2, n), dtype="i2")
    p = 2 if smoke else 3 if medium else 4
    H = rng.integers(1, 5, (n, p, p), dtype='i2')
    H += H.transpose(0, 2, 1).copy()
    H[:,np.arange(p),np.arange(p)] = rng.integers(52,91,(n,p),dtype='i2')
    a = dict(
        eta_ticks=rng.integers(12,16,n,dtype="i2"),
        intercept_ticks=rng.integers(28,210,(n,p),dtype="i2"),
        own_ticks=H,
        cross_ticks=rng.integers(1,8,(4,n,p,p),dtype='i2'),
        jump=jump,
        cost_ticks=rng.integers(24,68,(m,p),dtype='i2'),
    )
    return dict(retailers=n,manufacturers=m,products=p,demand_risk_sigma="1/2",
                primitive_units="a_j,H_j,c_i,eta_j in sixteenths, G_jl in sixty-fourths. gamma_j=2*(1-eta_j).",
                block_order="Own blocks [j,p,q], cross blocks [edge,j,p,q] in order j+1,j-1,j+jump[0,j],j-jump[1,j] modulo n. Other G are zero.",
                original_scope="Vector production and wholesale prices, coupled product-retailer complementarity (10)-(13).",
                paper_difference="Synthetic sparse retailer network with full product blocks."), a


def structure(d,a):
    n,p = d['retailers'], d['products']
    H,G = a['own_ticks'],a['cross_ticks']
    diag=H.diagonal(axis1=1,axis2=2)
    return dict(
        strict_diagonal_dominance=bool(np.all(4*diag>4*(H.sum(2)-diag)+G.sum(axis=(0,3)))),
        valid_neighbors=bool(np.all(a['jump']>=2) and np.all(2*a['jump']<n)),
        product_interactions=bool(p>1 and H.shape==(n,p,p) and np.all(H>0) and np.all(H==H.transpose(0,2,1))),
        competing_manufacturers=bool(a['cost_ticks'].shape==(d['manufacturers'],p) and d['manufacturers']>1),
    )


PROBLEM = "P0475"
EXTENSION = False
SCOPE = "制造商与零售商的非对称竞争均衡"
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
