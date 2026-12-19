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
    a = dict(
        eta_ticks=rng.integers(12, 16, n, dtype="i2"),
        intercept_ticks=rng.integers(28, 210, n, dtype="i2"),
        own_ticks=rng.integers(52, 91, n, dtype="i2"),
        cross_ticks=rng.integers(6, 21, (4, n), dtype="i2"),
        jump=jump,
        cost_ticks=rng.choice(np.arange(24, 68, dtype="i2"), size=m, replace=False),
    )
    d = dict(
        retailers=n,
        manufacturers=m,
        products=1,
        demand_risk_sigma="1/2",
        primitive_units="a_i, H_i, c_m in sixteenths; G_ij in sixty-fourths; eta_i in sixteenths; gamma_i=2*(1-eta_i).",
        original_scope="Manufacturers choose nonnegative Cournot quantities. One wholesale price clears the unique retail equilibrium. At retail, prices are the endogenous inverse-demand outcomes, not independent controlled quotes.",
        paper_difference="The archived large uses one product. We retain it and use four heterogeneous crossed quantities per retailer on a connected regional network. Other cross effects are zero. The generated demand matrix is strictly diagonally dominant. The original asymmetric decentralized equilibrium and all nonnegative unilateral manufacturer deviations are retained.",
        certificate_semantics="For an exact clearing candidate, certify a bound on the maximum profitable unilateral deviation over all continuous wholesale prices and production quantities. A positive bound is an approximate equilibrium guarantee. The optimal residual has universal lower bound zero.",
    )
    return d, a


def structure(d, a):
    n = d["retailers"]
    cross = a["cross_ticks"]
    return dict(
        four_interactions=bool(
            cross.shape == (4, n)
            and np.all(cross > 0)
            and np.all(a["jump"] >= 2)
            and np.all(2 * a["jump"] < n)
        ),
        strict_diagonal_dominance=bool(np.all(4 * a["own_ticks"] > cross.sum(axis=0))),
        heterogeneous_markets=bool(np.ptp(a["intercept_ticks"]) > 0 and np.ptp(a["own_ticks"]) > 0),
        competing_manufacturers=bool(np.unique(a["cost_ticks"]).size == d["manufacturers"] > 1),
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
