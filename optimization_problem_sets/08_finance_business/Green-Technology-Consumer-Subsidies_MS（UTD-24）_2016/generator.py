#!/usr/bin/env python3
"""P0473 · 考虑供应商自主定价的消费者补贴期望支出最小化问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

COUNT = 1000003

METHOD = "green_subsidy_supplier_equilibrium_and_strong_convex_dual"

Q = 1 << 20

SCOPE = "geographic_market_subsidies_with_overlapping_expected_adoption_targets"


def _draw(rng, smoke, medium=False):
    n = 17 if smoke else 4099 if medium else COUNT
    arrays = dict(
        intercept_ticks=(90 * Q + 16 * rng.permutation(n)).astype("<i4"),
        unit_cost=rng.integers(6, 9, n, dtype="u1"),
        shock_linear=rng.integers(8, 25, n, dtype="u1"),
        shock_quadratic=rng.integers(4, 13, n, dtype="u1"),
        quota_ticks=rng.integers(220 * Q, 274 * Q + 1, n, dtype="<i4"),
    )
    data = dict(
        markets=n,
        subsidy_decisions=n,
        coverage_rows=n,
        price_quantity_scale=Q,
        noise_scale=32,
        scope=SCOPE,
        method=METHOD,
        demand="For uniform U, shock=a*(U-1/2)+b*(U^2-1/3). Sales are min(stock,max(0,A-price+rebate+shock)). All prices and quantities are nonnegative.",
        objective="Minimize total per-unit consumer rebate times market expected sales, anticipating each supplier choosing price and stock to maximize its own expected revenue minus production cost.",
        coverage="Row i requires the expected sales at market i plus those at (i+1) mod n to meet quota_ticks[i] / 2^20.",
        paper_differences="The single consumer subsidy, supplier and adoption target become distinct geographic prices, quantities and subsidies with overlapping two-market adoption targets. The nominal demand is specialized to affine and nonnegative physical realized demand is enforced at extreme prices. The positive interior supplier optimum of the original additive model is preserved for every subsidy in each market.",
    )
    return data, arrays


def structure(d, a):
    n = d["markets"]
    q = d["price_quantity_scale"]
    tick = a["intercept_ticks"]
    return dict(
        overlapping_quota_cycle=n > 2 and d["coverage_rows"] == d["subsidy_decisions"] == n,
        heterogeneous_intercepts=bool(np.unique(tick).size == n),
        asymmetric_demand=bool(
            np.all(a["shock_linear"] > 0)
            and np.all(a["shock_quadratic"] > 0)
            and np.ptp(a["shock_quadratic"]) > 0
        ),
        coverage_pressure=bool(
            np.all(a["quota_ticks"] > tick + np.roll(tick, -1)) and np.ptp(a["quota_ticks"]) > 0
        ),
    )


PROBLEM = "P0473"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "The single consumer subsidy, supplier and adoption target become distinct geographic prices, quantities and subsidies with overlapping two-market adoption targets. The nominal demand is specialized to affine and nonnegative physical realized demand is enforced at extreme prices. The positive interior supplier optimum of the original additive model is preserved for every subsidy in each market."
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
