#!/usr/bin/env python3
"""P0465 · 零售商每期应定什么价、把库存补到多少？

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from fractions import Fraction as F
import numpy as np


def _draw(rng, smoke, medium=False):
    w, v = map(int, rng.integers([2, 4], [5, 8]))
    d = dict(
        problem="P0465",
        periods=17 if smoke else 2917 if medium else 1000037,
        initial_stock=str(F(int(rng.integers(160, 290)), 1000)),
        fixed_order=str(F(int(rng.integers(381, 536)), 1000)),
        unit_order=str(F(int(rng.integers(14, 22)), 100)),
        holding_base="1/100",
        holding_breaks=["-1/3", "0", "4/3"],
        holding_left_slope="-5/2",
        holding_slope_jumps=["9/10", "91/50", "7/20"],
        demand_coefficients=["11/10", "3/10", "9/20"],
        noise_halfwidth="7/100",
        noise_centers=["-9/100", "0", "9/100"],
        noise_weights=[w, v, w],
        public_price_interval=["0", "1"],
        public_demand_range=["19/100", "63/50"],
        public_feature_map=["1", "p", "p^2"],
        scope="Full finite-horizon expected average profit over all nonanticipative prices and order-up-to quantities subject to the source inventory balance. Unknown demand and noise are hidden from the executed policy.",
        paper_difference="Synthetic nonlinear member of the parametric demand family, overlapping continuous noise mixture, convex asymmetric holding and backlogging cost, and an undiscounted finite horizon. The online reward problem is bounded directly. The paper-specific regret algorithm and its s,S benchmark are not used as the objective.",
    )
    nums = [
        d["initial_stock"],
        d["fixed_order"],
        d["unit_order"],
        d["holding_base"],
        d["holding_left_slope"],
        d["noise_halfwidth"],
        *d["holding_breaks"],
        *d["holding_slope_jumps"],
        *d["demand_coefficients"],
        *d["noise_centers"],
    ]
    return d, dict(
        rational_primitives=np.array([[F(x).numerator, F(x).denominator] for x in nums], "<i8"),
        noise_mass=np.array(d["noise_weights"], "<i8"),
        horizon=np.array([d["periods"]], "<i8"),
    )


def structure(d, a):
    x, y, z = map(F, d["demand_coefficients"])
    h = F(d["noise_halfwidth"])
    c = list(map(F, d["noise_centers"]))
    return dict(
        nonlinear_demand=y > 0 and z > 0 and x - y - z + c[0] - h > 0,
        reorder_costs=F(d["fixed_order"]) > 0 and F(d["unit_order"]) > 0,
        continuous_overlapping_mixture=c[0] < 0 < c[-1]
        and all(0 < q - p < 2 * h for p, q in zip(c, c[1:]))
        and min(a["noise_mass"]) > 0,
    )


PROBLEM = "P0465"
EXTENSION = False
SCOPE = "Full finite-horizon expected average profit over all nonanticipative prices and order-up-to quantities subject to the source inventory balance. Unknown demand and noise are hidden from the executed policy."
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
