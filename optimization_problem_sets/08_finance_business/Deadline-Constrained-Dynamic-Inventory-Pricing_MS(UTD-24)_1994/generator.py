#!/usr/bin/env python3
"""P0445 · 库存商品销售定价问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    pid = "P0445"

    def draw(lo, hi):
        return int(rng.integers(lo, hi))

    q = (
        (7 if pid == "P0445" else 9)
        if small
        else draw(2000, 3700) if medium else 1_000_000 + draw(1800, 17000)
    )
    horizon = 5 if small else 80 if medium else draw(17000, 22000)
    lam = (5 if pid == "P0445" else 7) if small else draw(142, 184)
    d = dict(
        problem=pid,
        inventory=q,
        horizon=horizon,
        arrival_rate=lam,
        scope="Original single-stock continuous-time nonanticipating posted-price problem. Every observed sale consumes one unit, valuation and future arrivals remain unknown, and exhausted stock earns no further revenue.",
    )
    if pid == "P0445":
        d.update(
            inverse_demand_coefficients=[draw(38, 66), draw(64, 96), draw(18, 37)],
            paper_difference="Synthetic strictly decreasing, unbounded inverse price C*(1/sqrt(a)-1)+B*(1-a)+D*(1-a^2). Its strictly concave bounded revenue and null price satisfy the regular demand hypotheses. All normalized intensities in [0,1] are available.",
        )
    else:
        # Incremental slopes alternate independently on adjacent intervals:
        # the quantile is continuous strictly decreasing, with neither a uniform
        # valuation law nor an imposed concavity assumption on expected revenue.
        steps = [draw(2, 7) if i % 2 == 0 else draw(7, 16) for i in range(24)]
        values = [sum(steps)]
        for s in steps:
            values.append(values[-1] - s)
        d.update(
            quantile_prices=values,
            paper_difference="The known i.i.d. valuation law has piecewise-constant strictly positive density on a bounded support, with a continuous, strictly decreasing nonuniform inverse quantile. All purchasing probabilities remain available.",
        )
    arr = {
        "inputs": np.asarray([q, horizon, lam], dtype="i8"),
        "demand_coefficients": np.asarray(
            d.get("inverse_demand_coefficients", d.get("quantile_prices")), dtype="i4"
        ),
    }
    return d, arr


def structure(d, a):
    q, t, rate = a["inputs"]
    c = a["demand_coefficients"]
    result = dict(nontrivial_stock=1 < q < t * rate, positive_arrivals=rate > 1)
    if "quantile_prices" in d:
        result["nonuniform_decreasing_quantile"] = (
            c[-1] == 0 and np.all(np.diff(c) < 0) and np.ptp(np.diff(c)) > 0
        )
    else:
        result["nonlinear_inverse_demand"] = len(c) == 3 and np.min(c) > 0
    return result


PROBLEM = "P0445"
EXTENSION = False
SCOPE = "Original single-stock continuous-time nonanticipating posted-price problem. Every observed sale consumes one unit, valuation and future arrivals remain unknown, and exhausted stock earns no further revenue."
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
