#!/usr/bin/env python3
"""P0472 · 生产商合同菜单设计与销售商信息获取决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 23 if smoke else 4099 if medium else 1_000_003
    w = (1 + rng.permutation(n)).astype("<i4")
    d = dict(
        technology_bands=n,
        independent_menu_intervals=n + 2,
        mean=10,
        prior_sigma="3",
        noise_sigma="1/2",
        unit_cost="1",
        emergency_cost=f"{int(rng.integers(19,26))}/10",
        salvage=f"{int(rng.integers(2,6))}/10",
        effort_initial_marginal="1/15",
        effort_base_curvature="1/12",
        technology_scale=4 * n,
        source_cost_function="Information effort e=1-sigma. G(0)=0, Gprime(0)=1/15, Gsecond(e)=1/12+curvature_ticks[j]*6*u*(1-u)/(4*N) for j=floor(N*e), u=N*e-j. Gamma(sigma)=G(1-sigma). Each genuine precision band has its own positive curvature intensity and the second derivative is continuous.",
        scope="Original P2 for all measurable continuous-type Gaussian menus satisfying global IC1, unrestricted fixed transfers, global acquisition response IC2, nonnegative commission and participation.",
        paper_difference="Symmetric unit overage and underage costs, a smooth C2 convex piecewise information technology and the specified nondegenerate demand variances instantiate the original data. The seller retains all precision, effort and reporting deviations. The native menu block is a subset of the full infinite-dimensional decision space.",
    )
    return d, dict(curvature_ticks=w)


def structure(d, a):
    n = d["technology_bands"]
    w = a["curvature_ticks"]
    return dict(
        heterogeneous_bands=bool(n > 2 and np.array_equal(np.sort(w), np.arange(1, n + 1))),
        smooth_curvature=bool(
            d["technology_scale"] == 4 * n and np.any(np.diff(w) > 0) and np.any(np.diff(w) < 0)
        ),
        endogenous_precision=d["noise_sigma"] != "0"
        and d["prior_sigma"] != d["noise_sigma"]
        and d["effort_initial_marginal"] != "0",
        continuous_menu=d["independent_menu_intervals"] == n + 2,
    )


PROBLEM = "P0472"
EXTENSION = False
SCOPE = "Original P2 for all measurable continuous-type Gaussian menus satisfying global IC1, unrestricted fixed transfers, global acquisition response IC2, nonnegative commission and participation."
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
