#!/usr/bin/env python3
"""P0485 · 双端反射工作量的平稳需求控制

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 23 if smoke else 4099 if medium else 1_000_003

    def draw(lo, hi):
        return rng.integers(lo, hi + 1, n, dtype=np.int32)

    ids = rng.permutation(n).astype("i4")
    to = np.empty(n, "i4")
    to[ids] = np.roll(ids, -1)
    # A single random Hamiltonian cycle joins the nonuniform ring.
    h = dict(
        intercept=draw(1700, 2450),
        linear=draw(850, 1150),
        curvature=draw(105, 220),
        service=draw(900, 1100),
        lead=draw(650, 1550),
        variability=draw(5, 28),
        ring=draw(9, 21),
        demand_factor=rng.uniform(.2,1.0,(n,6)),
        cross=draw(9, 21),
        next=to,
        expedite_ratio=np.sort(draw(650, 1250))[::-1].copy(),
    )
    lead_scale = 8192 if smoke or medium else 1 << 20
    market = int(827 * n)
    d = dict(
        products=n,
        workload_intervals=n,
        service_denominator=market,
        price_scale=1024,
        lead_scale=lead_scale,
        variability_scale=16,
        drift_limit=5,
        workload_variance_convention="Standard Brownian motion with the printed sigma_w coefficient.",
        scope="Original stationary reflected workload average cost (26). All price, full-utilization and Hessian coefficients of (4),(11),(12) are recomputed from the nonlinear coupled product economy.",
        paper_difference="Each product is a distinct good with a smooth inverse demand curve, own cubic revenue and two weighted cycles and a dense substitution network; all products share the same machine. The supplied per-good intercept is for its specified lead time; at other lead times it may be extended smoothly with a bounded strictly decreasing intercept. The admissible stationary drift is bounded by the original K-prime.",
        price_rate_relation="p_i=(a_i-b_i q_i-c_i q_i^2-sum_j k_ij q_j)/1024; q>=0 and p>=0. Two weighted cycles plus 40/n times the dot product demand_factor[i] @ demand_factor[j] define symmetric off-diagonal k_ij. Diagonal k_ii=0. Revenue is sum_i p_i q_i.",
    )
    return d, h


def structure(d, a):
    n = d["products"]
    j = a["next"]
    return dict(
        multiple_products=n > 3 and d["workload_intervals"] == n,
        heterogeneous_service=bool(np.ptp(a["service"]) and np.ptp(a["lead"])),
        distinct_curves=bool(np.ptp(a["intercept"]) and np.ptp(a["linear"]) and np.ptp(a["curvature"])),
        shared_machine=bool(np.all(a["service"] > 0) and d["service_denominator"] > 0),
        second_cycle=bool(
            np.array_equal(np.sort(j), np.arange(n))
            and np.any((j - np.arange(n)) % n > 1)
            and np.all(a["cross"] > 0)
            and np.all(a["ring"] > 0)
        ),
    )


PROBLEM = "P0485"
EXTENSION = False
SCOPE = "Original stationary reflected workload average cost (26). All price, full-utilization and Hessian coefficients of (4),(11),(12) are recomputed from the nonlinear coupled product economy."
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
