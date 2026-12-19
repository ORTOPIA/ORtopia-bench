#!/usr/bin/env python3
"""P0537 · Parallel-Bayesian-Global-Optimization

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

H = 16

SCOPE = "full_continuous_deterministic_black_box_minimum"


def _draw(rng, smoke, medium=False):
    n = 96 if smoke else 4099 if medium else 1_000_003
    d = dict(
        pairs=n,
        resource=2 * n // 5,
        batch=4,
        query_budget=16 if smoke else 64 if medium else 256,
        variables=2 * n,
        constraints=n + 1,
        observations_prior_to_search=0,
        public_coefficient_envelopes=[40, 40, 60],
        surrogate_standard_deviation=[13, 13, 22],
        design_witness_scale=H,
        domain="Nonnegative continuous design allocations (u_i,v_i), pair capacities u_i+v_i<=1, shared budget sum(u_i+v_i)<=K.",
        mean="Two heterogeneous linear costs per site plus public coupling times u_i*v_(i+1 mod n).",
        prior="Centered GP with independent feature weights for u_i, v_i, and u_i*v_(i+1), of standard deviations 13,13,22. It is a search prior. The frozen realization uses bounded rounded normal residuals; an exact cancellation of a ring-edge coefficient is adjusted by one unit so every neighboring pair interacts.",
        scope=SCOPE,
        source_difference="Retains the continuous outer deterministic objective and noiseless scalar parallel-batch interface. Changes the synthetic low-rank affine realization to a connected, nonlinear full-rank interaction field. Public uniform coefficient envelopes are supplied for certified bounds, with the realized coefficients held by a separate value provider. The search restricts proposed designs to dyadic coordinates; the bound covers the entire original continuous feasible domain.",
        evaluation_budget_difference="The query budget is consumed in synchronous batches of four, allowing new decisions to use the results of earlier experiments.",
    )
    a = dict(
        linear=rng.integers(-208, -127, (n, 2), dtype="i2"),
        coupling=rng.integers(-24, 25, n, dtype="i2"),
    )
    return d, a


def structure(d, a):
    n = d["pairs"]
    return dict(
        shared_capacity=0 < d["resource"] < n,
        full_feature_count=a["linear"].shape == (n, 2) and a["coupling"].shape == (n,),
        heterogeneous_costs=bool(np.all(np.ptp(a["linear"], axis=0) > 0) and np.ptp(a["coupling"]) > 0),
        hidden_oracle="residual" not in a
        and d["observations_prior_to_search"] == 0
        and 0 < d["query_budget"] < n,
        synchronous_observations=d["batch"] > 1 and d["query_budget"] % d["batch"] == 0,
    )


def generate_oracle(secret_rng, d, a):
    """Build a separate, privately seeded oracle realization."""
    n = d["pairs"]
    theta = np.stack(
        [
            np.clip(np.rint(secret_rng.normal(0, sd, n)), -limit, limit).astype("i2")
            for sd, limit in zip(d["surrogate_standard_deviation"], d["public_coefficient_envelopes"])
        ]
    )
    theta[2, theta[2] == -a["coupling"]] += 1
    if np.any(theta[2] + a["coupling"] == 0) or np.any(
        np.abs(theta) > np.asarray(d["public_coefficient_envelopes"])[:, None]
    ):
        raise ValueError("Invalid private field or disconnected interaction graph")
    return dict(residual=theta)


PROBLEM = "P0537"
EXTENSION = False
SCOPE = "full_continuous_deterministic_black_box_minimum"
DIFFERENCE = "Retains the continuous outer deterministic objective and noiseless scalar parallel-batch interface. Changes the synthetic low-rank affine realization to a connected, nonlinear full-rank interaction field. Public uniform coefficient envelopes are supplied for certified bounds, with the realized coefficients held by a separate value provider. The search restricts proposed designs to dyadic coordinates; the bound covers the entire original continuous feasible domain.\n采用相连的非线性函数、每批四次标量观测和连续域系数界。贝叶斯搜索用于选择观测位置；界针对固定函数在完整连续域的最小值。"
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
