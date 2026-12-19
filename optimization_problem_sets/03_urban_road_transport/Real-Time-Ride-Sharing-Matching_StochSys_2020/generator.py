#!/usr/bin/env python3
"""P0019 · 乘客耐心尚未揭示时的实时网约车推荐

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

PICKUP = ((2, 4), (1, 5), (5, 1), (3, 4))

WEIGHTS = ((5, 5), (9, 1), (1, 8), (3, 6))


def _draw(rng, small, medium=False):
    depth, roots = (4, 2) if small else (10, 4) if medium else (17, 8)
    n = roots * (2**depth - 1)
    weights = np.asarray(WEIGHTS, "i2")
    pickup = np.asarray(PICKUP, "f8")
    days = np.arange(depth)[:, None]
    lam = 0.9 + 0.75 * (1 + np.sin(0.57 * days + np.array([1.5, 4.3])))
    mu = 0.2 + 0.37 * (1 + np.cos(0.33 * days + np.array([1.1, 3.4, 5.3, 0.1])))
    theta = np.array([0.12, 0.19])
    root_q = np.ones((roots, 2), dtype="i2")
    root_rate = rng.exponential(1.0, (roots, 2, 512)).cumsum(axis=-1)
    # Every finite clock is used only below this hard integrated exposure envelope.
    assert root_rate[:, :, -1].min() > theta.max() * depth * (depth + 1)
    at = np.empty((n, 2))
    clock = np.empty(n)
    rider = np.empty(n, "u1")
    mode = np.empty(n, "u1")
    for t in range(depth):
        width = roots << t
        start = width - roots
        sl = slice(start, start + width)
        # Stratify to exactly one passenger and at most one driver of each type
        # in each sampling window. These are finite paths of the original
        # Poisson processes, not a replacement probability law for objective (6).
        exists = rng.random((width, 2)) < lam[t] / (1 + lam[t])
        at[sl] = np.where(exists, t + rng.uniform(0.04, 0.41, (width, 2)), -1.0)
        clock[sl] = t + rng.uniform(0.52, 0.89, width)
        rider[sl] = rng.choice(4, width, p=mu[t] / mu[t].sum())
        mode[sl] = rng.integers(0, 2, width)
    at[:roots] = -1.0
    rider[:roots] = 0
    return dict(
        depth=depth,
        roots=roots,
        decision_nodes=n,
        leaf_paths=roots * 2**depth,
        recommendation_variables=2 * n,
        physical_constraints=3 * n,
        scope="Finite branching diagnostic of the original continuous-time pathwise model. Per node two recommend-or-reject indicators, one at-most-one row and two real-type availability rows. Each leaf is a possible exogenous arrival history. These counts describe the finite path formulation. The underlying paper problem includes all nonanticipating policies on a continuous sample space.",
        sampling="Positive-probability support stratification: each window contains one passenger and at most one arrival per driver type, branch after recommendation on hidden low/high patience. Each root has independent fixed unit-Poisson abandonment clocks, reused across all policies and continuations of that root. No distributional performance or expected-case optimality is inferred from these leaves.",
        departure="Evaluate the original common unit-rate Poisson process at the integrated state-dependent hazard; a different policy may induce different actual departure times on the same primitive path.",
    ), dict(
        passenger_time=clock,
        arrival_time=at,
        rider=rider,
        left_patience=mode,
        patience=np.array([2.0, 7.0]),
        patience_probability=np.array([0.4, 0.6]),
        weights=weights,
        pickup=pickup,
        arrival_rate=lam,
        passenger_rate=mu,
        theta=theta,
        initial_count=root_q,
        poisson_threshold=root_rate,
    )


def structure(d, a):
    roots, depth = d["roots"], d["depth"]
    alive = a["poisson_threshold"][:, :, 0] > a["passenger_time"][:roots, None] * a["theta"]
    choices = np.bincount(a["rider"], minlength=len(a["weights"])) > 0
    benefit = a["weights"][choices]
    tolerance = a["patience"]
    pickup = a["pickup"][choices]
    return dict(
        shared_decisions_before_branching=bool(depth >= 2 and len(a["rider"]) == roots * (2**depth - 1)),
        two_eligible_classes_at_a_common_root=bool(
            np.any(np.all(alive & (a["initial_count"] > 0), axis=1))
        ),
        rival_driver_preferences=bool(
            np.any(benefit[:, 0] > benefit[:, 1]) and np.any(benefit[:, 1] > benefit[:, 0])
        ),
        acceptance_varies_with_patience=bool(
            np.all(a["patience_probability"] > 0)
            and np.any((pickup > tolerance.min()) & (pickup <= tolerance.max()))
        ),
        heterogeneous_departures=bool(np.ptp(a["theta"]) > 0 and np.all(a["theta"] > 0)),
        complete_abandonment_clocks=bool(
            a["poisson_threshold"][:, :, -1].min() > a["theta"].max() * depth * (depth + 1)
        ),
    )


PROBLEM = "P0019"
EXTENSION = False
SCOPE = "Finite branching diagnostic of the original continuous-time pathwise model. Per node two recommend-or-reject indicators, one at-most-one row and two real-type availability rows. Each leaf is a possible exogenous arrival history. These counts describe the finite path formulation. The underlying paper problem includes all nonanticipating policies on a continuous sample space."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--zones": "1", "--passengers-per-zone": "1000003", "--periods": "1"}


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
