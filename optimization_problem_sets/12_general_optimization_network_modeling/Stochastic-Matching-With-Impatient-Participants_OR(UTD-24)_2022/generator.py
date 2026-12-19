#!/usr/bin/env python3
"""P0059 · 持续到达与耐心流失下的长期配对

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

RATE = 2**17


def _draw(rng, smoke, medium=False):
    d = 6 if smoke else 132 if medium else 1440
    arrival = (
        rng.integers(760, 3100, d, dtype="i4")
        if medium
        else (
            rng.integers(70, 285, d, dtype="i4")
            if not smoke
            else rng.integers(10000, 41000, d, dtype="i4")
        )
    )
    mu = rng.choice(np.array([1, 2, 4, 8], "i2"), size=d)
    rewards = rng.integers(4, 116, (d, d), dtype="i2")
    rewards = np.triu(rewards) + np.triu(rewards, 1).T
    return dict(
        types=d,
        rate_denominator=RATE,
        objective="Original long-run expected match reward per unit time, with unlimited pool and all event-time nonanticipating policies.",
        scope="Dense symmetric rewards including same-type pairs, independent positive Poisson arrivals, independent type-specific exponential patience, no occupancy cap and no limit on simultaneous disjoint pairs.",
        paper_difference="Synthetic dense payoff and rational heterogeneous rate data. Policy restrictions are used only for a lower bound, and a Poisson domination inequality is used only for an upper bound. Neither changes the input matching system.",
    ), dict(arrival=arrival, patience=mu, rewards=rewards)


def dimensions(d):
    n = d["types"]
    states = n * (n + 1) // 2
    # For each |s|=2, include wait and match. Every next external event takes
    # either post-action population (2 or 0) to 1 or 3, never back to |s|=2.
    return dict(
        original_two_person_reachable_states=states,
        original_independent_balance_rows=states,
        original_occupation_variables_lower_bound=2 * states,
        original_state_space="countably infinite",
        restricted_occupation_variables=1 + 2 * n + n * n,
        restricted_occupation_constraints=1 + 2 * n + n * n,
    )


def structure(d, a):
    R = a["rewards"]
    m = dimensions(d)
    n = d["types"]
    return dict(
        dense_nonconstant_symmetric=bool(np.array_equal(R, R.T) and np.all(R > 0) and np.ptp(R) > 5),
        every_self_pair_profitable=bool(np.all(R.diagonal() > 0)),
        heterogeneous_individuals=bool(np.ptp(a["arrival"]) > 0 and np.ptp(a["patience"]) > 0),
        all_original_actions_reachable=bool(np.all(a["arrival"] > 0) and np.all(a["patience"] > 0)),
        no_ring_support=bool(np.all(np.sum(R > 0, axis=1) > 3)),
        distinct_type_reward_profiles=bool(np.unique(R, axis=0).shape[0] == n),
    )


PROBLEM = "P0059"
EXTENSION = False
SCOPE = "Dense symmetric rewards including same-type pairs, independent positive Poisson arrivals, independent type-specific exponential patience, no occupancy cap and no limit on simultaneous disjoint pairs."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--type-ring": None, "--types": "1000004"}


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
