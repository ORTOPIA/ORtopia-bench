#!/usr/bin/env python3
"""P0444 · 车队车辆运输分配与空载调位决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, K, C, B, T = (2, 2, 2, 2, 3) if small else (4, 3, 3, 3, 6) if medium else (4, 3, 3, 3, 9)
    tau = rng.integers(1, 3, (n, n), dtype="i4")
    np.fill_diagonal(tau, 1)
    tau[0, 1] = 2
    tau[1, 0] = 1
    B=4
    num=np.array([rng.permutation([1,2,3,4]) for _ in range(T)])
    transition=np.stack([np.stack([rng.permutation([1,2,3,4]) for _ in range(B)]) for _ in range(T-1)])
    transition[:,1]=np.roll(transition[:,0],1,axis=1)
    supply = np.eye(2, dtype="i4") if small else rng.integers(6, 20, (K, n), dtype="i4")
    cost = rng.integers(5, 37, (T, n, n, K), dtype="i4") + 6 * tau[None, :, :, None]
    cost[:, np.arange(n), np.arange(n), :] = 0
    base = rng.integers(24, 125, (T, n, n, K, C), dtype="i4")
    by_customer = rng.integers(-21, 22, (n, n, K, C), dtype="i4")
    reward = base + by_customer[None, :, :, :, :]
    demand = rng.integers(1, 3 if small else 8, (T, B, n, n, C), dtype="i4")
    demand[:, :, np.arange(n), np.arange(n), :] = 0
    if small:
        # One common shock shifts the scarce customer class in both directions.
        # Zero demand on a lane in a tiny realization is legal.
        for t in range(T):
            demand[t, 0, 0, 1, 0] = 0
            demand[t, 1, 1, 0, 1] = 0
    desc = dict(
        periods=T,
        locations=n,
        types=K,
        customers=C,
        outcomes=B,
        probability_denominator=int(num[0].sum()),
        model_scope="Exact finite-horizon stochastic policy for customer-indexed multitype freight dispatch with multiperiod travel.",
        paper_difference="Empty self moves mean waiting. No outside-horizon earnings or salvage are added to the stated finite reward sum. Demand is observed before dispatch each day and Markov between days (initial probability_numerator[0], then transition_numerator[t,previous,next] over probability_denominator); within-day lane and customer demands follow a joint outcome. The nonanticipative scenario tree permits historical policies. For independent demands the best such policy has an equivalent deterministic Markov optimum; the validator reconstructs a feasible deterministic Markov policy.",
    )
    return desc, dict(
        travel=tau,
        probability_numerator=num,
        transition_numerator=transition,
        initial=supply,
        empty_cost=cost,
        loaded_profit=reward,
        demand=demand,
    )


def structure(d, a):
    x = a["travel"]
    r = a["loaded_profit"]
    live = ~np.eye(d["locations"], dtype=bool)
    winner = np.argmax(r[:, live], axis=2)
    return dict(
        competing_types=bool(len(np.unique(winner)) == d["types"]),
        multiple_customers=d["customers"] >= 2,
        multi_epoch_travel=bool(np.any(x == 1) and np.any(x == 2) and np.all(np.diag(x) == 1)),
        differing_demand_realizations=all(
            len(np.unique(level.reshape(d["outcomes"], -1), axis=0)) == d["outcomes"]
            for level in a["demand"]
        ),
        positive_day_masses=bool(
            np.all(a["probability_numerator"] > 0)
            and np.all(a["probability_numerator"].sum(axis=1) == d["probability_denominator"])
        ),
        sufficient_branching=bool(d["outcomes"] ** d["periods"] >= 8),
    )


PROBLEM = "P0444"
EXTENSION = False
SCOPE = "Exact finite-horizon stochastic policy for customer-indexed multitype freight dispatch with multiperiod travel."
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
