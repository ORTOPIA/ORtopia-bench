#!/usr/bin/env python3
"""P0468 · 顾客路由、服务器分配与收益学习决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from fractions import Fraction as F
import numpy as np

Q = 1 << 24


def _draw(rng, small, medium=False):
    n = 24 if small else 3072 if medium else 1000068
    scale = 8 if not small else Q // (2 * n)
    ordering = rng.permutation(n).astype("<i8")
    delta = (ordering - n // 3) * scale + 1
    # The public rate classes are assigned independently of the private permutation;
    # the evaluator draws the common reward level independently of its ordering.
    first = rng.integers(Q * 9 // 20, Q * 9 // 20 + Q // 13, size=n, dtype=np.int32)
    second = (first.astype("i8") - delta).astype("i4")
    w = (1 + (np.arange(n, dtype="i8") // 2) % 3).astype("i4")
    total = int(w.sum())
    eps = F(1, 43)
    cap = [F(total * 13, 25) + F(1, 17), F(total * 11, 20) + F(1, 19)]
    assert np.all((first > 0) & (second > 0) & (first < Q) & (second < Q)) and np.unique(delta).size == n
    d = dict(
        problem="P0468",
        classes=n,
        servers=2,
        rate_denominator=1,
        payoff_denominator=Q,
        server_rate=list(map(str, [c + eps for c in cap])),
        epsilon=str(eps),
        measurement_time=400 if small else 131071,
        start="empty",
        arrival_law="Independent homogeneous Poisson per class.",
        service_law="Independent exponential per server; FIFO after arrival marking.",
        reward_law="Independent Bernoulli by line, revealed only on completion. Distinct advantage ranks have a privately shuffled assignment to class identities; baseline reward is independently drawn.",
        scope="The printed finite-time expectation of cumulative completion reward divided by the stated observation time; source (7) and (8) apply. The long-run interpretation is reported separately.",
        paper_difference="Two heterogeneous servers share traffic from multiple positive-rate classes. Public causal paired learning provides the finite feasible bound. The nominal equation (1) and the auxiliary known-payoff flow upper bound are retained separately.",
        data_file="data.npz",
    )
    return d, dict(arrivals=w, unknown_line_0=first, unknown_line_1=second)


def structure(d, a):
    caps = [F(x) - F(d["epsilon"]) for x in d["server_rate"]]
    z = a["unknown_line_0"] - a["unknown_line_1"]
    return dict(
        competing_servers=max(caps) < int(a["arrivals"].sum()) < sum(caps),
        multiple_classes=np.ptp(a["arrivals"]) > 0,
        private_preferences=z.min() < 0 < z.max() and np.unique(z).size == d["classes"],
    )


PROBLEM = "P0468"
EXTENSION = False
SCOPE = "The printed finite-time expectation of cumulative completion reward divided by the stated observation time; source (7) and (8) apply. The long-run interpretation is reported separately."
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
