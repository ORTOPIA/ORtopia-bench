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
    w=rng.integers(1,16,n,dtype="i4")
    # Some classes can use all stations, others only a pair.
    mask=np.ones((n,3),dtype=bool)
    omit=rng.integers(0,4,n)
    omit[:4]=np.arange(4)
    i=np.flatnonzero(omit<3)
    mask[i,omit[i]]=False
    shared=(6*w//mask.sum(1))
    traffic=(shared[:,None]*mask).sum(axis=0)
    eps=F(1,43)
    cap=[F(int(t)*11,60) for t in traffic]
    d = dict(
        problem="P0468",
        classes=n,
        servers=3,
        rate_denominator=1,
        payoff_denominator=Q,
        server_rate=list(map(str, [c + eps for c in cap])),
        epsilon=str(eps),
        measurement_time=400 if small else 131071,
        start="empty",
        arrival_law="Independent homogeneous Poisson per class.",
        service_law="Independent exponential per server; FIFO after arrival marking.",
        reward_law="Independent Bernoulli by line, revealed only on completion. Only eligible edges in skill are valid; unknown_line_j/Q contains private probabilities.",
        scope="The printed finite-time expectation of cumulative completion reward divided by the stated observation time; source (7) and (8) apply. The long-run interpretation is reported separately.",
        paper_difference="Three skill-restricted heterogeneous servers share traffic from multiple positive-rate classes. Public causal paired learning provides the finite feasible bound. The nominal equation (1) and the auxiliary known-payoff flow upper bound are retained separately.",
        data_file="data.npz",
    )
    return d, dict(arrivals=w, skill=mask)


def generate_oracle(rng,d,a):
    return {f"unknown_line_{j}":rng.integers(Q//10,Q*9//10,d["classes"],dtype="i4") for j in range(d["servers"])}


def structure(d, a):
    caps = [F(x) - F(d["epsilon"]) for x in d["server_rate"]]
    return dict(
        competing_servers=max(caps) < int(a["arrivals"].sum()) < sum(caps),
        multiple_classes=np.ptp(a["arrivals"]) > 0,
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
