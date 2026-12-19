#!/usr/bin/env python3
"""P0458 · 到达对象探测、接受与拒绝决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    T, H, P, n, k = (7, 3, 2, 4, 4) if small else (57, 17, 12, 8, 4) if medium else (258, 98, 73, 12, 6)
    Q = 32
    D = 64
    public = 1 + rng.multinomial(D - n, np.ones(n) / n)
    sub = np.array([1 + rng.multinomial(Q - k, rng.dirichlet(np.full(k, 2.0))) for _ in range(n)])
    rewards = []
    for j in range(n):
        neg = 1 + j % (k - 1)
        rewards.append(
            sorted(
                [
                    *map(int, -rng.choice(np.arange(1, 71), size=neg, replace=False)),
                    *map(int, rng.choice(np.arange(1, 95), size=k - neg, replace=False)),
                ]
            )
        )
    rewards = np.asarray(rewards, dtype="int32")
    public_trace = rng.choice(n, size=T, p=public / D)
    return dict(
        horizon=T,
        hires=H,
        probes=P,
        types=n,
        subtypes=k,
        public_denominator=D,
        subtype_denominator=Q,
        conditional_objective="Maximum expected reward given the frozen future public types, with subtypes hidden until probing. The native minimization minimizes the Bellman supersolution at the initial state.",
        algorithm2_objective="Realized online reward on the independent hidden outcome tape. Per-period LP (7) uses unconditional t*p before seeing the current public type. The trace records an actual optimizing first/second stage action.",
        paper_difference="Synthetic dyadic public and subtype probabilities, integer rewards, fixed realization for reporting. The archive selects one admissible way to break genuine score ties; report the realized path separately from the conditional Offline value.",
    ), dict(
        public=public.astype("int32"),
        sub=sub.astype("int32"),
        rewards=rewards,
        public_trace=public_trace.astype("int32"),
    )


def generate_oracle(rng,d,a):
    # Public trace is stipulated by the conditional benchmark. For the
    # separate online experiment both type and subtype unfold causally.
    def subtype(tape):
        return np.array([rng.choice(d['subtypes'],p=a['sub'][j]/d['subtype_denominator']) for j in tape],dtype='i4')
    online=rng.choice(d['types'],size=d['horizon'],p=a['public']/d['public_denominator'])
    return dict(sub_trace=subtype(a['public_trace']),online_public=online,online_sub=subtype(online))


def structure(d, a):
    r, q = a["rewards"], a["sub"]
    return dict(
        scarce_hire_and_probe=0 < d["probes"] < d["horizon"] and 0 < d["hires"] < d["horizon"],
        multi_point_support=d["subtypes"] >= 4 and bool(np.all(np.diff(r, axis=1) > 0)),
        positive_type_and_subtype_masses=bool(
            np.all(q > 0)
            and np.all(a["public"] > 0)
            and np.all(q.sum(1) == d["subtype_denominator"])
            and a["public"].sum() == d["public_denominator"]
        ),
        heterogeneous_laws=len(np.unique(np.c_[q, r], axis=0)) == d["types"],
        mixed_rewards_every_type=bool(np.all(r[:, 0] < 0) and np.all(r[:, -1] > 0)),
        valid_public_tape=len(a['public_trace'])==d['horizon'] and bool(np.all((a['public_trace']>=0)&(a['public_trace']<d['types']))),
        no_initial_values_or_policy=not any(
            k in a for k in ("state_values", "policy", "basis", "start", "solution")
        ),
    )


PROBLEM = "P0458"
EXTENSION = False
SCOPE = "两类稀缺资源的随机探测"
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
