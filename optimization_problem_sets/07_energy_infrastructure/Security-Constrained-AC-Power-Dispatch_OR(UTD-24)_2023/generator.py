#!/usr/bin/env python3
"""P0104 · 考虑设备故障响应的电网交流运行安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    if small:
        n=5
        order=rng.permutation(n)
        f=np.r_[order,order[:3]]
        t=np.r_[np.roll(order,1),np.roll(order,2)[:3]]
        trafo=np.zeros(len(f),dtype=bool)
        trafo[[2,6]]=True
        gen=rng.choice(n,size=4,replace=False)
        bg=np.array([-1,-1,-1,rng.integers(4)])
        br=np.array([-1,2,0,-1])
        K=3
    else:
        nr, nc = (6, 8) if medium else (16, 20)
        n = nr * nc
        grid = rng.permutation(n).reshape(nr, nc)
        r, c = np.indices(grid.shape)
        f = np.tile(grid.ravel(), 3)
        t = np.r_[
            grid[r, (c + 1) % nc].ravel(),
            grid[(r + 1) % nr, c].ravel(),
            grid[(r + 1) % nr, (c + 1) % nc].ravel(),
        ]
        trafo = rng.random(len(f)) < 0.20
        gen = rng.choice(n, size=30 if medium else 202, replace=False)
        K = 12 if medium else 144
        br = np.r_[-1, rng.choice(len(f), 2 * K // 3, replace=False), np.full(K // 3, -1)]
        bg = np.r_[np.full(2 * K // 3 + 1, -1), rng.choice(len(gen), K // 3, replace=False)]
    ng = len(gen)
    e = len(f)
    R = rng.uniform(0.026, 0.075, e)
    X = rng.uniform(0.16, 0.28, e)
    tap = np.ones(e, dtype=complex)
    tap[trafo] = rng.uniform(0.965, 1.035, trafo.sum()) * np.exp(
        1j * rng.uniform(-0.024, 0.024, trafo.sum())
    )
    alpha = rng.uniform(0.45, 1.4, ng)
    alpha /= alpha.sum()
    demand = rng.uniform(0.18, 0.47, n)
    qload = rng.uniform(0.03, 0.11, n)
    pcap = rng.uniform(0.78, 1.55, ng)
    if small:
        pcap=rng.uniform(1.02,1.5,ng)
    return dict(
        nodes=n,
        states=K + 1,
        model_scope="Paper SC-ACOPF (2.1), exact nonlinear AC equations, no smoothing.",
        paper_difference="Synthetic connected meshed grid; each production contingency removes one generator, line or transformer. Unlike the frozen checker that supplies delta as input, the signed common AGC adjustment is optimized as in the paper (p. 5). Rectangular phasors are an exact coordinate change. All costs are convex piecewise linear.",
    ), dict(
        f=f.astype("i4"),
        t=t.astype("i4"),
        transformer=trafo,
        generator_bus=gen.astype("i4"),
        offline_branch=br.astype("i4"),
        offline_generator=bg.astype("i4"),
        demand=demand,
        qload=qload,
        y=1 / (R + 1j * X),
        tap=tap,
        bsh=rng.uniform(0.003, 0.018, e),
        rating=rng.uniform(0.30, 0.78, e),
        vlo=rng.uniform(0.955, 0.978, n),
        vhi=rng.uniform(1.024, 1.046, n),
        pcap=pcap,
        qlo=-rng.uniform(0.17, 0.47, ng),
        qhi=rng.uniform(0.20, 0.48, ng),
        alpha=alpha,
        c1=rng.uniform(0.85, 1.65, ng),
        c2=rng.uniform(2.2, 3.4, ng),
        kink=rng.uniform(0.31, 0.59, ng) * pcap,
    )


def structure(d, a):
    n = d["nodes"]
    off = np.r_[
        a["offline_branch"][1:][a["offline_branch"][1:] >= 0],
        len(a["f"]) + a["offline_generator"][1:][a["offline_generator"][1:] >= 0],
    ]
    non_gen = np.ones(n, dtype=bool)
    non_gen[a["generator_bus"]] = False
    checks = dict(
        one_physical_outage_per_state=bool(
            np.all((a["offline_branch"][1:] >= 0) ^ (a["offline_generator"][1:] >= 0))
            and len(set(off)) == d["states"] - 1
        ),
        lossy_transfers_required_for_zero_imbalance=bool(
            a["y"].real.min() > 0 and a["demand"][non_gen].sum() > 0
        ),
        nonunit_transformers=bool(
            a["transformer"].any()
            and (~a["transformer"]).any()
            and np.all(np.abs(a["tap"][a["transformer"]] - 1) > 1e-12)
        ),
        bounded_clipped_response=bool(
            np.all(a["alpha"] > 0)
            and np.all(a["pcap"] > a["kink"])
            and np.all(a["qlo"] < 0)
            and np.all(a["qhi"] > 0)
        ),
        distinct_marginal_costs=bool(np.all(a["c2"] > a["c1"])),
        positive_load_and_finite_ratings=bool(np.all(a["demand"] > 0) and np.all(a["rating"] > 0)),
    )
    if len(a["pcap"]) > 1:
        threshold = 0.5 * a["pcap"] / a["alpha"]
        signal = np.median(threshold)
        available = 0.5 * a["pcap"] + signal * a["alpha"]
        checks["one_response_signal_can_saturate_only_part_of_the_fleet"] = bool(
            np.any(available > a["pcap"]) and np.any(available < a["pcap"])
        )
    return checks


PROBLEM = "P0104"
EXTENSION = False
SCOPE = "Paper SC-ACOPF (2.1), exact nonlinear AC equations, no smoothing."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1026"}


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
