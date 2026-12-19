#!/usr/bin/env python3
"""P0026 · 输电线路投切与发电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    if small:
        n = 3
        f = np.array([0, 1, 2])
        t = np.array([1, 2, 0])
    else:
        rows, cols = (12, 20) if medium else (128, 192)
        n = rows * cols
        grid = rng.permutation(n).reshape(rows, cols)
        r, c = np.indices(grid.shape)
        diagonal = rng.choice([-1, 1], grid.shape)
        f = np.tile(grid.ravel(), 3)
        t = np.r_[
            grid[r, (c + 1) % cols].ravel(),
            grid[(r + 1) % rows, c].ravel(),
            grid[(r + 1) % rows, (c + diagonal) % cols].ravel(),
        ]
    e = len(f)
    demand = rng.uniform(0.25, 0.63, n)
    low_cost = (np.arange(n) % 3) == 0
    r = rng.uniform(0.018, 0.075, e)
    x = rng.uniform(0.13, 0.25, e)
    tap = rng.uniform(0.966, 1.047, e) * np.exp(1j * rng.uniform(-0.035, 0.035, e))
    return dict(
        nodes=n,
        branches=e,
        theta_big_m=float((n - 1) * 0.26),
        model_scope="Guo et al., ACOTS-QC, equation (11), QC relaxation only.",
        paper_difference="Synthetic meshed network with positive resistances, non-unit complex transformers, line charging and heterogeneous loads, limits, costs and generator capacities. One unit per bus. Off-state angle switching is expressed with a gated angle variable; the active integer feasible set is identical.",
    ), dict(
        f=f.astype("i4"),
        t=t.astype("i4"),
        demand=demand,
        qload=rng.uniform(0.04, 0.19, n),
        shunt_q=rng.uniform(-0.007, 0.005, n),
        y=1 / (r + 1j * x),
        tap=tap,
        charge_f=rng.uniform(0.002, 0.016, e),
        charge_t=rng.uniform(0.002, 0.016, e),
        angle_lo=-rng.uniform(0.14, 0.25, e),
        angle_hi=rng.uniform(0.14, 0.25, e),
        rating=rng.uniform(0.18, 0.70, e),
        vlo=rng.uniform(0.94, 0.975, n),
        vhi=rng.uniform(1.025, 1.06, n),
        pcap=demand + rng.uniform(0.45, 1.3, n),
        qcap=rng.uniform(0.9, 1.4, n),
        c1=np.where(low_cost, rng.uniform(0.65, 1.0, n), rng.uniform(1.65, 2.2, n)),
        c2=rng.uniform(0.07, 0.17, n),
    )


def structure(d, a):
    n = d["nodes"]
    f, t = a["f"], a["t"]
    deg = np.bincount(np.r_[f, t], minlength=n)
    marg = a["c1"] + 2 * a["c2"] * a["demand"]
    # At nonzero transfer there is a strict active loss since the line has
    # positive resistance and the sending-end rotated cone holds. At zero
    # transfer each bus must supply its own demand. Unequal marginal costs and
    # interior dispatch rule out that local vector as a lossless optimum.
    return dict(
        meshed=bool(len(f) >= n and np.all(deg >= 2)),
        distinct_physical_edges=bool(
            len(np.unique(np.minimum(f, t).astype("i8") * n + np.maximum(f, t))) == len(f)
        ),
        strictly_lossy_lines=bool(np.all(a["y"].real > 0)),
        nonunit_transformers=bool(
            np.all(np.abs(np.abs(a["tap"]) - 1) > 1e-12) and np.ptp(np.angle(a["tap"])) > 0.001
        ),
        heterogeneous_positive_line_charging=bool(
            a["charge_f"].min() > 0 and np.ptp(a["charge_t"]) > 0.0001
        ),
        unrestricted_lossless_dispatch_unattainable=bool(
            np.ptp(marg) > 0.2 and np.all((a["demand"] > 0) & (a["demand"] < a["pcap"]))
        ),
        feasible_local_supply=bool(
            np.all(a["qload"] + abs(a["shunt_q"]) < a["qcap"]) and np.all(a["demand"] < a["pcap"])
        ),
    )


PROBLEM = "P0026"
EXTENSION = False
SCOPE = "Guo et al., ACOTS-QC, equation (11), QC relaxation only."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "66"}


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
