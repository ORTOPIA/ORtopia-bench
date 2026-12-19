#!/usr/bin/env python3
"""P0213 · 稳态水力压力与流量安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
import numpy as np


def _draw(rng, small, medium=False):
    if small:
        n = 5
        f = np.array([0, 1, 2, 3, 0, 2, 0])
        t = np.array([1, 2, 3, 0, 4, 4, 2])
        kind = np.array([1, -1, 1, -1, 0], dtype="i1")
    else:
        nr = nc = 48 if medium else 480
        n = nr * nc
        grid = rng.permutation(n).reshape(nr, nc)
        r, c = np.indices((nr, nc))
        flat = grid.ravel()
        side = rng.choice([-1, 1], size=grid.shape)
        diag = rng.random(grid.shape) < 0.58
        f = np.r_[flat, flat, grid[diag]]
        t = np.r_[
            np.roll(grid, -1, axis=0).ravel(),
            np.roll(grid, -1, axis=1).ravel(),
            grid[(r[diag] + 1) % nr, (c[diag] + side[diag]) % nc],
        ]
        kind = np.zeros(n, dtype="i1")
        kind[grid] = 1 - 2 * ((r + c) % 2)
        for _ in range(n//16):
            i,j = int(rng.integers(nr)),int(rng.integers(nc))
            x,y=grid[i,j],grid[i,(j+1)%nc]
            kind[x],kind[y]=kind[y],kind[x]
        kind[grid[(r % 6 == 2) & (c % 6 == 2)]] = 0
    e = len(f)
    reverse = rng.random(e) < 0.5
    f, t = np.where(reverse, t, f).astype("i4"), np.where(reverse, f, t).astype("i4")
    is_res = rng.random(e) < 0.24
    if small:
        is_res[[1, 4]] = True
        is_res[[0, 2, 6]] = False
    elevation = rng.uniform(-0.00065, 0.00065, n)
    ep = np.flatnonzero(kind).astype("i4")
    sup = kind[ep] > 0
    caps = rng.uniform(2.7, 4.3, e)
    caps[is_res] = rng.uniform(.56,1.09,is_res.sum())
    qmax = np.where(sup, rng.uniform(11.5, 16.5, len(ep)), -rng.uniform(0.045, 0.17, len(ep)))
    qmin = np.where(sup, rng.uniform(0.045, 0.17, len(ep)), -rng.uniform(11.5, 16.5, len(ep)))
    if small:
        qmin[sup] = 0.0
        qmax[~sup] = 0.0
    return dict(
        nodes=n,
        arcs=e,
        resistors=int(is_res.sum()),
        terminals=len(ep),
        scope="Frozen hydraulic nomination core (2a)-(2c): signed nodal conservation, general inclined pipe and nonlinear-resistor laws, pressure, nomination and reversible arc bounds. All five supplied objective components retained.",
        paper_difference="Synthetic connected mesh and heterogeneous terminal nomination and pressure targets. Target shortfalls, injection expense, squared source/output targets and flow effort are five specified convex operating objective components. Original paper includes additional active valves, compressors and gas mixing beyond the selected archived hydraulic core.",
    ), dict(
        f=f,
        t=t,
        is_res=is_res.astype("i1"),
        c1=np.exp(elevation[f] - elevation[t]),
        loss=rng.uniform(0.077, 0.162, e),
        kind=kind,
        terminal=ep,
        pmin=rng.uniform(0.79, 0.86, n),
        pmax=rng.uniform(1.15, 1.23, n),
        qmin=qmin,
        qmax=qmax,
        capacity=caps,
        target_p=rng.uniform(0.87, 1.13, n),
        wp=rng.uniform(0.4, 2.7, n),
        target_q=np.where(sup, rng.uniform(1.4, 8.2, len(ep)), -rng.uniform(1.4, 8.2, len(ep))),
        wq=rng.uniform(0.14, 0.58, len(ep)),
        injection_price=rng.uniform(0.12, 0.91, len(ep)) * sup,
        flow_price=rng.uniform(0.025, 0.13, e),
    )


def structure(d, a):
    f, t = a["f"], a["t"]
    n = d["nodes"]
    k = a["kind"]
    R = a["is_res"].astype(bool)
    dg = np.bincount(np.r_[f, t], minlength=n)
    graph = sparse.coo_matrix((np.ones(len(f)), (f, t)), shape=(n, n)).tocsr()
    from scipy.sparse.csgraph import connected_components

    return dict(
        connected_cyclic=bool(len(f) > n and connected_components(graph, directed=False)[0] == 1),
        unique_physical_edges=bool(
            len(np.unique(np.minimum(f, t).astype("i8") * n + np.maximum(f, t))) == len(f)
        ),
        boundary_and_junctions=bool(set(k.tolist()) == {-1, 0, 1} and min(dg) >= 2),
        both_device_laws=bool(0 < R.sum() < len(f)),
        heterogeneous_grade=bool(np.any(a["c1"][~R] < 1) and np.any(a["c1"][~R] > 1)),
        boundary_alternatives=bool(
            np.min(a["qmax"] - a["qmin"]) > 0 and np.any((k[f] == k[t]) & (k[f] != 0))
        ),
        two_sided_arc_domains=bool(np.all(a["capacity"] > 0)),
        heterogeneous_objectives=bool(np.ptp(a["target_p"]) > 0.01 and np.ptp(a["target_q"]) > 1),
        no_supplied_operating_point=not any(
            k in a for k in ("flow", "pressure", "solution", "start", "witness")
        ),
    )


PROBLEM = "P0213"
EXTENSION = False
SCOPE = "Frozen hydraulic nomination core (2a)-(2c): signed nodal conservation, general inclined pipe and nonlinear-resistor laws, pressure, nomination and reversible arc bounds. All five supplied objective components retained."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--district-meters": None, "--size": "1000002"}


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
