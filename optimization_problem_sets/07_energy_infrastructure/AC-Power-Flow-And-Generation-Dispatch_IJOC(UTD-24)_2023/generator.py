#!/usr/bin/env python3
"""P0176 · 交流电网的发电出力与支路潮流安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
import numpy as np


def _draw(rng, small, medium=False):
    side = 4 if small else 32 if medium else 288
    bus = rng.permutation(side * side).reshape(side, side).astype("i4")
    top, left, below, right = bus[:-1, :-1], bus[1:, :-1], bus[1:, 1:], bus[:-1, 1:]
    draw = rng.random(top.shape)
    use = draw < 0.65
    if small:
        use[:] = True
    northeast = rng.random(top.shape) < 0.5
    u = np.r_[bus[:, :-1].ravel(), bus[:-1, :].ravel(), np.where(northeast, top, left)[use]]
    v = np.r_[bus[:, 1:].ravel(), bus[1:, :].ravel(), np.where(northeast, below, right)[use]]
    count = side * side
    src = bus[:,0]
    dst = rng.permutation(bus[:,-1])
    u,v = np.r_[u,src],np.r_[v,dst]
    e = len(u)
    # Leave a sample of districts without local generators.
    districts = bus.reshape(side // 2, 2, side // 2, 2).transpose(0, 2, 1, 3).reshape(-1, 4)
    plants = np.zeros(count, dtype=bool)
    plants[districts[np.arange(len(districts)), rng.integers(0, 4, len(districts))]] = True
    plants |= rng.random(count) < 0.095
    if small:
        plants[:] = False
        plants[bus.diagonal()] = True
    empty = rng.choice(len(districts),max(1,len(districts)//14),replace=False)
    if small:
        empty = np.array([1])
    plants[districts[empty]] = False
    gens = np.flatnonzero(plants).astype("i4")
    resist = rng.uniform(0.025, 0.085, e)
    react = rng.uniform(0.095, 0.22, e)
    y = 1 / (resist + 1j * react)
    # G in the published notation is minus the positive series conductance.
    arrays = dict(
        origin=u,
        district_buses=districts,
        destination=v,
        generator_bus=gens,
        G=-y.real,
        B=-y.imag,
        rating_from=rng.uniform(0.14, 0.39, e),
        rating_to=rng.uniform(0.14, 0.39, e),
        angle_lo=-rng.uniform(0.10, 0.32, e),
        angle_hi=rng.uniform(0.10, 0.32, e),
        demand=rng.uniform(0.035, 0.105, count),
        reactive_demand=rng.uniform(0.012, 0.036, count),
        shunt_g=rng.uniform(0.0002, 0.0012, count),
        shunt_h=rng.uniform(-0.001, 0.007, count),
        vmin=rng.uniform(0.945, 0.972, count),
        vmax=rng.uniform(1.033, 1.057, count),
        pmax=rng.uniform(0.39, 0.76, len(gens)),
        qmin=-rng.uniform(0.16, 0.36, len(gens)),
        qmax=rng.uniform(0.18, 0.36, len(gens)),
        quadratic=rng.uniform(0.35, 1.3, len(gens)),
        marginal=rng.uniform(2.0, 6.0, len(gens)),
        fixed=rng.uniform(0.025, 0.10, len(gens)),
    )
    return (
        dict(
            buses=count,
            physical_branches=e,
            generator_buses=len(gens),
            model_scope="One connected single-period grid; rectangular AC power balance, lossy reciprocal branches, endpoint thermal limits, voltage and angle bands, bounded P/Q supply and convex quadratic generation costs.",
            paper_difference="Synthetic meshed geography with independently drawn heterogeneous loads, admittances, ratings and costs. Reverse endpoint angle bands describe the same physical angle interval. A single phasor reference removes rotation. Shared squared voltages and the real and imaginary cross-products are exact lifts of the printed expressions.",
        ),
        arrays,
    )


def structure(d, a):
    from scipy.sparse.csgraph import connected_components

    n = d["buses"]
    u, v = a["origin"], a["destination"]
    mask = np.ones(n, dtype=bool)
    mask[a["generator_bus"]] = False
    graph = sparse.coo_matrix((np.ones(len(u), dtype="u1"), (u, v)), shape=(n, n))
    return dict(
        single_connected_mesh=bool(
            connected_components(graph, directed=False, return_labels=False) == 1 and len(u) >= n
        ),
        nonperiodic_bus_attributes=bool(len(np.unique(a["demand"])) == n),
        nonperiodic_line_attributes=bool(len(np.unique(a["G"])) == len(u)),
        pure_load_buses_force_transfer=bool(
            mask.any() and np.all(a["demand"][mask] > 0) and np.all(a["shunt_g"] >= 0)
        ),
        strictly_positive_line_losses=bool(np.all(a["G"] < 0) and np.all(a["B"] > 0)),
        strictly_increasing_nonidentical_costs=bool(
            np.all(a["quadratic"] > 0)
            and np.all(a["marginal"] > 0)
            and len(np.unique(a["marginal"])) == len(a["marginal"])
        ),
        finite_both_end_thermal_and_angle_limits=bool(
            np.all(a["rating_from"] > 0)
            and np.all(a["rating_to"] > 0)
            and np.all(a["angle_lo"] < 0)
            and np.all(a["angle_hi"] > 0)
        ),
        total_active_capacity_margin=bool(a["pmax"].sum() > a["demand"].sum()),
    )


PROBLEM = "P0176"
EXTENSION = False
SCOPE = "One connected single-period grid; rectangular AC power balance, lossy reciprocal branches, endpoint thermal limits, voltage and angle bands, bounded P/Q supply and convex quadratic generation costs."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--connected-ac": None, "--size": "125001"}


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
