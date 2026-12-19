#!/usr/bin/env python3
"""P0078 · 电网调度中心的单日安全约束机组组合

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    N, G, H, K = (3, 2, 4, 2) if small else (96, 347, 24, 4) if medium else (96, 8650, 24, 4)
    if small:
        edges = np.array([[0, 1], [1, 2], [0, 2]], dtype="int32")
        sus = np.array([2.3, 1.9, 2.8])
        bus = np.array([0, 1], dtype="int32")
        pmin = np.array([3.0, 4.0])
        pmax = np.array([30.0, 26.0])
        ru = np.array([16.0, 13.0])
        rd = np.array([18.0, 16.0])
        ut = np.array([1, 2])
        dt = np.array([2, 1])
        demand = np.array([[3, 2, 1], [10, 9, 8], [11, 14, 7], [9, 8, 5]], dtype=float)
        reserve = np.array([2.0, 3.0, 3.0, 2.0])
        normal = np.array([13.0, 15.0, 13.0])
        emerg = np.array([17.0, 19.0, 17.0])
        marginal = np.array([[9.0, 17.0], [22.0, 29.0]]) + rng.random((2, K))
        oncost = np.array([31.0, 88.0]) + rng.random(G)
        startup = np.array([15.0, 23.0]) + rng.random(G)
    else:
        index = rng.permutation(N).reshape(8, 12)
        r, c = np.indices(index.shape)
        diag = (r + 2 * c) % 4 == 0
        u = np.r_[index.ravel(), index.ravel(), index[diag]]
        v = np.r_[
            index[r, (c + 1) % 12].ravel(),
            index[(r + 1) % 8, c].ravel(),
            index[(r[diag] + 1) % 8, (c[diag] + 1) % 12],
        ]
        edges = np.sort(np.c_[u, v], axis=1).astype("int32")
        sus = rng.uniform(2.4, 14, len(u))
        bus = np.concatenate([np.arange(N), rng.integers(0, N, G - N)]).astype("int32")
        rng.shuffle(bus)
        pmax = rng.uniform(3.5, 65.0, G)
        pmin = rng.uniform(0.055, 0.21, G) * pmax
        ru = rng.uniform(0.30, 0.83, G) * pmax
        rd = rng.uniform(0.28, 0.82, G) * pmax
        ut = rng.integers(1, 7, G)
        dt = rng.integers(1, 6, G)
        cap = np.bincount(bus, weights=pmax, minlength=N)
        h = np.arange(H)[:, None]
        phase = rng.uniform(-2, 2, N)
        daily = (
            0.48
            + 0.092 * np.sin(2 * np.pi * (h - 8 + phase) / 24)
            + 0.048 * np.sin(4 * np.pi * (h - 2 + phase) / 24)
        )
        demand = cap * (daily + rng.uniform(-0.025, 0.025, N) + rng.uniform(-0.012, 0.012, (H, N)))
        reserve = demand.sum(axis=1) * rng.uniform(0.052, 0.095, H)
        normal = rng.uniform(0.055, 0.17, len(edges)) * np.mean(cap)
        emerg = normal * rng.uniform(1.07, 1.27, len(edges))
        fuelbase = rng.uniform(11, 59, N)[bus] + rng.uniform(0, 15, G)
        marginal = fuelbase[:, None] + np.cumsum(rng.uniform(1.3, 7.9, (G, K)), axis=1)
        oncost = pmin * fuelbase + rng.uniform(4, 83, G)
        startup = pmax * rng.uniform(7, 35, G)
    w = rng.uniform(0.6, 1.6, (G, K))
    width = w / w.sum(axis=1)[:, None] * (pmax - pmin)[:, None]
    return dict(
        hours=H,
        generators=G,
        buses=N,
        lines=len(edges),
        offer_blocks=K,
        scope="A single ordered SCUC day. Unspecified initial commitment and production are free. First-hour startup and shutdown are both zero. All single line outages are enforced.",
        paper_difference="Synthetic connected meshed system and independent physical unit offers. Nodal susceptance equations plus exact line-outage distribution factors implement the base and outage injection shift factors in Appendix A. Budgets and dispatch do not cross days.",
    ), dict(
        edges=edges,
        susceptance=sus,
        bus=bus,
        pmin=pmin,
        pmax=pmax,
        ramp_up=ru,
        ramp_down=rd,
        min_up=ut,
        min_down=dt,
        demand=demand,
        reserve=reserve,
        normal=normal,
        emergency=emerg,
        width=width,
        marginal=marginal,
        on_cost=oncost,
        start_cost=startup,
    )


def network(d, a):
    N, E = d["buses"], d["lines"]
    u, v = a["edges"].T
    incidence = np.zeros((E, N))
    incidence[np.arange(E), u] = 1
    incidence[np.arange(E), v] = -1
    core = incidence[:, 1:]
    wb = a["susceptance"][:, None] * core
    shift = np.linalg.solve((core.T @ wb).T, wb.T).T
    line = shift @ core.T
    den = 1 - np.diag(line)
    if np.any(den < 1e-9):
        raise ValueError("Islanding line outage")
    lodf = line / den[None, :]
    np.fill_diagonal(lodf, -1)
    return incidence, shift, line, lodf


def structure(d, a):
    n, g, k = d["buses"], d["generators"], d["offer_blocks"]
    _, _, _, lodf = network(d, a)
    fingerprints = np.c_[
        a["bus"],
        a["pmin"],
        a["pmax"],
        a["ramp_up"],
        a["ramp_down"],
        a["min_up"],
        a["min_down"],
        a["on_cost"],
        a["start_cost"],
        a["marginal"],
    ]
    return dict(
        unique_unit_specifications=len(np.unique(fingerprints, axis=0)) == g,
        distinct_bid_curves=len(np.unique(a["marginal"], axis=0)) == g,
        positive_physical_bid_widths=bool(
            np.all(a["width"] > 0) and np.allclose(a["width"].sum(axis=1), a["pmax"] - a["pmin"])
        ),
        convex_costs=bool(np.all(np.diff(a["marginal"], axis=1) > 0)),
        distinct_up_down_restrictions=bool(
            np.any(a["min_up"] > 1)
            and np.any(a["min_up"] == 1)
            and np.any(a["ramp_up"] != a["ramp_down"])
        ),
        all_single_line_outages_connected=bool(np.isfinite(lodf).all()),
        positive_reserves_and_demands=bool(np.all(a["reserve"] > 0) and np.all(a["demand"] > 0)),
        no_initial_policy_or_dispatch=not any(
            x in a for x in ("start", "schedule", "dispatch", "basis")
        ),
    )


PROBLEM = "P0078"
EXTENSION = False
SCOPE = "A single ordered SCUC day. Unspecified initial commitment and production are free. First-hour startup and shutdown are both zero. All single line outages are enforced."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--devices": "14003", "--source-day": "3"}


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
