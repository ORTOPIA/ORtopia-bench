#!/usr/bin/env python3
"""P0201 · 给定线路可用状态下的输电网运行安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
from scipy.sparse.csgraph import connected_components
import numpy as np


def _draw(rng, small, medium=False):
    if small:
        edge = np.array([[0, 1], [1, 2], [0, 2], [1, 3], [2, 3]], dtype="int32")
        bus = np.array([0, 2, 3], dtype="int32")
        demand = np.array([3.0, 1.0, 18.0, 6.0])
        price = np.array([10.0, 96.0, 72.0]) + rng.uniform(0, 2, 3)
        pmax = np.array([35.0, 22.0, 10.0])
        pmin = np.array([0.5, 0.0, 0.0])
        parent = np.array([7.0, 3.0, 1.0])
        up = np.array([25.0, 13.0, 5.0])
        down = np.array([6.0, 4.0, 1.5])
        sus = np.array([80.0, 90.0, 83.0, 65.0, 78.0])
        available = np.array([1, 1, 1, 1, 0], dtype="int8")
        nominal = np.array([15.0, 11.0, 2.0, 5.0, 12.0])
        emergency = np.array([28.0, 24.0, 3.2, 10.0, 18.0])
        fpos = np.array([29.0, 26.0, 3.4, 11.0, 19.0])
        fneg = np.array([27.0, 22.0, 3.0, 9.0, 20.0])
    else:
        R, C = (36, 56) if medium else (360, 560)
        grid = rng.permutation(R * C).astype("int32").reshape(R, C)
        # Rows and columns form a rectangular backbone. Local diagonals carry
        # independent parameters and create short cycles across the whole grid.
        diag = rng.random((R - 1, C - 1)) < 0.43
        edge = np.concatenate(
            [
                np.column_stack((grid[:, :-1].ravel(), grid[:, 1:].ravel())),
                np.column_stack((grid[:-1, :].ravel(), grid[1:, :].ravel())),
                np.column_stack((grid[:-1, :-1][diag], grid[1:, 1:][diag])),
            ]
        )
        reverse = rng.random(len(edge)) < 0.5
        edge[reverse] = edge[reverse, ::-1]
        unique = np.arange(R * C, dtype="int32")
        bus = rng.choice(unique, size=int(0.63 * R * C), replace=False)
        # Geography affects bids, load and fire exposure; draws are independent
        # by plant/line and no unit inherits a supply contract's marginal rate.
        x = np.zeros(R * C)
        x[grid.ravel()] = np.tile(np.linspace(0, 1, C), R)
        demand = rng.uniform(4.0, 31.0, R * C) * (0.75 + 0.5 * x)
        price = rng.uniform(8.0, 48.0, len(bus)) + 19 * x[bus]
        pmax = rng.uniform(26.0, 76.0, len(bus))
        pmin = demand[bus] * rng.uniform(0.03, 0.18, len(bus))
        parent = pmin + rng.uniform(0.06, 0.40, len(bus)) * (pmax - pmin)
        up = (pmax - pmin) * rng.uniform(0.30, 0.90, len(bus))
        down = (
            parent - pmin + rng.uniform(-0.06, 0.09, len(bus)) * np.minimum(demand[bus], parent - pmin)
        )
        sus = rng.uniform(40.0, 125.0, len(edge))
        exposure = (x[edge[:, 0]] + x[edge[:, 1]]) / 2
        available = (rng.random(len(edge)) > 0.012 + 0.055 * exposure**2).astype("int8")
        nominal = rng.uniform(3.0, 14.0, len(edge))
        emergency = nominal * rng.uniform(1.18, 1.73, len(edge))
        fpos = emergency * rng.uniform(0.81, 1.20, len(edge))
        fneg = emergency * rng.uniform(0.81, 1.20, len(edge))
    desc = dict(
        buses=len(demand),
        lines=len(edge),
        generators=len(bus),
        theta_min=-0.8,
        theta_max=0.8,
        shed_price=400.0,
        scope="One fixed scenario-tree node; independent physical generators, single meshed network, lossless signed flow. All generators enter the objective.",
        paper_difference="Synthetic geography and inputs. The archived deterministic node formulation (12a-o) covers one node of the paper’s multi-stage scenario tree. Overload flags have the published objective coefficient of zero.",
    )
    return desc, dict(
        edges=edge,
        bus=bus,
        demand=demand,
        price=price,
        pmax=pmax,
        pmin=pmin,
        parent=parent,
        up=up,
        down=down,
        susceptance=sus,
        available=available,
        nominal=nominal,
        emergency=emergency,
        positive=fpos,
        negative=fneg,
    )


def structure(d, a):
    n = d["buses"]
    edge = a["edges"]
    u, v = edge.T
    graph = sparse.coo_matrix((np.ones(len(u), dtype="int8"), (u, v)), shape=(n, n)).tocsr()
    return dict(
        connected_network=connected_components(graph, directed=False, return_labels=False) == 1,
        multiple_cycles=len(edge) - n + 1 >= 2,
        unique_physical_lines=len(np.unique(np.minimum(u, v).astype("int64") * n + np.maximum(u, v)))
        == len(edge),
        independent_supply_costs=len(np.unique(a["price"])) == d["generators"],
        unique_generator_buses=len(np.unique(a["bus"])) == d["generators"],
        real_exogenous_outages=np.unique(a["available"]).tolist() == [0, 1],
        asymmetric_thermal_limits=bool(np.any(a["positive"] != a["negative"])),
        active_nominal_and_higher_emergency=bool(np.all(a["emergency"] > a["nominal"])),
        valid_ramp_ranges=bool(
            np.all(
                np.maximum(a["pmin"], a["parent"] - a["down"])
                < np.minimum(a["pmax"], a["parent"] + a["up"])
            )
        ),
        no_start_or_supply_contracts=not any(
            k in a for k in ("contract", "start", "solution", "schedule")
        ),
    )


PROBLEM = "P0201"
EXTENSION = False
SCOPE = "One fixed scenario-tree node; independent physical generators, single meshed network, lossless signed flow. All generators enter the objective."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--units-per-contract": "2040", "--exact-out": None}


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
