#!/usr/bin/env python3
"""P0443 · 多式联运货运车辆配置、服务频次、运价与货量分配问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, stops, services = (4, 3, 3) if small else (20, 13, 15) if medium else (48, 38, 96)
    routes = np.array([rng.permutation(n)[:stops] for _ in range(services)], dtype="i4")
    if small:
        routes = np.array([[0, 1, 2], [2, 0, 3], [3, 1, 0]], dtype="i4")
    S, K = services, 2
    cycle = rng.integers(12, 18, (S, K), dtype="i4")
    fleet = np.array([1, 1] if small else [16, 17], dtype="i4")
    fixed = rng.integers(1, 9 if small else 260, (S, K), dtype="i4")
    demand = rng.integers(2, 5 if small else 74, (n, n), dtype="i4")
    np.fill_diagonal(demand, 0)
    outside = -rng.integers(29, 61, (n, n, 2), dtype="i4")
    operator = -rng.integers(22, 57, (n, n), dtype="i4")
    handling = rng.integers(2, 17, (S, K, stops, stops), dtype="i2")
    # Distinct port sequences share both vessel pools and overlap on OD markets.
    d = dict(
        ports=n,
        services=S,
        stops=stops,
        classes=K,
        competitors=2,
        operating_time=36,
        beta_price=-1,
        beta_frequency=1,
        frequency_cap=35,
        utility_big_m=16384,
        model_scope="Printed deterministic CD-SNDP for endogenous frequency, price and competing carriers.",
        paper_difference="Binary encoding uses the applicable service-specific digits. One complementarity switch replaces each pair whose sum is at most one; either printed pair can be recovered. Zero-incidence cargo is omitted. Product integrality, nonnegative lambda and the same-service frequency product of (19) are retained.",
    )
    return d, dict(
        route=routes,
        cycle=cycle,
        fleet=fleet,
        capacity=np.array([3, 5] if small else [41, 68], dtype="i4"),
        fixed=fixed,
        demand=demand,
        outside=outside,
        operator=operator,
        handling=handling,
    )


def structure(d, a):
    inside = a["operator"] - a["outside"].max(axis=2)
    routes = a["route"]
    covered = np.zeros((d["ports"], d["ports"]), int)
    for order in routes:
        covered[np.ix_(order, order)] += 1
    mask = ~np.eye(d["ports"], dtype=bool)
    return dict(
        shared_ship_types=bool(d["services"] >= 3 and np.all(a["fleet"] < 2 * d["services"])),
        overlapping_markets=bool(np.any(covered[mask] >= 2)),
        heterogeneous_outside_options=bool(np.unique(a["outside"].argmax(axis=2)[mask]).size == 2),
        varied_route_costs=bool(np.unique(a["handling"]).size > 5),
        port_cycles=bool(all(len(np.unique(r)) == d["stops"] for r in routes)),
        demand_competes_for_legs=bool(np.max(a["demand"]) >= min(a["capacity"])),
        competing_market_positions=bool(np.min(inside[mask]) < 0 < np.max(inside[mask])),
    )


PROBLEM = "P0443"
EXTENSION = False
SCOPE = "Printed deterministic CD-SNDP for endogenous frequency, price and competing carriers."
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
