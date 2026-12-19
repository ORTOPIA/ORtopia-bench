#!/usr/bin/env python3
"""P0077 · 公共交通中断期间的乘客路径分流推荐

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    locations, periods = (5, 2) if smoke else (25, 15) if medium else (145, 49)
    origin, dest = (x.astype(np.int32) for x in np.nonzero(~np.eye(locations, dtype=bool)))
    k = len(origin)
    n = periods * k
    xy = rng.uniform(0, 1, (locations, 2))
    # Direct travel, several one-stop paths and distinct two-stop paths.
    alternatives=3 if smoke else 5 if medium else 7
    routes=alternatives+1
    hubs=np.arange(locations,dtype="i4")
    stops=np.empty((k,alternatives),dtype="i4")
    second_stop=np.full_like(stops,-1)
    for g, (a, b) in enumerate(zip(origin, dest)):
        candidates = hubs[(hubs != a) & (hubs != b)]
        demand = rng.uniform(0.7, 1.4, len(candidates))
        detour = np.linalg.norm(xy[candidates] - xy[a], axis=1) + np.linalg.norm(
            xy[candidates] - xy[b], axis=1
        )
        order=candidates[np.argsort(demand*detour)]
        stops[g]=order[:alternatives]
        # Each path has a different first intermediate. Negative second
        # entries denote alighting without another transfer.
        start=rng.integers(1,alternatives)
        for j in range(start,alternatives):
            second_stop[g,j]=order[(j+rng.integers(1,len(order)))%len(order)]
    district = (xy[:, 0] >= 0.5).astype(np.int32) + 2 * (xy[:, 1] >= 0.5)
    q = 18
    phase = np.arange(periods)[:, None]
    flow = rng.uniform(2.6, 8.0, (periods, k)) * (1 + 0.17 * np.cos(phase * 2 * np.pi / periods))
    # Two connected markets can move in opposite directions when passengers
    # substitute between corridors. Weather and time-of-day shocks are shared.
    first = np.tile(district[origin], periods)
    second = np.tile(4 + district[dest], periods)
    third = (
        (8 + (phase + district[origin][None, :] + district[dest][None, :]) % 10).ravel().astype(np.int32)
    )
    loading = np.column_stack((first, second, third)).astype(np.int32)
    values = flow.ravel()[:, None] * rng.uniform(0.09, 0.25, (n, 3))
    values[:, 1] *= np.tile(np.where(origin < dest, 1.0, -1.0), periods)
    values[:, 2] *= rng.choice([-1.0, 1.0], n)
    route_base = 2.3 + np.linalg.norm(xy[origin] - xy[dest], axis=1)
    beta = route_base[None, :, None] + rng.normal(0, 0.075, (periods, k, routes))
    risk = rng.uniform(0.35, 1.55, (k, routes))
    peak = np.r_[rng.uniform(0.5, 1.0, k // 2), rng.uniform(0.55, 1.2, k - k // 2)]
    return dict(
        stations=locations,
        periods=periods,
        factors=q,
        routes=routes,
        rho=2.15,
        local_bound=0.155,
        period_bound=0.057,
        total_upper=0.023,
        reference_flow="An equal share of nominal OD demand on each itinerary. Reference base cost equals its beta-weighted sum, so the two fixed reference terms in (31a) cancel.",
        scope="Frozen (31a),(28g)-(28h),(31c)-(31d) SOCP; sparse route exposure matrix A uses demand on a direct, two-leg or three-leg passenger itinerary, with shared origin/destination/period demand innovations in D.",
    ), dict(
        xy=xy,
        origin=origin,
        dest=dest,
        via=stops,
        second_via=second_stop,
        mean=flow,
        beta=beta,
        factor=loading,
        loading=values,
        route_risk=risk,
        transfer_risk=peak,
    )


def structure(d, a):
    h, k = a["mean"].shape
    limit = d["local_bound"] * a["mean"].ravel()
    return dict(
        distinct_market_itineraries=bool(
            len(set(zip(a["origin"].tolist(), a["dest"].tolist()))) == k
            and np.all(a["via"][:, 0] != a["via"][:, 1])
        ),
        competing_cross_market_risks=bool(
            np.all(a["via"] != a["origin"][:, None])
            and np.all(a["via"] != a["dest"][:, None])
            and np.ptp(a["route_risk"]) > 0.5
        ),
        correlated_signed_shocks=bool(
            np.any(a["loading"] < 0) and np.any(a["loading"] > 0) and np.unique(a["factor"]).size >= 7
        ),
        binding_box_directions=bool(np.all(d["rho"] * np.linalg.norm(a["loading"], axis=1) > limit)),
        nonredundant_period_and_total_bounds=bool(
            0 < d["total_upper"] < d["period_bound"] < d["local_bound"] and h > 1
        ),
        mixed_nominal_path_preferences=bool(np.unique(np.argmin(a["beta"], axis=2)).size == d["routes"]),
    )


PROBLEM = "P0077"
EXTENSION = False
SCOPE = "Frozen (31a),(28g)-(28h),(31c)-(31d) SOCP; sparse route exposure matrix A uses demand on a direct, two-leg or three-leg passenger itinerary, with shared origin/destination/period demand innovations in D."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "111114"}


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
