#!/usr/bin/env python3
"""P0159 · 公交车队与快速充电设施联合配置

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


LARGE_ROUTES = 8200


def _draw(rng, small, medium=False):
    R, m, N, D = (2, 4, 6, 2) if small else (220, 8, 160, 12) if medium else (LARGE_ROUTES, 8, 5700, 165)
    sites = np.empty((R, m), dtype="i4")
    for r in range(R):
        anchor = int(rng.integers(N))
        sites[r] = (anchor + rng.choice(min(N, 43), m, replace=False)) % N
    cycle = rng.integers(12, 19, R) if small else rng.integers(25, 40, R)
    hmin = np.full(R, 6) if small else rng.integers(5, 8, R)
    hmax = hmin + rng.integers(3, 7, R)
    road = rng.uniform(2.5, 4.5, (R, m + 1))
    segments = road.sum(axis=1)
    fleet_range = np.array([0.50, 0.57]) if small else np.array([0.35, 0.41])
    usable = segments[:, None, None] * fleet_range[None, :, None] * np.array([0.97, 1.04])[None, None, :]
    service_load = rng.integers(1, 4, (N, 2, 2))
    chargers = np.array([2, 3])
    old = np.zeros((N + D, 2), dtype="i4")
    old[np.flatnonzero(rng.random(N + D) < 0.22), 0] = 1
    old[N, 0] = 1
    if small:
        old[sites[0, 0], 0] = 1
        old[N + 1] = 0
    new_station_cost = rng.integers(8, 27, N + D)
    station_op = rng.uniform(0.6, 1.9, N + D)
    point_cap = rng.integers(4, 13, N + D)
    point_cap[N:] = 2
    capex = 640 if small else 217 * R
    ops = 23 if small else 3.35 * R
    return dict(
        routes=R,
        candidate_stops=m,
        stops=N,
        depots=D,
        capital_budget=capex,
        operating_headroom=ops,
        chargers=2,
        bus_types=2,
        model_scope="Opt-Fast-Char integer model, original fleet, budgets, scenarios and power investments (2)–(66).",
        paper_difference="Synthetic interstop energies, route dwell budgets, heterogeneous station costs and supply capacities. Every eligible charging-stop subset is enumerated. Existing diesel vehicles and old plugs are supplied; the new electric fleet has two types with two eligible plug types. Each candidate substation has a dedicated connection to its stop. The constant bus operating-cost baseline from (3) is added to both sides of its budget.",
    ), dict(
        sites=sites,
        depot=rng.integers(0, D, R, dtype="i4"),
        distance=road,
        range=usable,
        dwell_limit=(hmin * (6 if small else 9)).astype("i4"),
        load_factor=service_load,
        head_min=hmin,
        head_max=hmax,
        cycle=cycle,
        demand=rng.integers(58, 98, R) if small else rng.integers(95, 195, R),
        old_diesel=np.full(R, 2) if small else rng.integers(1, 5, R),
        seats=np.array([35, 52]),
        diesel_seats=np.array([40]),
        bus_capital=np.array([105, 149]),
        baseline_operation=rng.uniform(1.1, 2.8, (R, 2)),
        power=chargers,
        point_capital=np.array([4.0, 6.0]),
        point_operation=np.array([0.42, 0.61]),
        old_plugs=old,
        old_supply=old @ chargers + (old.sum(axis=1) > 0) * rng.integers(2, 7, N + D),
        point_limit=point_cap,
        site_capital=new_station_cost,
        site_operation=station_op,
        new_supply=np.c_[rng.integers(5, 13, N + D), rng.integers(12, 26, N + D)],
        link_cost=rng.uniform(2, 12, (N + D, 2)),
        substation_cost=np.array([16.0]),
    )


def catalogue(d, a):
    R, m = d["routes"], d["candidate_stops"]
    masks = np.arange(1, 2**m, dtype="i4")
    selected = (masks[:, None] >> np.arange(m)) & 1
    # A route starts charged at its depot, traverses all m stops and returns.
    # Between any two recharge visits the cumulative driving energy must fit
    # the battery. All selected stops must fit the operating dwell budget.
    segments = np.cumsum(a["distance"], axis=1)
    prior = np.zeros((R, len(masks)))
    maxgap = np.zeros_like(prior)
    for j in range(m):
        choose = selected[:, j].astype(bool)
        current = segments[:, j, None]
        maxgap[:, choose] = np.maximum(maxgap[:, choose], current - prior[:, choose])
        prior[:, choose] = current
    maxgap = np.maximum(maxgap, segments[:, -1, None] - prior)
    rr = []
    bb = []
    cc = []
    mm = []
    for b in range(2):
        for c in range(2):
            times = a["load_factor"][a["sites"], b, c] * a["head_min"][:, None]
            dwell = times @ selected.T
            r, p = np.nonzero(
                (maxgap <= a["range"][:, b, c, None]) & (dwell <= a["dwell_limit"][:, None])
            )
            rr.append(r.astype("i4"))
            bb.append(np.full(len(r), b, "i1"))
            cc.append(np.full(len(r), c, "i1"))
            mm.append(masks[p])
    return tuple(np.concatenate(items) for items in (rr, bb, cc, mm))


def structure(d, a):
    r, b, c, mask = catalogue(d, a)
    n = d["routes"]
    id = (r * 2 + b) * 2 + c
    counts = np.bincount(id, minlength=4 * n)
    # Test directly for non-interchangeability: a same-size set can be
    # feasible while another set of that size is infeasible for the same bus.
    sizes = np.array([x.bit_count() for x in range(1, 2 ** d["candidate_stops"])])
    total = np.bincount(sizes)
    mids = np.bincount(
        id * (d["candidate_stops"] + 1) + sizes[mask - 1], minlength=4 * n * (d["candidate_stops"] + 1)
    ).reshape(4 * n, -1)
    # Lower bounds from catalogue columns, per-route and stop decisions,
    # and eight local rows per stop/charger plus stop selection equalities.
    rm = n * d["candidate_stops"]
    columns = len(r) + 11 * n + 12 * rm + 7 * (d["stops"] + d["depots"])
    checks = dict(
        large_model_size=bool(n < LARGE_ROUTES or min(columns, 20 * rm) > 1_000_000),
        nonexchangeable_equal_cardinality_scenarios=bool(np.any((mids > 0) & (mids < total))),
        heterogeneous_supply_cost_dwell=bool(
            np.ptp(a["new_supply"]) > 2
            and np.ptp(a["site_capital"]) > 2
            and np.ptp(a["load_factor"]) > 0
        ),
        multiple_route_choices=bool(counts.max() > 1),
        shared_stops=bool(np.bincount(a["sites"].ravel()).max() > 1),
        old_and_candidate_sites=bool(
            np.any(a["old_plugs"] > 0) and np.any(a["old_plugs"].sum(axis=1) == 0)
        ),
    )
    if n > 2:
        shared = np.full(4 * n, 2 ** d["candidate_stops"] - 1, dtype="i4")
        np.bitwise_and.at(shared, id, mask)
        checks["positive_cost_full_electrification_budget_conflict"] = bool(
            np.ceil(a["demand"] / a["seats"].max()).sum() * a["bus_capital"].min() > d["capital_budget"]
        )
        checks["most_catalogues_have_no_compulsory_stop"] = bool(
            np.count_nonzero(shared == 0) > 0.5 * (counts > 0).sum()
        )
    return checks


PROBLEM = "P0159"
EXTENSION = False
SCOPE = "Opt-Fast-Char integer model, original fleet, budgets, scenarios and power investments (2)–(66)."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--charging-options": None, "--size": "22"}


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
