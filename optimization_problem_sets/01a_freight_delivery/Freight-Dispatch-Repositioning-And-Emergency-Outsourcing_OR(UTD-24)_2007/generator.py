#!/usr/bin/env python3
"""P0449 · 车队载货运输与空车调拨决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def extend(original, a, rng):
    n, k = original["locations"], original["load_types"]
    # Production has enough trucks for both types at every origin. Small
    # validation fixtures with a single truck gain a second type for coverage.
    total = np.maximum(a["supply"], 2)
    share = rng.uniform(0.25, 0.75, n)
    rigid = np.clip(np.rint(share * total).astype("i4"), 1, total - 1)
    supply = np.stack([rigid, total - rigid])
    xy = a["coordinates"]
    dist = np.linalg.norm(xy[:, None, :] - xy[None, :, :], axis=2)
    commodity = np.linspace(-1.0, 1.0, k)
    # Rigid trucks handle lighter/more urban freight economically. Tractor
    # units have a line-haul advantage and different loading costs. Diverse
    # lane-specific quotations remain after these operating differences.
    difference = (
        1150 * commodity[None, None, :] + 820 * (dist[:, :, None] - 0.52) + rng.normal(0, 230, (n, n, k))
    )
    gap = np.rint(difference).astype("i4")
    gap[gap == 0] = 1
    loaded = np.stack([a["loaded_cost"] + gap, a["loaded_cost"] - gap])
    loaded[loaded == 0] = 1
    collided = loaded[0] == loaded[1]
    loaded[1, collided] += 1
    empty = np.stack(
        [np.rint(a["empty_cost"] * 0.96 + 520 * dist), np.rint(a["empty_cost"] * 1.18 + 60 * dist)]
    ).astype("i4")
    empty[:, np.arange(n), np.arange(n)] = 0
    count = min(len(a["width"]), int(supply.sum(axis=1).min()))
    # Every segment has positive capacity; all curves cover the physically
    # possible post-decision fleet for that type, including its last segment.
    fractions = np.cumsum(a["width"].astype(float)) / a["width"].sum()
    fractions = fractions[np.rint(np.linspace(0, len(fractions) - 1, count)).astype(int)]
    widths = []
    for fleet in supply.sum(axis=1):
        extra = fleet - count
        edges = np.r_[0, np.arange(1, count + 1) + np.rint(fractions * extra).astype("i4")]
        widths.append(np.diff(edges))
    prior = a["slope"][:, np.rint(np.linspace(0, a["slope"].shape[1] - 1, count)).astype(int)]
    slopes = []
    for kind in range(2):
        premium = rng.integers(-900, 901, (n, 1))
        slope = prior + premium + np.cumsum(rng.integers(5, 100, (n, count)), axis=1)
        slopes.append(slope)
    desc = dict(
        locations=n,
        load_types=k,
        vehicle_types=["rigid box truck", "tractor trailer"],
        model_scope="Two distinct fleets share every observed consignment limit; exact one-epoch dispatch and type-specific convex post-decision values.",
        paper_difference="Substantive two-vehicle-type extension of the archive single-type (11)-(17). Both can haul each load, with distinct origin inventories, trip margins, repositioning costs, and future values. Bounds and optimum apply to this conditional dispatch decision. The smallest test fixtures supply a truck of each type at every origin.",
    )
    arrays = dict(
        coordinates=xy,
        demand=a["demand"],
        base_trucks=a["supply"],
        supply=supply,
        loaded=loaded,
        empty=empty,
        width=np.array(widths, dtype="i4"),
        slope=np.array(slopes, dtype="i4"),
    )
    return desc, arrays


def lanes(rng, small, medium=False):
    n, k = (3, 2) if small else (43, 4) if medium else (460, 5)
    xy = rng.random((n, 2))
    distance = np.linalg.norm(xy[:, None, :] - xy[None, :, :], axis=2)
    handling = rng.uniform(0.14, 0.67, (n, n))
    empty = np.rint(1000 * (handling + 1.8 * distance)).astype("i4")
    np.fill_diagonal(empty, 0)
    market = rng.normal(0, 0.4, n)
    premium = rng.uniform(-0.4, 2.1, (n, n, k)) + market[None, :, None]
    freight = (
        handling[:, :, None]
        + 1.3 * distance[:, :, None]
        + premium * (1.0 + distance[:, :, None])
        + rng.uniform(-0.2, 0.2, (1, 1, k))
    )
    cost = np.rint(empty[:, :, None] - 1000 * freight).astype("i4")
    demand = rng.integers(1, 5, size=(n, n, k), dtype="i4")
    demand[np.arange(n), np.arange(n), :] = 0
    supply = (
        rng.integers(1, 4, n, dtype="i4")
        if small
        else np.ceil(demand.sum(axis=(1, 2)) * rng.uniform(0.43, 0.91, n)).astype("i4")
    )
    fleet = int(supply.sum())
    knots = 4 if small else 18
    averaged = fleet / n
    factor = np.linspace(0.05, 2.8, knots - 1)
    boundaries = np.unique(np.rint(np.r_[0, averaged * factor, fleet]).astype(int))
    boundaries = boundaries[boundaries <= fleet]
    width = np.diff(boundaries).astype("i4")
    base = rng.uniform(-2.5, -0.7, n)
    slopes = np.rint(
        (base[:, None] + np.cumsum(rng.uniform(0.1, 0.55, (n, len(width))), axis=1)) * 1000
    ).astype("i4")
    desc = dict(
        locations=n,
        load_types=k,
        model_scope="The exact observed-state dispatch decision (11)-(17) for a given supplied convex continuation as specified in the paper (2007).",
        paper_difference="Costs are integer thousandths of currency to permit an exact integer primal-dual certificate. Each positive observed load cap is retained. Equal unit slopes between successive input breakpoints are exactly aggregated. Global optimality refers to the given one-epoch policy decision, not the unknown multi-epoch stochastic optimum.",
    )
    return (
        desc,
        dict(
            coordinates=xy,
            empty_cost=empty,
            loaded_cost=cost,
            demand=demand,
            supply=supply,
            width=width,
            slope=slopes,
        ),
    )


def _draw(rng, small, medium=False):
    base, a = lanes(rng, small, medium)
    d, a = extend(base, a, rng)
    d["paper_difference"] = (
        "Two fleets with distinct costs, inventories and future values compete for each consignment. The paper uses one vehicle type."
    )
    # Do not let integer rounding erase the economic coefficient on a live arc.
    for idx in (0, 1):
        z = a["loaded"][idx] == 0
        a["loaded"][idx, z] = np.where(a["loaded"][1 - idx, z] == 1, -1, 1)
    d['periods']=3 if small else 5 if medium else 8
    d['trajectory']="Observe demand_path[t] at t. Next supply by type and location equals all loaded and empty arrivals from t. Initial demand is demand_path[0]."
    return d,a


def generate_oracle(rng,d,a):
    path=[a['demand']]
    for _ in range(1,d['periods']):
        path.append(rng.poisson(.55*path[-1]+.45*a['demand']).astype('i4'))
    return dict(demand_path=np.stack(path))


def structure(d, a):
    live = a["demand"] > 0
    gap = a["loaded"][0, live] - a["loaded"][1, live]
    return dict(
        two_costed_available_choices_per_load=bool(
            np.min(a["supply"]) >= 1 and np.all(gap != 0) and np.all(a["loaded"][:, live] != 0)
        ),
        different_best_type_by_lane=bool(
            np.sum(gap < 0) >= np.ceil(0.05 * len(gap)) and np.sum(gap > 0) >= np.ceil(0.05 * len(gap))
        ),
        noninterchangeable_destination_resources=bool(
            np.any(a["slope"][0] != a["slope"][1]) and np.all(np.diff(a["slope"], axis=2) > 0)
        ),
        whole_class_fleets_covered=bool(
            np.all(a["width"] > 0) and np.array_equal(a["width"].sum(axis=1), a["supply"].sum(axis=1))
        ),
        scarce_shared_cargo=bool(np.any(live & (a["demand"] < a["supply"].sum(axis=0)[:, None, None]))),
    )


PROBLEM = "P0449"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Substantive two-vehicle-type extension of the archive single-type (11)-(17). Both can haul each load, with distinct origin inventories, trip margins, repositioning costs, and future values. Bounds and optimum apply to this conditional dispatch decision. The smallest test fixtures supply a truck of each type at every origin.\nTwo distinct fleets share every observed consignment limit; exact one-epoch dispatch and type-specific convex post-decision values.\n两类有不同存量、运输收益、空驶成本和后续价值的车辆竞争同一批货物。目标针对给定后续价值的一次调度。"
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
