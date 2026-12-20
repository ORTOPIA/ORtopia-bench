#!/usr/bin/env python3
"""P0494 · 移动包裹柜的行程、停靠点与服务时间

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import combinations
from scipy import sparse
from scipy.sparse.csgraph import connected_components
from scipy.spatial import cKDTree
import numpy as np


def locate(points, radius):
    """Enumerate every walking-feasible partition within geometric components."""
    pairs = cKDTree(points).query_pairs(2 * radius, output_type="ndarray")
    graph = sparse.coo_matrix(
        (np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(len(points), len(points))
    )
    _, component = connected_components(graph, directed=False)
    selected = []
    alternatives = 0
    for label in np.unique(component):
        ix = np.flatnonzero(component == label)
        if len(ix) == 1:
            selected.append(ix)
            continue
        xy = points[ix]
        neighbours = np.max(np.abs(xy[:, None, :] - xy[None, :, :]), axis=2) <= 2 * radius
        candidates = {}
        for anchor in range(len(ix)):
            later = np.flatnonzero(neighbours[anchor] & (np.arange(len(ix)) > anchor))
            for width in range(len(later) + 1):
                for tail in combinations(later, width):
                    members = (anchor, *tail)
                    g = xy[list(members)]
                    m = len(g)
                    centre = g.sum(axis=0)
                    dist = ((m * xy - centre) ** 2).sum(axis=1)
                    if np.any(dist[list(members)] > (m * radius) ** 2):
                        continue
                    mask = sum(1 << int(j) for j in members)
                    candidates[mask] = (
                        members,
                        m,
                        dist,
                        Fraction(int(dist[list(members)].sum()), m * m),
                    )
        best = None
        winner = None
        ties = 0
        feasible_count = 0

        def visit(remaining, groups, cost):
            nonlocal best, winner, ties, feasible_count
            if remaining:
                if best and len(groups) >= best[0]:
                    return
                bit = remaining & -remaining
                for mask, (_, _, _, sse) in candidates.items():
                    if mask & bit and mask & remaining == mask:
                        visit(remaining ^ mask, groups + [mask], cost + sse)
                return
            for mask in groups:
                members, m, dist, _ = candidates[mask]
                for other in groups:
                    _, j, dist2, _ = candidates[other]
                    if any(int(dist[i]) * j * j > int(dist2[i]) * m * m for i in members):
                        return
            feasible_count += 1
            score = (len(groups), cost)
            if best is None or score < best:
                best = score
                winner = groups
                ties = 1
            elif score == best:
                ties += 1

        visit((1 << len(ix)) - 1, [], Fraction(0))
        if winner is None:
            raise ArithmeticError("Singleton parking assignment must be feasible")
        if ties != 1:
            # An ambiguous parking stage would leave the subsequent windows
            # dependent on an arbitrary tie-break. Draw new locations instead.
            return None
        alternatives += int(feasible_count > 1)
        selected.extend(ix[list(candidates[mask][0])] for mask in winner)
    selected.sort(key=lambda v: int(v.min()))
    member = np.empty(len(points), dtype="i4")
    for i, g in enumerate(selected):
        member[g] = i
    return member, np.array([points[g].mean(axis=0) for g in selected]), alternatives


def _draw(rng, smoke, medium=False):
    radius = 50
    for _ in range(64):
        if smoke:
            points = np.array(
                [[0, 0], [73, 8], [143, 16], [0, 200], [275, 130], [161, 271]]
            ) + rng.integers(-3, 4, (6, 2))
        else:
            n = 320 if medium else 1560
            extent = 4000 if medium else 8000
            locations = rng.choice(extent**2, n, replace=False)
            points = np.column_stack((locations // extent, locations % extent))
        parking_plan = locate(points, radius)
        if parking_plan is not None:
            break
    else:
        raise ValueError("Could not draw a unique parking stage in 64 attempts")
    assignment, centres, _ = parking_plan
    sites = len(centres)
    service = rng.integers(2, 7, sites)
    task_counts = np.ones(sites, dtype=int) if smoke else 1 + (rng.random(sites) < 0.17)
    task_counts[0] = 2
    start = rng.integers(1, 23 if smoke else 100 if medium else 245, sites)
    stop = start + task_counts * service
    parking = np.column_stack((start - rng.integers(0, 2, sites), stop + rng.integers(1, 5, sites)))
    windows = np.column_stack(
        (
            start[assignment] - rng.integers(0, 3, len(points)),
            stop[assignment] + rng.integers(0, 3, len(points)),
        )
    )
    for site in range(sites):
        first = np.flatnonzero(assignment == site)[0]
        windows[first] = [start[site], stop[site]]
    site = np.repeat(np.arange(sites, dtype="i4"), task_counts)
    first = np.cumsum(task_counts) - task_counts
    early = start[site] + service[site] * (np.arange(len(site)) - first[site])
    depot = np.array([100, 80] if smoke else [1988, 2071] if medium else [3977, 4143])
    coords = np.vstack((depot, centres))
    xy = coords[:, None, :] - coords[None, :, :]
    distance = np.sqrt((xy * xy).sum(axis=2)) / 1000
    rate = rng.uniform(0.7, 1.8, distance.shape)
    lockers = 2 if smoke else 8 if medium else 29
    cap = 4 if smoke else 10 if medium else 16
    q = rng.integers(1, 4 if smoke else 8, len(site))
    return dict(
        model="P0494 operational revision, stages (1)-(3), (15)-(18), then soft-window reloadable tours",
        paper_difference="Uses the archived operational revision with per-round capacity and visit-specific depot times. "
        "General planar locations, distinct soft windows and multiple tasks at some parking sites are restored.",
        walking_radius_m=radius,
        capacity=cap,
        maximum_lockers=lockers,
        travel_minutes_per_km=3.0,
    ), dict(
        customer_xy=points,
        parking=parking,
        customer_windows=windows,
        service=service,
        site=site,
        early=early,
        late=early + service[site],
        demand=q,
        km=distance,
        rate=rate,
        fixed=rng.integers(7, 19, lockers),
        weights=np.array([2.0, 1.4, 3.0]),
    )


def structure(d, a):
    site = a["site"]
    # Reconstruct the location stage for validation without publishing its decisions.
    assignment, centres, alternative = locate(a["customer_xy"], d["walking_radius_m"])
    k = len(centres)
    n = len(site)
    early = np.empty(k)
    late = np.empty(k)
    for i in range(k):
        w = a["customer_windows"][assignment == i]
        early[i] = max(a["parking"][i, 0], w[:, 0].max())
        late[i] = min(a["parking"][i, 1], w[:, 1].min())
    return dict(
        planar=bool(np.linalg.matrix_rank(centres - centres.mean(axis=0)) == 2),
        overlapping_walking_coverage=bool(alternative > 0),
        multiple_tasks=bool(n > k),
        accurate_window_intersections=bool(
            np.all(a["early"] >= early[site])
            and np.all(a["late"] <= late[site])
            and np.all(np.bincount(site) * a["service"] == late - early)
        ),
        reloading_needed=bool(a["demand"].sum() > d["maximum_lockers"] * d["capacity"]),
        unavoidable_late_service=bool(
            n < 100 or np.any(a["km"][0, 1:][site] * d["travel_minutes_per_km"] > a["late"])
        ),
        direct_physical_connections=bool(
            k >= 3
            and k * (k - 1)
            > (
                1_000_000
                if len(a["customer_xy"]) >= 1500
                else 20_000 if len(a["customer_xy"]) > 100 else 0
            )
        ),
    )


PROBLEM = "P0494"
EXTENSION = False
SCOPE = "归档运营修订的停车点与移动柜路径"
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
