#!/usr/bin/env python3
"""P0182 · 固定速度下满足容量与时间窗的配送路径安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n = 8 if small else 138 if medium else 1361
    loc = rng.uniform(0, 24, (n, 2))
    depot = np.array([[12.0, 12.0]])
    band = rng.permutation(np.arange(n) % 3)
    early = np.choose(band, [0.0, 36.0, 119.0]) + rng.uniform(0, 6, n)
    late = np.choose(band, [80.0, 154.0, 236.0]) + rng.uniform(0, 7, n)
    return dict(
        vertices=n,
        capacity=13 if small else 24,
        fleet=5 if small else 40 if medium else 376,
        model_scope="原论文固定速度、容量与时间窗车辆路径模型",
        paper_difference="合成二维客户位置、异质需求、三个时间窗带和逐区段速度。容量割按整数解上等价的累计载量约束表达。等待可并入下游服务开始时刻，任何选定路线均可按最早可行到达时间回放。",
    ), dict(
        points=np.vstack([depot, loc, depot]),
        q=rng.integers(1, 9, n, dtype="i4"),
        earliest=np.r_[0.0, early, 0.0],
        latest=np.r_[0.0, late, 275.0],
        zone_speed=rng.uniform(0.8, 1.35, (16, 16)),
    )


def travel(a, i, j):
    xy = a["points"]
    z = np.minimum(xy // 6, 3).astype("i4") @ np.array([4, 1])
    delta = xy[i] - xy[j]
    dist = np.hypot(delta[..., 0], delta[..., 1])
    speed = a["zone_speed"][z[i], z[j]]
    return dist / speed, dist * (0.65 + 0.27 * speed**2)


def arcs(d, a):
    n = d["vertices"]
    i = np.repeat(np.arange(n + 1, dtype="i4"), n + 1)
    j = np.tile(np.arange(1, n + 2, dtype="i4"), n + 1)
    t, c = travel(a, i, j)
    keep = (i != j) & ((i != 0) | (j != n + 1)) & (a["earliest"][i] + t <= a["latest"][j])
    return i[keep], j[keep], t[keep], c[keep]


def itinerary(d, a, stops):
    if not stops or a["q"][np.array(stops) - 1].sum() > d["capacity"]:
        return None
    path = np.array([0, *stops, d["vertices"] + 1])
    times, cost = travel(a, path[:-1], path[1:])
    clock = 0.0
    for j, change in zip(path[1:], times):
        clock = max(clock + change, a["earliest"][j])
        if clock > a["latest"][j] + 1e-7:
            return None
    return float(sum(cost))


def packing_witness(d, a):
    # Feasibility diagnostic; its routes are never supplied as solver starts.
    points = a["points"][1:-1]
    cell = (points // 6).astype("i4") @ np.array([4, 1])
    order = np.lexsort((-a["q"], cell, np.digitize(a["earliest"][1:-1], [30, 100])))
    routes = []
    loads = []
    for j in order + 1:
        q = a["q"][j - 1]
        best = None
        for k in range(len(routes) - 1, max(-1, len(routes) - 10), -1):
            if loads[k] + q > d["capacity"]:
                continue
            candidate = routes[k] + [j]
            if itinerary(d, a, candidate) is not None:
                best = k
                break
        if best is None:
            routes.append([j])
            loads.append(q)
        else:
            routes[best].append(j)
            loads[best] += q
    return len(routes)


def structure(d, a):
    n = d["vertices"]
    i, j, _, energy = arcs(d, a)
    checks = dict(
        variable_demand=bool(np.ptp(a["q"]) > 0),
        time_window_exclusions=bool(len(i) < n * (n + 1)),
        two_dimensional_locations=bool(np.linalg.matrix_rank(a["points"][1:-1] - a["points"][0]) == 2),
    )
    if n > 8:
        # A mutual cheapest pair forbids simultaneous attainment of all local
        # outgoing energy minima: such a directed two-cycle cannot serve a route.
        starts = np.r_[0, 1 + np.flatnonzero(i[1:] != i[:-1])]
        cheapest = j[
            np.flatnonzero(
                energy == np.repeat(np.minimum.reduceat(energy, starts), np.diff(np.r_[starts, len(i)]))
            )
        ]
        if len(cheapest) != n + 1:
            raise ValueError("Outgoing energy minimum is not unique")
        ids = np.arange(1, n + 1)
        inside = ids[cheapest[ids] <= n]
        checks.update(
            cheapest_arc_cycle=bool(np.any(cheapest[cheapest[inside]] == inside)),
            feasible_vehicle_count=bool(packing_witness(d, a) <= d["fleet"]),
        )
    return checks


PROBLEM = "P0182"
EXTENSION = False
SCOPE = "原论文固定速度、容量与时间窗车辆路径模型"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1176", "--window-slack-hours": "3", "--exact-out": None}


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
