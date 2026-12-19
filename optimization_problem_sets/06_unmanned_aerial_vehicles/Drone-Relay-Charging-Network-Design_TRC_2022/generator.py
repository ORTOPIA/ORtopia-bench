#!/usr/bin/env python3
"""P0164 · 无人机中继充电网络

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import combinations
from scipy import sparse
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import cKDTree
import numpy as np


def _draw(rng, smoke, medium=False):
    height, width, demands = (3, 4, 12) if smoke else (31, 31, 1700) if medium else (295, 295, 125000)
    grid = np.indices((height, width))[::-1].reshape(2, -1).T
    sites = grid + rng.uniform(-0.115, 0.115, grid.shape)
    if smoke:
        depots = np.array([[-0.52, -0.55], [width - 0.25, -0.62]])
    else:
        xx, yy = np.meshgrid(np.arange(6, width, 17), np.arange(5, height, 16))
        depots = np.column_stack((xx.ravel(), yy.ravel())) + rng.uniform(-2, 2, (xx.size, 2))
    R = 1.16
    n = len(sites)
    pts = rng.uniform([0.12, 0.12], [width - 1.12, height - 1.12], (demands, 2))
    tree = cKDTree(sites)
    coverage = cKDTree(pts).sparse_distance_matrix(tree, R, output_type="coo_matrix").tocsr()
    # Sample from the served region where customers have genuine alternatives.
    while np.any(np.diff(coverage.indptr) < 2):
        bad = np.diff(coverage.indptr) < 2
        pts[bad] = rng.uniform([0.12, 0.12], [width - 1.12, height - 1.12], (bad.sum(), 2))
        coverage = cKDTree(pts).sparse_distance_matrix(tree, R, output_type="coo_matrix").tocsr()
    coverage.sort_indices()
    # Co-located coverage patterns and their supersets impose the same or
    # weaker set-cover condition; keep all real demand coordinates for replay.
    users = {}
    for j, (start, end) in enumerate(zip(coverage.indptr, coverage.indptr[1:])):
        users.setdefault(tuple(coverage.indices[start:end].tolist()), j)
    kept = {}
    for pattern in sorted(users, key=lambda p: (len(p), p)):
        if not any(
            t in kept for length in range(2, len(pattern)) for t in combinations(pattern, length)
        ):
            kept[pattern] = users[pattern]
    relevant = np.array(list(kept.values()), dtype=np.int32)
    pairs = tree.query_pairs(2 * R, output_type="ndarray").astype(np.int32)
    tail = np.r_[pairs[:, 0], pairs[:, 1]]
    head = np.r_[pairs[:, 1], pairs[:, 0]]
    hub_dist, hub_id = cKDTree(depots).query(sites)
    launched = np.flatnonzero(hub_dist <= 2 * R).astype(np.int32)
    # Two launch hubs with direct access to the same station have identical
    # downstream options and no separate capacity. Keep the shorter flight.
    edge_from = np.r_[tail, np.full(len(launched), n, dtype=np.int32)]
    edge_to = np.r_[head, launched]
    length = np.r_[np.linalg.norm(sites[tail] - sites[head], axis=1), hub_dist[launched]]
    theta, b1, b2 = 0.46, 2.0, 0.65
    unit = (1 - theta) / b2 / (theta / b1)
    graph = sparse.csr_matrix((length + unit, (edge_from, edge_to)), shape=(n + 1, n + 1))
    # If a terminal's path exceeds this all-sites construction cost, buying
    # that path and rerouting just the terminal improves the original objective.
    bound = float(dijkstra(graph, directed=True, indices=n)[:n].max()) + 1e-6
    dark = np.isfinite(bound)
    if not dark:
        raise ValueError("Some candidate stations are unreachable from the launch hubs.")
    return dict(
        stations=n,
        launch_hubs=len(depots),
        customers=len(pts),
        radius=R,
        theta=theta,
        beta1=b1,
        beta2=b2,
        distance_upper=bound,
        model="Original relay placement objective and reach rule. Every optimum admits a multi-source shortest-path forest. Each terminal pays its own full distance, including every shared upstream link.",
    ), dict(
        sites=sites,
        depots=depots,
        customers=pts,
        cover_ptr=coverage.indptr,
        cover_site=coverage.indices,
        irredundant_demand=relevant,
        edge_from=edge_from,
        edge_to=edge_to,
        length=length,
        launch_station=launched,
        launch_hub=hub_id[launched].astype(np.int32),
    )


def structure(d, a):
    n = d["stations"]
    reachable = len(a["launch_station"])
    patterns = len(a["irredundant_demand"])
    deg = np.bincount(a["edge_to"], minlength=n)
    return dict(
        alternate_terminal_coverage=bool(np.min(np.diff(a["cover_ptr"])) >= 2),
        multiple_shared_relay_choices=bool(np.min(deg) >= 2 and reachable < n),
        actual_reach_limited_flights=bool(
            np.all((a["length"] > 0) & (a["length"] <= 2 * d["radius"] + 1e-9))
        ),
        multiple_sources=bool(len(np.unique(a["launch_hub"])) >= 2),
        diverse_nonredundant_coverage=bool(patterns >= 2 and patterns <= d["customers"]),
        positive_cost_tradeoff=bool(d["distance_upper"] > 0 and 0 < d["theta"] < 1),
    )


PROBLEM = "P0164"
EXTENSION = False
SCOPE = "充电中继站布局与可达性模型"
DIFFERENCE = "按多源最短路森林表示可达路线，各终点仍承担全程距离，多个终点共同使用的路段仍逐终点计费。"
RETIRED_OPTIONS = {"--size": "711", "--sparse-coverage": None}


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
