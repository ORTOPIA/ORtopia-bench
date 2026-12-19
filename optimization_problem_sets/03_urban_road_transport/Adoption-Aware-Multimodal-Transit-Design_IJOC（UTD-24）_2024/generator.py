#!/usr/bin/env python3
"""P0027 · 考虑潜在乘客采用意愿的多方式公交网络设计

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    H, R, degree = (6, 18, 2) if smoke else (9, 490, 4) if medium else (24, 38000, 5)
    loc = rng.uniform(0, 1, (H, 2))
    dist = np.linalg.norm(loc[:, None] - loc[None, :], axis=2)
    # Reciprocal corridors admit many balanced directed designs. Include a
    # ring to connect districts, alongside geographic and express alternatives.
    undirected = {tuple(sorted((h, (h + 1) % H))) for h in range(H)}
    for h in range(H):
        neighbors = np.argsort(dist[h])[1 : degree // 2 + 1]
        for other in neighbors:
            undirected.add(tuple(sorted((h, int(other)))))
        for other in rng.choice([i for i in range(H) if i != h], max(1, degree // 4), replace=False):
            undirected.add(tuple(sorted((h, int(other)))))
    edges = sorted((h, k) for pair in undirected for h, k in (pair, pair[::-1]))
    src, dst = np.array(edges, dtype=np.int32).T
    E = len(edges)
    # Express links have short stops. Compute a cost bound for each draw.
    base = 8.6 + 0.9 * dist[src, dst] + rng.uniform(0, 0.9, E)
    stops = rng.uniform(0.15, 2.0, E)
    crowd = rng.uniform(0.05, 1.9, E)
    fast = dst==(src+1)%H
    base[fast]=rng.uniform(8.4,8.8,fast.sum())
    stops[fast]=rng.uniform(.07,.28,fast.sum())
    crowd[fast]=rng.uniform(.04,.27,fast.sum())
    direct_margin=rng.uniform(41.0,50.35,R)
    maxlegs=min(H-1,int(direct_margin.max()/base.min()))
    outs = [np.flatnonzero(src == h) for h in range(H)]
    paths = []
    cutoff=direct_margin.max()

    def walk(h, visited, acc, cost=0.):
        for e in outs[h]:
            nxt = int(dst[e])
            if nxt in visited:
                continue
            bound = cost+base[e]+.24*stops[e]+.15*crowd[e]
            if bound >= cutoff:
                continue
            part = acc + [int(e)]
            paths.append((visited[0], nxt, part))
            if len(part) < maxlegs and bound+8.4 < cutoff:
                walk(nxt, visited + [nxt], part, bound)

    for h in range(H):
        walk(h, [h], [])
    paths.sort(key=lambda x: (x[0], x[1]))
    pe = np.full((len(paths), maxlegs), E, dtype=np.int32)
    path_src = np.empty(len(paths), dtype=np.int16)
    path_dst = np.empty(len(paths), dtype=np.int16)
    for i, (s, t, es) in enumerate(paths):
        path_src[i] = s
        path_dst[i] = t
        pe[i, : len(es)] = es
    # The extra column index denotes padding and contributes zero cost.
    pbase = np.r_[base, 0][pe].sum(axis=1)
    pstops = np.r_[stops, 0][pe].sum(axis=1)
    pcrowd = np.r_[crowd, 0][pe].sum(axis=1)
    primary = rng.integers(H, size=R)
    terminal = (primary + rng.integers(1, H, size=R)) % H
    # Two access and two egress hubs, with distinct on-demand feeder costs.
    # Separate ends ensure a shuttle-only user can always take the direct ride.
    near = dist[primary].copy()
    near[np.arange(R), primary] = np.inf
    near[np.arange(R), terminal] = np.inf
    alternate = near.argmin(axis=1)
    far = dist[terminal].copy()
    for excluded in (terminal, primary, alternate):
        far[np.arange(R), excluded] = np.inf
    home = np.column_stack((primary, alternate))
    dest = np.column_stack((terminal, far.argmin(axis=1)))
    first = rng.uniform(0.7, 4, (R, 2))
    last = rng.uniform(0.7, 4, (R, 2))
    aweight = rng.uniform(0.24, 1.85, R)
    bweight = rng.uniform(0.15, 1.6, R)
    fallback = np.min(first, axis=1) + np.min(last, axis=1) + direct_margin
    willingness = rng.uniform(22, 45, R)
    weight = rng.integers(1, 9, R)
    latent = rng.random(R) < 0.67
    if smoke:
        latent[:2] = [True, False]
    rows, ids, costs, accept, modes = [], [], [], [], []
    for s in range(H):
        for t in range(H):
            if s == t:
                continue
            riders = np.flatnonzero(np.any(home == s, axis=1) & np.any(dest == t, axis=1))
            candidates = np.flatnonzero((path_src == s) & (path_dst == t))
            if not len(riders) or not len(candidates):
                continue
            fi = (home[riders, 0] != s).astype(np.int8)
            li = (dest[riders, 0] != t).astype(np.int8)
            feeder = first[riders, fi] + last[riders, li]
            cmp = (
                pbase[candidates]
                + aweight[riders, None] * pstops[candidates]
                + bweight[riders, None] * pcrowd[candidates]
            )
            cmp += feeder[:, None]
            i, j = np.nonzero(cmp < fallback[riders, None])
            passenger = riders[i].astype(np.int32)
            path_id = candidates[j].astype(np.int32)
            rows.append(passenger)
            ids.append(path_id)
            costs.append(cmp[i, j])
            modes.append(2 * fi[i] + li[i])
            # The adoption rule reflects physical ride and transfer time.
            accept.append(pbase[path_id] + pstops[path_id] + feeder[i] < willingness[passenger])
    trip = np.concatenate(rows)
    pi = np.concatenate(ids)
    unique, pi = np.unique(pi, return_inverse=True)
    adj = pe[unique]
    fixed = np.flatnonzero(((src == 0) & (dst == 1)) | ((src == 1) & (dst == 0)))
    design_cost = R / E * rng.uniform(3, 25, E)
    data = dict(
        edge_from=src,
        edge_to=dst,
        opening=design_cost,
        fixed=fixed,
        edge_base=base,
        edge_stops=stops,
        edge_crowd=crowd,
        home=home,
        dest=dest,
        access=first,
        egress=last,
        stop_weight=aweight,
        crowd_weight=bweight,
        direct=fallback,
        willingness=willingness,
        feeders=np.concatenate(modes),
        latent=latent,
        passengers=weight,
        path_edges=adj,
        trip=trip,
        path=pi.astype(np.int32),
        route_cost=np.concatenate(costs),
        accepted=np.concatenate(accept),
    )
    return (
        dict(
            hubs=H,
            trips=R,
            edges=E,
            fare=18.0,
            maximum_relevant_bus_legs=maxlegs,
            model="P-Path with two access and two egress shuttles, a direct shuttle, all nondominated bus paths, balanced shared links and heterogeneous adoption",
        ),
        data,
    )


def structure(d, a):
    E = d["edges"]
    accepted = a["accepted"] & a["latent"][a["trip"]]
    n = np.bincount(a["trip"][accepted], minlength=d["trips"])
    costs = a["route_cost"][accepted]
    checks = dict(
        balanced_network_has_alternative_corridors=bool(
            E > d["hubs"] and np.unique(a["edge_from"]).size == d["hubs"]
        ),
        complete_enumeration_by_positive_cost=bool(
            (1+d["maximum_relevant_bus_legs"]) * a["edge_base"].min()
            > np.max(a["direct"] - a["access"].min(axis=1) - a["egress"].min(axis=1))
        ),
        feasible_distinct_feeder_pairs=bool(np.unique(a["feeders"]).size == 4),
        no_optional_reward_for_unselected_superpaths=bool(
            2 * a["edge_base"].min() + a["access"].min() + a["egress"].min() > d["fare"]
        ),
        longer_routes=bool(np.max(np.sum(a["path_edges"]<E,axis=1))>=5),
        competing_adoption_paths=bool(n.max() > 1),
        heterogeneous_preferences=bool(np.unique(a["stop_weight"]).size == d["trips"]),
        actual_core_and_latent_customers=bool(np.any(a["latent"]) and np.any(~a["latent"])),
        alternative_paths_share_services=bool(
            len(a["path"]) > len(a["path_edges"])
            and np.max(np.bincount(a["path_edges"][a["path_edges"] < E])) > 1
        ),
        acceptance_varies=bool(np.any(accepted) and np.any(a["latent"][a["trip"]] & ~a["accepted"])),
    )
    if d["trips"] == 38000:
        # Each retained path and trip-path incidence gives both a variable
        # and a row, even before counting network and adoption constraints.
        checks["large_model_size"] = len(a["path_edges"]) + len(a["trip"]) > 1_000_000
    return checks


PROBLEM = "P0027"
EXTENSION = False
SCOPE = "P-Path 公交网络设计"
DIFFERENCE = "异质出行者可选接入、接出或直达接驳；共享公交线路必须平衡，旅客对开行网络作出选择。"
RETIRED_OPTIONS = {"--core-market": None, "--size": "166700"}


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
