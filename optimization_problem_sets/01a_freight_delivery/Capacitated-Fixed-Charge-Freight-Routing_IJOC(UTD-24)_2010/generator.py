#!/usr/bin/env python3
"""P0007 · 有固定启用费用的不可拆分货物运输

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    ns, nt, b = (3, 3, 2) if smoke else (42, 47, 3) if medium else (353, 367, 4)
    groups = ns * nt
    repeat = rng.choice(groups, max(2,groups//4), replace=False)
    pairs = np.r_[rng.permutation(groups), repeat].astype("i4")
    n = pairs.size
    origin, destination = np.divmod(pairs, nt)
    demand = rng.uniform(2, 10, n)
    size = ns * b + b * b + b * nt
    groups = ns * nt
    unit = np.r_[rng.uniform(1, 9, size), rng.uniform(13, 32, groups)]
    fixed = np.r_[rng.uniform(25, 95, size), rng.uniform(20, 120, groups)]
    capacity = np.r_[
        rng.uniform(0.57, 1.17, ns * b) * n * 6 / (ns * b),
        rng.uniform(0.65, 1.19, b * b) * n * 6 / (b * b),
        rng.uniform(0.58, 1.09, b * nt) * n * 6 / (b * nt),
        np.full(groups, max(100, 20 * n // groups)),
    ]
    # A feasible split sends the repeated shipments through a first-layer
    # shortcut. Capacity on the direct arcs covers each separate order only.
    loads = np.bincount(pairs,weights=demand,minlength=groups)
    peak = np.zeros(groups)
    np.maximum.at(peak,pairs,demand)
    capacity[size:] = peak + (loads-peak)*rng.uniform(.05,.75,groups)
    choice = rng.integers(0,b,len(repeat))
    first = origin[groups:]*b + choice
    last = choice*nt + destination[groups:]
    required = np.bincount(first,weights=demand[groups:],minlength=ns*b)
    capacity[:ns*b] = np.maximum(capacity[:ns*b],required*rng.uniform(1.03,1.2,ns*b))
    extra = np.bincount(last,weights=demand[groups:],minlength=b*nt)
    capacity = np.r_[capacity,np.maximum(extra*1.15,rng.uniform(7,16,b*nt))]
    unit = np.r_[unit,rng.uniform(3,14,b*nt)]
    fixed = np.r_[fixed,rng.uniform(25,97,b*nt)]
    return dict(
        sources=ns,
        destinations=nt,
        hubs_per_layer=b,
        model="unsplittable path fixed-charge network flow",
        model_scope="原模型内变参",
        paper_difference="多票可共用直达弧，另有一层和两层枢纽路径。",
    ), dict(
        origin=origin,
        destination=destination,
        demand=demand,
        unit_cost=unit,
        fixed_cost=fixed,
        capacity=np.maximum(1, capacity),
    )


def routeids(d, a):
    b, ns, nt = d["hubs_per_layer"], d["sources"], d["destinations"]
    o = a["origin"]
    t = a["destination"]
    n = len(o)
    v = np.arange(b)
    p = np.repeat(v, b)
    q = np.tile(v, b)
    l1 = o[:, None] * b + p
    l2 = np.broadcast_to(ns * b + p * b + q, l1.shape)
    l3 = ns * b + b * b + q * nt + t[:, None]
    direct = ns * b + b * b + b * nt + o * nt + t
    return l1, l2, l3, direct


def shortcut_ids(d,a):
    b, ns, nt = d["hubs_per_layer"], d["sources"], d["destinations"]
    start = ns*b + b*b + b*nt + ns*nt
    return (a["origin"][:,None]*b + np.arange(b),
            start + np.arange(b)*nt + a["destination"][:,None])


def paths(d,a):
    # Arc IDs grouped by number of legs. Each row is for a shipment.
    i,j,k,direct = routeids(d,a)
    return {1:(direct[:,None],),2:shortcut_ids(d,a),3:(i,j,k)}


def structure(d, a):
    i, j, k, direct = routeids(d, a)
    c = a["unit_cost"]
    cost = c[i] + c[j] + c[k]
    groups = a["origin"] * d["destinations"] + a["destination"]
    # For singleton OD groups one direct fixed charge can be avoided.
    single = np.bincount(groups)[groups]==1
    load = a["demand"][:, None]
    cap, fixed = a["capacity"], a["fixed_cost"]
    fits = (load <= cap[i]) & (load <= cap[j]) & (load <= cap[k])
    direct_cost = load[:, 0] * c[direct] + fixed[direct]
    transfer_cost = load * cost + fixed[i] + fixed[j] + fixed[k]
    return dict(
        profitable_transfer=bool(np.any(single[:,None] & fits & (transfer_cost < direct_cost[:, None]))),
        all_direct_and_two_layer_paths=cost.shape[1] >= 4,
        nonconstant_route_cost=bool(np.all(np.ptp(cost, axis=1) > 0)),
        alternatives_to_all_hubs=bool(np.all(a["capacity"][direct] >= a["demand"])),
        positive_opening_tradeoffs=bool(np.all(a["fixed_cost"] > 0)),
        distinct_and_repeated_od=1<len(np.unique(groups))<len(groups),
        shortcut_paths=bool(np.all(shortcut_ids(d,a)[1] < cap.size)),
    )


PROBLEM = "P0007"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "2002"}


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
