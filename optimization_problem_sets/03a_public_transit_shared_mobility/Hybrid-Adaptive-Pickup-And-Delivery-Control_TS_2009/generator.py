#!/usr/bin/env python3
"""P0483 · 动态接送任务的两步预测分派

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    side = 32
    n = 7 if smoke else 53 if medium else 257
    coords = np.column_stack(
        np.unravel_index(rng.choice(side * side, n, replace=False), (side, side))
    ).astype(np.int16)
    origins, dest = np.nonzero(~np.eye(n, dtype=bool))
    k = len(origins)
    total = 1 << int(np.ceil(np.log2(k)) + 1)
    event = 1 + np.bincount(rng.integers(0, k, total - k), minlength=k)
    v=int(rng.integers(3,6) if smoke else rng.integers(7,11) if medium else rng.integers(14,23))
    capacity=rng.integers(1,4,v,dtype='i2')
    load=np.minimum(capacity,rng.integers(0,3,v,dtype='i2'))
    load[0]=capacity[0]
    anchors=rng.integers(0,side,(v,2),dtype='i2')
    routes=[]
    for c,x in zip(capacity,load):
        # Complete the onboard trips, then serve the pending requests.
        routes.append([-1]*int(x)+[1,-1]*int(rng.integers(1,4)))
    delta=np.array(sum(routes,[]),dtype='i2')
    pointer=np.r_[0,np.cumsum(list(map(len,routes)))]
    points=rng.integers(0,side,(len(delta),2),dtype='i2')
    return dict(
        issued_route="Vehicle i starts with initial_load[i]. Read first_grid[first_ptr[i]:first_ptr[i+1]] with corresponding first_change. Each pending pickup is followed by its delivery.",
        vehicles=v,
        clusters=n,
        forecast_pairs=k,
        forecast_clock=14,
        wait_weight=2,
        excess_passenger_tick_price=16,
        paper_scope="Two-step objective (15)-(16), with load+1 charging driver time and alpha-weighted pickup waits. Distinct synthetic observed OD counts weight all forecasts. Road links have varying positive travel times; pickups and deliveries have varying nonzero transfer times. The paper mentions a capacity penalty without a formula. This extension charges 16 units per excess-passenger time unit, once during actually executed travel/service before the next request and then on its remaining issued routes. An in-progress transfer must finish before a reroute.",
    ), dict(
        coords=coords,
        horizontal=rng.integers(1, 5, side - 1, dtype=np.int16),
        vertical=rng.integers(1, 5, side - 1, dtype=np.int16),
        pickup_dwell=rng.integers(1, 6, n, dtype=np.int16),
        delivery_dwell=rng.integers(1, 5, n, dtype=np.int16),
        origins=origins.astype(np.int16),
        destinations=dest.astype(np.int16),
        frequencies=event.astype(np.int16),
        capacity=capacity,
        initial_load=load,
        anchor_grid=anchors,
        first_grid=points,
        first_ptr=pointer,
        first_change=delta,
        root_grid=rng.integers(6, 26, (2, 2), dtype=np.int16),
    )


def structure(d, a):
    return dict(
        nonconstant_road_speeds=bool(np.ptp(a["horizontal"]) and np.ptp(a["vertical"])),
        positive_transfers=bool(min(a["pickup_dwell"].min(), a["delivery_dwell"].min()) > 0),
        cap_penalty_active=d["excess_passenger_tick_price"] > 0,
        connected_2D_OD_support=len(np.unique(a["coords"], axis=0)) == d["clusters"]
        and d["forecast_pairs"] == d["clusters"] * (d["clusters"] - 1),
        all_pairs_have_observed_positive_counts=bool(
            a["frequencies"].min() > 0 and np.ptp(a["frequencies"]) > 0
        ),
        multiple_competing_vehicles=d["vehicles"] >= 3,
    )


PROBLEM = "P0483"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "论文提出容量罚款但未给公式。本例在已执行行程及已下发的剩余路线中，按每个超额乘客时间单位收取 16 单位，具体改变了两步调度的目标。"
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
