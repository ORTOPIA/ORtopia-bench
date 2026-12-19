#!/usr/bin/env python3
"""P0451 · 共享自动驾驶电动汽车派车与顾客指派问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    nx, ny = (5, 4) if small else (47, 41) if medium else (511, 497)
    nz = nx * ny
    gx = np.r_[0.0, np.cumsum(rng.uniform(0.86, 1.12, nx - 1))]
    gy = np.r_[0.0, np.cumsum(rng.uniform(0.86, 1.12, ny - 1))]
    fleet = np.resize(np.array([1, 3, 2, 2]), nz)
    rng.shuffle(fleet)
    home = np.repeat(np.arange(nz, dtype="i4"), fleet)
    V = len(home)
    hx = home % nx
    hy = home // nx
    # Each car is at its observed position on one incident road.
    horizontal = rng.random(V) < 0.5
    right = rng.choice([-1, 1], V)
    xx = hx + horizontal * right
    yy = hy + (~horizontal) * right
    xx = np.where((xx < 0) | (xx >= nx), 2 * hx - xx, xx)
    yy = np.where((yy < 0) | (yy >= ny), 2 * hy - yy, yy)
    f = rng.uniform(0.04, 0.96, V)
    posx = gx[hx] + f * (gx[xx] - gx[hx])
    posy = gy[hy] + f * (gy[yy] - gy[hy])
    required = np.column_stack((rng.uniform(3.2, 5.8, nz), rng.uniform(8.5, 12.0, nz)))
    return dict(
        model_scope="原模型内变参",
        tradeoff=1.55,
        paper_difference="单时刻调度；每个交通区有两个不同的客户电量节点，车辆位于实测型连续道路位置。以矩形街网最短行驶时间和途中补足电量的时间报价，仅交错路口有充电设施。正成本系数的匹配可以舍弃，保留全部可能改善目标的跨区边。",
    ), dict(
        charger=((np.arange(nz)%nx+np.arange(nz)//nx)%2==0),
        gx=gx,
        gy=gy,
        home=home,
        x=posx,
        y=posy,
        battery=rng.uniform(6.2, 16.5, V),
        rate=rng.uniform(2.0, 4.0, V),
        required=required,
        waiting=rng.integers(3, 7, (nz, 2)),
    )


def price(d, a, vehicle, z):
    nx = len(a["gx"])
    travel = np.abs(a["x"][vehicle] - a["gx"][z % nx]) + np.abs(a["y"][vehicle] - a["gy"][z // nx])
    shortage = np.maximum(0, travel[..., None] + a["required"][z] - a["battery"][vehicle, None])
    # When the destination lacks a charger, one of its neighbors
    # minimizes the Manhattan detour. All neighbors are charging sites.
    via=np.where(a["charger"][z],travel,np.inf)
    for step in (-1,1,-nx,nx):
        j=z+step
        valid=(j>=0)&(j<len(a["charger"]))
        j=np.clip(j,0,len(a["charger"])-1)
        valid &= (np.abs(j%nx-z%nx)+np.abs(j//nx-z//nx)==1)&a["charger"][j]
        first=np.abs(a["x"][vehicle]-a["gx"][j%nx])+np.abs(a["y"][vehicle]-a["gy"][j//nx])
        last=np.abs(a['gx'][j%nx]-a['gx'][z%nx])+np.abs(a['gy'][j//nx]-a['gy'][z//nx])
        via=np.minimum(via,np.where(valid,first+last,np.inf))
    length=np.where(shortage>0,via[...,None],travel[...,None])
    amount=np.maximum(0,length+a['required'][z]-a['battery'][vehicle,None])
    return d["tradeoff"]*(length+amount/a["rate"][vehicle,None])-a["waiting"][z]


def _assignment_scale(d, a):
    # Only nonpositive-cost edges remain in the matching model. Count a
    # subset of them and their distinct vehicle and customer endpoints.
    h = a["home"]
    if len(h) < 500_000:
        return True
    width = len(a["gx"])
    customers = np.zeros_like(a["waiting"], dtype=bool)
    cars = np.arange(len(h))
    available = np.zeros(len(h), dtype=bool)
    edges = 0
    neighbor = np.where(h % width == width - 1, h - 1, h + 1)
    for zone in (h, neighbor):
        take = price(d, a, cars, zone) <= 0
        available |= take.any(axis=1)
        np.logical_or.at(customers, zone, take)
        edges += np.count_nonzero(take)
    rows = np.count_nonzero(available) + np.count_nonzero(customers)
    return min(edges, rows) > 1_000_000


def structure(d, a):
    nx = len(a["gx"])
    nz = len(a["required"])
    h = a["home"]
    fleet = np.bincount(h, minlength=nz)
    offset = np.r_[0, fleet.cumsum()[:-1]]
    # In any within-zone assignment, a three-car zone has an idle vehicle
    # and a neighboring one-car zone has an unserved HOL customer. Check pairs
    # where every such combination saves money, independently of a proposed assignment.
    good = 0
    for step in (1, -1, nx, -nx):
        origin = np.flatnonzero(fleet == 3)
        dest = origin + step
        take = (dest >= 0) & (dest < nz)
        if abs(step) == 1:
            take &= origin // nx == dest // nx
        origin, dest = origin[take], dest[take]
        take = fleet[dest] == 1
        origin, dest = origin[take], dest[take]
        if len(origin):
            cars = offset[origin, None] + np.arange(3)
            costs = price(d, a, cars, np.broadcast_to(dest[:, None], cars.shape))
            good += int(np.count_nonzero(costs.max(axis=(1, 2)) < -1e-6))
    return dict(
        assignment_scale=_assignment_scale(d, a),
        strictly_profitable_cross_zone_augmentation=bool(good > 0),
        two_charge_levels=bool(np.all(a["required"][:, 1] > a["required"][:, 0])),
        unique_road_positions=bool(len(np.unique(np.column_stack((a["x"], a["y"])), axis=0)) == len(h)),
        charging_can_change_dispatch_price=bool(
            a["battery"].min() < a["required"].max() and a["battery"].max() > a["required"].max()
        ),
        heterogeneous_waiting=bool(np.ptp(a["waiting"]) > 0),
    )


PROBLEM = "P0451"
EXTENSION = False
SCOPE = "原模型内变参"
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
