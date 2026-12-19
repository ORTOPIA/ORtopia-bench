#!/usr/bin/env python3
"""P0028 · 多式联运班次定价与货主服务选择

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, no, na, nb, nd = (
        (4, 1, 2, 2, 1) if smoke else (480, 2, 4, 5, 2) if medium else (26000, 4, 8, 10, 3)
    )
    nfreq = 2 if smoke else 3
    sizes = (no * na, na * nb, nb * nd, no * nd, na * nd, 1)
    ne = sum(sizes)
    # Add bypasses and one lateral transfer between distinct first hubs.
    origin = rng.integers(no, size=n)
    destination = rng.integers(nd, size=n)
    q = rng.uniform(1.2, 6.5, n)
    grids = np.column_stack(
        [
            rng.integers(lo, hi, ne)
            for lo, hi in ([(16, 25), (45, 67)] if smoke else [(16, 27), (31, 46), (50, 73)])
        ]
    )
    mode = rng.integers(0, 3, ne)
    # Road access and rail/water trunk services coexist in every network.
    mode[0] = 0
    mode[no * na] = 1
    mode[no * na + 1] = 2
    modes_hr = np.array([5.0, 8.0, 11.0])
    travel = modes_hr[mode] * rng.uniform(0.82, 1.24, ne)
    unit_cost = np.array([9.0, 4.0, 3.0])[mode] * rng.uniform(0.82, 1.22, ne)
    risk = np.choose(mode, [0.0, 0.34, 0.6]) * travel * rng.uniform(0.72, 1.23, ne)
    # Quantities per departure come from available representative fleet sizes.
    baseline = np.concatenate([np.full(size, q.sum() / size) for size in sizes])
    baseline[sum(sizes[:3]):] *= .25
    capacity = baseline * rng.uniform(0.66, 1.32, ne) / grids[:, -1]
    fixed = baseline * rng.uniform(0.8, 3.9, ne) / grids[:, -1]
    vot = rng.uniform(0.54, 1.77, n)
    vor = rng.uniform(0.2, 1.65, n)
    outside = rng.uniform(78, 153, n)
    competing = rng.random(n) < 0.68
    competitor = rng.uniform(75, 142, n)
    deadline = rng.uniform(44, 81, n)
    first,second = rng.choice(na,2,replace=False)
    count = na*nb + 1 + na + nb + 1
    paths = np.full((no,nd,count,4),-1,dtype=np.int32)
    direct = sum(sizes[:3])
    skip = direct+sizes[3]
    # Longer hauls make the express bypass more expensive per departure.
    travel[direct:ne-1] *= 1.6
    unit_cost[direct:ne-1] *= 2.2
    risk[direct:ne-1] *= 1.6
    for src in range(no):
        for dst in range(nd):
            routes=[(direct+src*nd+dst,)]
            for i in range(na):
                routes.append((src*na+i,skip+i*nd+dst))
                for j in range(nb):
                    routes.append((src*na+i,sizes[0]+i*nb+j,sizes[0]+sizes[1]+j*nd+dst))
            routes.append((src*na+first,ne-1,skip+second*nd+dst))
            for j in range(nb):
                routes.append((src*na+first,ne-1,sizes[0]+second*nb+j,sizes[0]+sizes[1]+j*nd+dst))
            for k,route in enumerate(routes):
                paths[src,dst,k,:len(route)]=route
    changes = np.sum((mode[paths[..., :-1]] != mode[paths[..., 1:]]) & (paths[...,1:]>=0),axis=-1)
    a = dict(
        origin=origin,
        destination=destination,
        paths=paths,
        path_length=(paths>=0).sum(axis=-1),
        travel=travel,
        mode=mode,
        tariff=unit_cost,
        unreliable=risk,
        grids=grids,
        capacity=capacity,
        fixed=fixed,
        transfer_time=2.2 * changes,
        transfer_tariff=1.1 * changes,
        q=q,
        vot=vot,
        vor=vor,
        outside=outside,
        competing=competing,
        competitor=competitor,
        deadline=deadline,
    )
    return (
        dict(
            orders=n,
            sources=no,
            terminals_a=na,
            terminals_b=nb,
            receivers=nd,
            waiting_charge=0.44,
            idle_charge=0.19,
            period=720,
            model="Discrete-frequency shipper equilibrium; path price recovered at the least outside offer, with exact arc-level customer-weighted waiting costs",
        ),
        a,
    )


def market(d, a):
    paths = a["paths"][a["origin"], a["destination"]]
    wait = np.where(a["mode"][:, None] == 0, 0.0, d["period"] / (2 * a["grids"]))
    def total(x):
        return np.where(paths>=0,x[paths],0.).sum(axis=2)
    base = total(a["travel"]) + a["transfer_time"][a["origin"], a["destination"]]
    unreliable = total(a["unreliable"])
    tariff = total(a["tariff"]) + a["transfer_tariff"][a["origin"], a["destination"]]
    reservation = np.where(a["competing"], np.minimum(a["outside"], a["competitor"]), a["outside"])
    # Positive carrier flow requires both on-time delivery and a nonnegative
    # price at the cheapest competing/outside generalized cost.
    maxwait = np.minimum(
        a["deadline"][:, None] - base,
        (reservation[:, None] - a["vor"][:, None] * unreliable) / a["vot"][:, None] - base,
    )
    low = total(wait.min(axis=1))
    high = total(wait.max(axis=1))
    k, l = (z.astype(np.int32) for z in np.nonzero(low <= maxwait))
    arcs = paths[k, l]
    ceilings = maxwait[k, l]
    upper = high[k, l]
    uncertain = np.flatnonzero(ceilings < upper).astype(np.int32)
    profit = reservation[k] - a["vot"][k] * base[k, l] - a["vor"][k] * unreliable[k, l] - tariff[k, l]
    return k, l, arcs, uncertain, ceilings, upper, profit, wait


def structure(d, a):
    k, l, arcs, gate, ceil, hi, profit, wait = market(d, a)
    count = np.bincount(k, minlength=d["orders"])
    profiles = np.column_stack(
        (a["vot"], a["vor"], a["deadline"], a["outside"], a["competitor"], a["q"])
    )
    capacity = a["capacity"] * a["grids"][:, -1]
    potential = np.zeros(len(capacity))
    for edge in range(len(capacity)):
        shippers = np.unique(k[np.any(arcs == edge, axis=1)])
        potential[edge] = a["q"][shippers].sum()
    checks = dict(
        all_shipments_have_unique_customer_economics=bool(
            len(np.unique(profiles, axis=0)) == d["orders"]
        ),
        jointly_competing_paths=bool(np.any(count >= 2) and np.max(np.bincount(arcs[arcs>=0])) > 1),
        frequency_changes_deliverability=bool(
            len(gate) > 0 and np.any(wait.max(axis=1) > wait.min(axis=1))
        ),
        arc_capacity_can_bind=bool(np.any(potential > capacity)),
        multimodal_connections=bool(np.unique(a["mode"]).size == 3 and np.any(a["transfer_time"] > 0)),
        competition_and_reservation=bool(np.any(a["competing"]) and np.all(a["outside"] > 0)),
    )
    if d["orders"] == 26000:
        # Time and reservation pruning changes the path and delivery-gate counts.
        edges, levels = a["grids"].shape
        scheduled = int(np.count_nonzero(a["mode"]))
        variables = edges * levels + len(k) + len(gate) + scheduled * levels
        rows = 2 * edges + d["orders"] + 2 * len(gate) + scheduled * (levels + 1)
        checks["large_model_size"] = min(variables, rows) > 1_000_000
    return checks


PROBLEM = "P0028"
EXTENSION = False
SCOPE = "多式联运离散班次与货主均衡定价"
DIFFERENCE = "在共享网络上选择班次；按外部报价恢复路径价格，逐弧计算不同货主的等待成本。"
RETIRED_OPTIONS = {"--template": "1", "--orders": "580000"}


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
