#!/usr/bin/env python3
"""P0209 · 日前分区电力市场出清

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    G, C, K = (15, 23, 2) if smoke else (1100, 5450, 4) if medium else (84_000, 417_000, 5)
    n = dict(small=8,medium=16,large=32)['small' if smoke else 'medium' if medium else 'large']
    market=np.repeat(np.arange(4,dtype=np.int8),n//4)
    cycle=np.arange(n,dtype=np.int8)
    options=[(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
    chords=np.array([options[i] for i in rng.choice(len(options),n,replace=False)],dtype=np.int8)
    tail=np.r_[cycle,chords[:,0]]
    head=np.r_[np.roll(cycle,-1),chords[:,1]]
    gn=rng.permutation(np.arange(G)%n).astype(np.int8)
    cn=rng.permutation(np.arange(C)%n).astype(np.int8)
    H = G // 3
    minrun = rng.integers(2, 8, H)
    qr = rng.integers(3, 10, G)
    e = rng.integers(4, 13, (G, K))
    qu = (e.sum(axis=1) * rng.uniform(0.75, 0.99, G)).astype(int) + np.r_[
        minrun, np.zeros(G - H, dtype=int)
    ]
    zone_price = np.array([28, 42, 63, 74])
    price = zone_price[market[gn], None] + rng.uniform(-16.0, 24.0, (G, K))
    q = rng.integers(3, 12, C)
    value = rng.uniform(36.0, 128.0, C)
    area = market[gn] // 2
    need = np.maximum(
        1, (np.bincount(area, weights=qr, minlength=2) * rng.uniform(0.24, 0.41, 2)).astype(int)
    )
    tariff = rng.uniform(54, 97, 2)
    start = minrun * rng.uniform(34.0, 68.0, H) + rng.uniform(5.0, 40.0, H)
    bound = (minrun + e[:H].sum(axis=1)) * max(value.max(), price.max()) + qr[:H] * tariff.max()
    demand = np.bincount(cn, weights=q, minlength=n).astype(int)
    # The projection uses physical RT capacities and fixed nominal demand from (8),
    # distinct from accepted day-ahead bids. All units at a node can redispatch.
    cap = qu.copy()
    nodecap = np.bincount(gn, weights=cap, minlength=n)
    for node in range(n):
        ids = gn == node
        headroom = max(1, int(np.ceil(1.35 * demand[node] / max(1, nodecap[node]))))
        cap[ids] *= headroom
    rated = np.maximum(1, np.round(demand.mean() * rng.uniform(0.075, 0.24, len(tail)))).astype(int)
    return dict(
        generators=G,
        slow=H,
        orders_per_generator=K,
        consumers=C,
        zones=4,
        nodes=n,
        reserve_areas=2,
        paper_distinction="Restores the paper's day-ahead FBMC-EP only. New synthetic bids, generators and network replace the paired test data. EC.29 is retained literally: its negative fast-generator surplus permits an arbitrarily large dual lift, so passing it does not establish strict European economic price support. The separate real-time settlement model is outside the archived problem.",
        scope="Day-ahead FBMC-EP EC.22--29. Four multi-bus zones with multiple intrazonal redispatch coordinates. Both generator classes, heterogeneous block bids and demand response, reserve and every single-line outage are present. The negative fast surplus in printed EC.29 is retained.",
    ), dict(
        market=market,
        tail=tail,
        head=head,
        susceptance=rng.integers(2, 8, len(tail)),
        thermal=rated,
        gn=gn,
        cn=cn,
        qr=qr,
        ql=minrun,
        qg=qu,
        rtcap=cap,
        bid_qty=e,
        bid_price=price,
        load_qty=q,
        load_price=value,
        start=start,
        M=bound,
        need=need,
        reserve_price=tariff,
    )


def structure(d, a):
    z = a["market"][a["gn"]]
    load = np.bincount(a["market"][a["cn"]], weights=a["load_qty"], minlength=4)
    offered = np.bincount(z, weights=a["bid_qty"].sum(axis=1), minlength=4)
    return dict(
        full_classes=0 < d["slow"] < d["generators"],
        multiple_prices_in_each_zone=all(np.ptp(a["bid_price"][z == i]) > 1 for i in range(4)),
        unpaired_supply_and_demand=bool(np.all(load != offered)),
        meshed_multibus_zone=len(a["tail"]) > d["nodes"] and len(set(a["market"])) < len(a["market"]),
        reserve_competes_for_unit_capacity=bool(
            np.all(
                a["qr"] + a["bid_qty"].sum(axis=1)
                > a["qg"] - np.r_[a["ql"], np.zeros(d["generators"] - d["slow"])]
            )
        ),
    )


PROBLEM = "P0209"
EXTENSION = False
SCOPE = "Day-ahead FBMC-EP EC.22--29. Four multi-bus zones with multiple intrazonal redispatch coordinates. Both generator classes, heterogeneous block bids and demand response, reserve and every single-line outage are present. The negative fast surplus in printed EC.29 is retained."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "250002"}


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
