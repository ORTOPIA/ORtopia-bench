#!/usr/bin/env python3
"""P0411 · 将航空货物分配到给定路径并记录未满足量

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, h, o, d = (16, 3, 3, 3) if smoke else (10007, 4, 15, 12) if medium else (1_000_003, 5, 97, 89)
    # Each service h consists of a first arrival, a transfer flight and an onward
    # departure bank. Orders may take every connecting service for their OD.
    origin = rng.integers(o, size=n, dtype="i4")
    destination = rng.integers(d, size=n, dtype="i4")
    demand = rng.integers(2, 10, size=n, dtype="i2")
    yield_ = rng.integers(28, 84, size=n, dtype="i2")
    penalty = rng.integers(4, 34, size=n, dtype="i2")
    cost = rng.integers(6, 51, size=(n, h), dtype="i2")
    # Independent design capacity per flight, based on anticipated network volume.
    capacities = (
        np.r_[
            rng.uniform(0.64, 1.12, o * h) * n * 5.5 / (o * h),
            rng.uniform(0.66, 1.15, h) * n * 5.5 / h,
            rng.uniform(0.62, 1.12, h * d) * n * 5.5 / (h * d),
        ]
        .clip(2)
        .astype("i4")
    )
    # A subset of requests can also use a direct OD service. Other
    # requests have one unavailable connecting bank; -1 means no such leg.
    direct=rng.random(n)<.55
    offered=np.ones((n,h+1),dtype=bool)
    missing=np.flatnonzero(rng.random(n)<.35)
    offered[missing,rng.integers(h,size=len(missing))]=False
    offered[:,h]=direct
    capacities=np.r_[capacities,np.maximum(3,rng.uniform(.45,.92,o*d)*5.5*n/(o*d)).astype("i4")]
    cost=np.column_stack((cost,rng.integers(12,60,n,dtype='i2')))
    return dict(
        model="cargo routing on connecting flights",
        origins=o,
        destinations=d,
        banks=h,
        leg_encoding="h connecting banks followed by a direct OD column. Omit unavailable columns per offered. Negative leg IDs are padding.",
    ), dict(
        offered=offered,
        origin=origin,
        destination=destination,
        demand=demand,
        yield_per_unit=yield_,
        unserved_penalty=penalty,
        cost=cost,
        capacity=capacities,
    )


def legs(desc, a):
    h, o, d = desc["banks"], desc["origins"], desc["destinations"]
    origin = a["origin"]
    destination = a["destination"]
    bank = np.arange(h)
    return (
        np.column_stack((origin[:, None] * h + bank, o*h+h+h*d+origin*d+destination)),
        np.column_stack((o*h+np.broadcast_to(bank,(len(origin),h)),np.full(len(origin),-1)) ),
        np.column_stack((o*h+h+bank*d+destination[:,None],np.full(len(origin),-1))),
    )


def structure(d, a):
    h = d["banks"]
    n = len(a["demand"])
    ids = np.where(a["offered"],a["cost"],np.inf).argmin(axis=1)
    l = legs(d, a)
    loads = sum(
        np.bincount(np.maximum(0,t),weights=a["demand"]*(t>=0),minlength=len(a["capacity"])) for t in (x[np.arange(n), ids] for x in l)
    )
    # Routes with a smaller net return than rejecting an order do not
    # constitute genuine alternatives to using the cheapest bank.
    attractive = a["cost"] < (a["yield_per_unit"] + a["unserved_penalty"])[:, None]
    viable = np.count_nonzero(attractive & a["offered"], axis=1)
    return dict(
        profitable_competing_routes=bool(np.mean(viable >= 3) > 0.5 and np.unique(ids).size >= 3),
        connecting_and_direct=bool(a["offered"][:,-1].any() and np.all(l[0][:,:h]<l[1][:,:h])),
        multiple_routes=h >= 3,
        cheapest_choices_exceed_flight_capacity=bool(np.any(loads > a["capacity"])),
        varied_shipping_costs=bool(np.ptp(a["cost"]) > 0),
    )


PROBLEM = "P0411"
EXTENSION = False
SCOPE = "含航段容量的航空货运中转网络"
DIFFERENCE = "整数货运批量在经枢纽衔接的航班方案之间分配，多个货流共用航段容量，并允许拒运。"
RETIRED_OPTIONS = {"--size": "750002"}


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
