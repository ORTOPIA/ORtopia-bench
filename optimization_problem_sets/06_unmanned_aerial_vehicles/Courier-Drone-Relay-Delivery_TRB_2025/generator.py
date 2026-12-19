#!/usr/bin/env python3
"""P0010 · 无人机与配送员接力的订单接收和运输安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def dist(a, b):
    return np.linalg.norm(a - b, axis=-1)


def _draw(rng, smoke, medium=False):
    orders, riders, drones, stations = (
        (2, 2, 2, 6) if smoke else (30, 4, 8, 16) if medium else (288, 5, 32, 36)
    )
    merchants = rng.uniform(0, 16, (orders, 2))
    recipients = rng.uniform(0, 16, (orders, 2))
    hubs = rng.uniform(0, 16, (stations, 2))
    k = 3 if smoke else 4 if medium else 5
    pickup = np.argsort(dist(merchants[:, None], hubs[None, :]), axis=1)[:, :k]
    drop_dist = dist(recipients[:, None], hubs[None, :])
    np.put_along_axis(drop_dist, pickup, np.inf, axis=1)
    drop = np.argsort(drop_dist, axis=1)[:, :k]
    start = np.vstack((np.repeat(merchants, k, axis=0), hubs[drop.ravel()]))
    end = np.vstack((hubs[pickup.ravel()], np.repeat(recipients, k, axis=0)))
    depot = rng.uniform(0, 16, (riders, 2))
    finish = rng.uniform(0, 16, (riders, 2))
    launch = rng.uniform(0, 16, (drones, 2))
    service = 2 + rng.uniform(0.7, 1.4, 2 * k * orders) + 1.30 * dist(start, end)
    # Each order's station options share the customer's completion deadline.
    deadline = rng.uniform(52, 96, orders)
    # The first stage permits different pickup cutoffs as merchants close.
    latest = np.r_[
        np.repeat(rng.uniform(26, 51, orders), k), np.repeat(deadline, k) - service[k * orders :]
    ]
    labor_time = 1.30 * dist(end[:, None, :], start[None, :, :])
    reposition = 0.63 * dist(launch[:, None, :], end[None, : k * orders, :])
    flights = 0.9 + 0.63 * dist(hubs[pickup][:, :, None, :], hubs[drop][:, None, :, :])
    a = dict(
        order_value=rng.uniform(55, 119, orders),
        latest=latest,
        service=service,
        empty=labor_time,
        first=1.30 * dist(depot[:, None, :], start[None, :, :]),
        last=1.30 * dist(end[None, :, :], finish[:, None, :]),
        courier_release=rng.uniform(0, 15, riders),
        drone_release=rng.uniform(0, 24, drones),
        courier_limit=rng.uniform(37, 87, riders),
        drone_limit=rng.uniform(10, 20, drones),
        courier_cost=rng.uniform(0.42, 1.23, riders),
        drone_cost=rng.uniform(0.55, 1.48, drones),
        reposition=reposition,
        flight=flights.reshape(-1),
        pickup_station=pickup,
        drop_station=drop,
        origin=start,
        destination=end,
        hubs=hubs,
    )
    return (
        dict(
            orders=orders,
            riders=riders,
            drones=drones,
            alternatives=k,
            model="M1 with aggregated equal-clock edge activation; terminal clocks and travel accounts substituted exactly",
        ),
        a,
    )


def network(d, a):
    o = d["orders"]
    k = d["alternatives"]
    p = k * o
    t = 2 * p
    owner = np.tile(np.repeat(np.arange(o), k), 2)
    task = np.arange(t)
    # Different alternatives of the same type cannot both be chosen; within the
    # same order the only permitted chronological dependency is pickup then delivery.
    possible = (owner[:, None] != owner[None, :]) | ((task[:, None] < p) & (task[None, :] >= p))
    # Earliest direct arrival in a metric is a valid lower bound for any route prefix.
    earliest = np.min(a["courier_release"][:, None] + a["first"], axis=0)
    possible &= earliest[:, None] + a["service"][:, None] + a["empty"] <= a["latest"][None, :] + 1e-9
    u, v = (x.astype("int32") for x in np.nonzero(possible))
    pair_p = np.repeat(np.arange(p, dtype="int32"), k)
    pair_l = p + np.repeat(np.arange(o, dtype="int32") * k, k*k) + np.tile(np.arange(k,dtype="int32"), k * o)
    return u, v, pair_p, pair_l


def structure(d, a):
    o = d["orders"]
    k=d["alternatives"]
    u, v, p, l = network(d, a)
    length = a["reposition"][:, p] + a["flight"]
    checks = dict(
        multiple_pickup_and_drop_stations=bool(
            np.all(np.diff(a["pickup_station"], axis=1) != 0)
            and np.all(np.diff(a["drop_station"], axis=1) != 0)
        ),
        heterogeneous_station_travel=bool(np.ptp(a["flight"]) > 0.5 and np.ptp(a["service"]) > 1),
        non_synchronous_departures=bool(
            np.ptp(a["latest"]) > 3
            and np.ptp(a["drone_release"]) > 1e-5
            and np.ptp(a["courier_release"]) > 1e-5
        ),
        battery_discriminates=bool(
            np.any(length < a["drone_limit"][:, None]) and np.any(length > a["drone_limit"][:, None])
        ),
        cross_order_sequences=bool(
            np.any((u < k * o) & (v < k * o)) and np.any((u >= k * o) & (v < k * o))
        ),
        different_costs_and_duty_budgets=bool(
            np.ptp(a["courier_cost"]) > 0 and np.ptp(a["courier_limit"]) > 0
        ),
    )
    if o == 288:
        # Every feasible transition has a time row and a binary for each rider.
        checks["large_model_size"] = len(u) > 1_000_000
    return checks


PROBLEM = "P0010"
EXTENSION = False
SCOPE = "快递员与无人机转运模型 M1"
DIFFERENCE = "共享转运时钟和站点选择；同时钟的弧激活合并，终点时钟及旅行时间用等价代入消去。"
RETIRED_OPTIONS = {"--relay-wave": None, "--size": "106"}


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
