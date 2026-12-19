#!/usr/bin/env python3
"""P0160 · 异质电动车队的节能路径及充电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import permutations
import numpy as np


LARGE_CUSTOMERS = 201


def _draw(rng, small, medium=False):
    n, k = (3, 2) if small else (45, 9) if medium else (LARGE_CUSTOMERS, 34)
    if small:
        customers = np.array([[4.0, 1.0], [15.5, 2.0], [-18.5, 7.0]]) + rng.uniform(-0.6, 0.6, (3, 2))
        size = rng.uniform(29, 32, k)
    else:
        angle = rng.uniform(-np.pi, np.pi, n)
        rad = rng.uniform(3, 24, n)
        customers = np.c_[rad * np.cos(angle), rad * np.sin(angle)]
        size = rng.uniform(33, 39, k)
    radius = np.linalg.norm(customers, axis=1)
    site = np.array([[14.8, -5.0]])
    # Close charging customer, reachable before the tariff change.
    customers[0] = rng.uniform([5.0,1.1],[5.6,1.7])
    radius[0] = np.linalg.norm(customers[0])
    site_power = np.where(radius>=13,rng.uniform(1.45,3.2,n),0.)
    site_power[0] = rng.uniform(1.0,1.15)
    service = rng.integers(1,4,n)
    service[0] = 2
    start = rng.integers(0, 4, k)
    start[0] = 0
    return dict(
        customers=n,
        vehicles=k,
        shift=11.5,
        setup=2,
        min_arc_time=5,
        depot_rate=3.3,
        model_scope="P0160, original physical EV routing and recharging, equations (1), (3)–(21).",
        paper_difference="Synthetic planar all-to-all network, heterogeneous vehicles, customer charging and one revisitable public detour charger. Two travel periods have different road times and expected energy. Full initial and terminal target batteries. On each route the distance and load recursions are reconstructed from its ordered arcs.",
    ), dict(
        xy=np.vstack([np.zeros((1, 2)), customers, site, np.zeros((1, 2))]),
        charge_power=np.r_[3.3, site_power, 3.1, 0],
        demand=np.r_[0, rng.integers(1, 3, n), 0, 0],
        service_time=np.r_[0, service, 0, 0],
        battery=size,
        reserve=rng.uniform(1.1, 2.3, k),
        efficiency=rng.uniform(0.92, 1.06, k),
        payload=rng.integers(13, 17, k) if not small else np.array([4, 4]),
        power=rng.uniform(1.9, 3.15, k),
        start=start,
        deadline=rng.integers(145, 166, k),
        post_deadline=np.full(k, 193),
    )


def roads(d, a):
    pts = a["xy"]
    delta = pts[:, None] - pts[None, :]
    dist = np.linalg.norm(delta, axis=2) * (
        1 + 0.035 * np.abs(np.sin(0.13 * (pts[:, 0, None] + pts[None, :, 1])))
    )
    terrain = 0.06 * (1 + np.sin(0.20 * pts[:, 0, None] - 0.16 * pts[None, :, 1]))
    energy = np.array(
        [dist * (1 + terrain), dist * (1.11 + terrain + 0.03 * np.cos(0.1 * delta[:, :, 0]))]
    )
    time = np.array([np.maximum(5, np.ceil(dist)), np.maximum(5, np.ceil(1.17 * dist + 1))])
    time[:, 0, -1] = 0
    return time, energy, dist


def witness(d, a):
    n = d["customers"]
    k = d["vehicles"]
    xy = a["xy"]
    sorted_c = np.argsort(np.arctan2(xy[1 : n + 1, 1], xy[1 : n + 1, 0])) + 1
    tt, ee, _ = roads(d, a)

    def route(v, order):
        if a["demand"][list(order)].sum() > a["payload"][v]:
            return False
        t = a["start"][v]
        battery = a["battery"][v]
        added = 0.0
        charge_sum = 0.0
        for i, j in zip((0, *order), (*order, n + 2)):
            ch = battery < a["battery"][v] - 1e-7 and a["charge_power"][i] > 0
            refill = a["battery"][v] - battery if ch else 0.0
            ph = int(t >= d["shift"])
            dt = (d["setup"] + refill / min(a["power"][v], a["charge_power"][i])) if ch else 0.0
            t += tt[ph, i, j] + a["service_time"][i] + dt
            use = ee[ph, i, j] * a["efficiency"][v]
            battery += refill - use
            added += refill
            charge_sum += use
            if battery < a["reserve"][v] - 1e-7:
                return False
        return (
            t <= a["deadline"][v]
            and battery + min(a["power"][v], d["depot_rate"]) * (a["post_deadline"][v] - t)
            >= a["battery"][v] - 1e-6
            and added <= charge_sum + 1e-6
        )

    return all(
        any(route(v, order) for order in permutations(group.tolist()))
        for v, group in enumerate(np.array_split(sorted_c, k))
    )


def structure(d, a):
    n = d["customers"]
    k = d["vehicles"]
    rad = np.linalg.norm(a["xy"][1 : n + 1], axis=1)
    tt, ee, _ = roads(d, a)
    q = a["demand"][1 : n + 1]
    r = a["reserve"]
    eff = a["efficiency"]
    # Count just feasible customer-to-customer arc choices. Each has one
    # binary variable and at least one time and one energy constraint.
    # Work one vehicle at a time, without materializing the full fleet graph.
    enough_arcs = n < LARGE_CUSTOMERS
    if not enough_arcs:
        distinct = ~np.eye(n, dtype=bool)
        arcs = 0
        for v in range(k):
            usable = a["battery"][v] - r[v]
            for period in (0, 1):
                allowed = distinct & (eff[v] * ee[period, 1 : n + 1, 1 : n + 1] <= usable)
                if period == 0:
                    allowed &= a["start"][v] + rad[:, None] <= 11
                arcs += np.count_nonzero(allowed)
            if arcs > 1_000_000:
                enough_arcs = True
                break
    checks = dict(
        large_model_size=bool(enough_arcs),
        connected_customer_roads=bool(np.all(tt[:, 1 : n + 1, 1 : n + 1] > 0)),
        both_periods_reachable=bool(
            rad.min() + a["start"].min() < d["shift"] and rad.max() > d["shift"]
        ),
        distinct_peak_energy=bool(np.any(ee[1] > ee[0] + 0.2)),
        battery_capacity_and_payload_heterogeneity=bool(
            np.ptp(a["battery"]) > 0.1 and np.ptp(eff) > 0.001
        ),
        early_charging_possible=bool(
            np.any(rad[a["charge_power"][1 : n + 1] > 0] < 7) and np.linalg.norm(a["xy"][-2]) >= 13
        ),
        charging_is_necessary=bool(2 * rad.max() * eff.min() > (a["battery"] - r).max()),
        real_charge_choices=bool(a["charge_power"][-2] > 0 and np.any(a["charge_power"][1 : n + 1] > 0)),
    )
    if n > 3:
        checks.update(
            multi_customer_routes_required=bool(n > 2 * k),
            each_customer_grouping_has_feasible_tour=witness(d, a),
        )
    return checks


PROBLEM = "P0160"
EXTENSION = False
SCOPE = "P0160, original physical EV routing and recharging, equations (1), (3)–(21)."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "802"}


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
