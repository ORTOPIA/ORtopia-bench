#!/usr/bin/env python3
"""P0322 · 灾害救援物资配送与伤员转运

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial import cKDTree
import numpy as np


def connectors(xy, facilities):
    """Every community has two nearby terminal alternatives; every terminal has access."""
    chosen = cKDTree(facilities).query(xy, k=2)[1]
    regions = np.repeat(np.arange(len(xy)), 2)
    ids = chosen.ravel()
    missing = np.setdiff1d(np.arange(len(facilities)), ids)
    if len(missing):
        regions = np.r_[regions, cKDTree(xy).query(facilities[missing])[1]]
        ids = np.r_[ids, missing]
    return regions.astype("i4"), ids.astype("i4")


def _draw(rng, smoke, medium=False):
    side = 2 if smoke else 24 if medium else 256
    n = side**2
    k = 3
    lattice = np.arange(n, dtype="i4").reshape(side, side)
    xy = np.column_stack(np.unravel_index(lattice.ravel(), lattice.shape)) + rng.uniform(
        -0.16, 0.16, (n, 2)
    )
    ns = 2 if smoke else 8 if medium else 512
    nh = 2 if smoke else 12 if medium else 768
    depots = rng.uniform(-0.3, side - 0.7, (ns, 2))
    hospitals = rng.uniform(-0.3, side - 0.7, (nh, 2))
    site = np.vstack((xy, depots, hospitals))
    a, b = connectors(xy, depots)
    f, g = connectors(xy, hospitals)
    left = np.r_[lattice[:, :-1].ravel(), lattice[:-1].ravel()]
    right = np.r_[lattice[:, 1:].ravel(), lattice[1:].ravel()]
    tail = np.r_[n + b, left, right, f].astype("i4")
    head = np.r_[a, right, left, n + ns + g].astype("i4")
    dist = np.linalg.norm(site[tail] - site[head], axis=1)
    time = (np.ceil(11 * dist) + rng.integers(1, 10, len(tail))).astype("i4")
    demand = rng.integers(1, 13, (k, n), dtype="i4")
    people = rng.integers(1, 12, n, dtype="i4")
    supply = np.floor(demand.sum(axis=1) * rng.uniform(0.76, 0.85, k)).astype("i4")
    total = int(np.floor(people.sum() * rng.uniform(0.75, 0.84)))
    # Facility bed sizes are sampled independently of road costs and destinations.
    weights = rng.uniform(0.6, 1.6, nh)
    beds = np.floor(total * weights / weights.sum()).astype("i4")
    beds[rng.choice(nh, total - int(beds.sum()), replace=False)] += 1
    capu = np.array([30, 20, 9], dtype="i4")
    capl = np.array([3, 7, 13], dtype="i4")
    fleet = np.ceil(n * rng.uniform([0.32, 0.31, 0.30], [0.34, 0.33, 0.32])).astype("i4")
    if smoke:
        fleet = np.maximum(fleet, [2, 2, 3]).astype("i4")
    return dict(
        demand_sites=n,
        depots=ns,
        hospitals=nh,
        side=side,
        aid_types=k,
        vehicle_types=len(capu),
        depot_roads=len(a),
        regional_roads=2 * len(left),
        hospital_roads=len(f),
        paper_difference="Synthetic bidirectional disaster-region road grid, multiple relief depots and receiving hospitals. Original equations (0)-(10), including independent cargo and casualty compartments on the same vehicle trips. Both global shortfalls are positive; their allocation remains a decision.",
        projection="No road enters a depot or leaves a hospital. Positive supply and bed shortfalls fix net community deliveries to aggregate available stock and beds. Therefore aid on hospital-entry roads and patients on depot-exit roads are identically zero; only those forced zeros and their vacuous capacity inequalities are omitted.",
    ), dict(
        node_xy=site,
        tail=tail,
        head=head,
        time=time,
        demand=demand,
        injured=people,
        supply=supply,
        beds=beds,
        aid_capacity=capu,
        patient_capacity=capl,
        fleet=fleet,
    )


def bounds(d, a):
    n = d["demand_sites"]
    nh = d["hospitals"]
    s = d["depot_roads"]
    h = d["hospital_roads"]
    fleet = int(a["fleet"].sum())
    stock = int(a["supply"].sum())
    treated = int(a["beds"].sum())
    # Existence independent of preferences: a fleet can load pooled aid at
    # one depot, traverse the bidirectional Hamiltonian grid path collecting
    # patients and delivering aid, then traverse it again to drop vehicles
    # at the hospitals. A whole vehicle assigned to a hospital wastes at most
    # max(patient_capacity)-1 places in its final load.
    goods_margin = int(a["aid_capacity"] @ a["fleet"]) - stock
    patient_margin = (
        int(a["patient_capacity"] @ a["fleet"])
        - treated
        - (nh - 1) * (int(a["patient_capacity"].max()) - 1)
    )
    if goods_margin < 0 or patient_margin < 0:
        raise ValueError("Fleet feasibility construction no longer applies")
    low = int(np.ceil(stock / int(a["aid_capacity"].max()))) * int(a["time"][:s].min())
    low += int(np.ceil(treated / int(a["patient_capacity"].max()))) * int(a["time"][-h:].min())
    # Starting at an arbitrary depot connector costs at most n-1 region hops
    # to reach the first point. Two complete passes plus the intervening return
    # cost at most 3(n-1) more; one final hospital-entry arc ends each vehicle.
    high = fleet * (4 * (n - 1) + 2) * int(a["time"].max())
    return dict(
        lower_bound=low,
        upper_bound=high,
        goods_capacity_margin=goods_margin,
        patient_packing_margin=patient_margin,
    )


def structure(d, a):
    n = d["demand_sites"]
    s = d["depots"]
    h = d["hospitals"]
    t, u = a["tail"], a["head"]
    di = d["depot_roads"]
    dr = d["regional_roads"]
    r = slice(di, di + dr)
    i = slice(0, di)
    o = slice(di + dr, None)
    fleet = a["fleet"]
    bench = bounds(d, a)
    return dict(
        positive_supply_shortages=bool(
            np.all((a["supply"] > 0) & (a["supply"] < a["demand"].sum(axis=1)))
        ),
        positive_bed_shortage=bool(0 < a["beds"].sum() < a["injured"].sum() and a["beds"].min() > 0),
        nondominated_vehicle_compartments=bool(
            np.all(np.diff(a["aid_capacity"]) < 0) and np.all(np.diff(a["patient_capacity"]) > 0)
        ),
        regional_bidirectional_roads=bool(
            np.array_equal(t[r][: dr // 2], u[r][dr // 2 :])
            and np.array_equal(u[r][: dr // 2], t[r][dr // 2 :])
            and dr == 4 * d["side"] * (d["side"] - 1)
        ),
        terminal_directions=bool(
            np.all((t[i] >= n) & (t[i] < n + s) & (u[i] < n))
            and np.all((t[o] < n) & (u[o] >= n + s) & (u[o] < n + s + h))
        ),
        multiple_terminal_choices=bool(
            np.bincount(u[i], minlength=n).min() >= 2 and np.bincount(t[o], minlength=n).min() >= 2
        ),
        all_resources_connected=bool(
            np.unique(t[i]).size == s and np.unique(u[o]).size == h and np.all(fleet > 0)
        ),
        fleet_and_delivery_feasible=bool(
            bench["goods_capacity_margin"] >= 0 and bench["patient_packing_margin"] >= 0
        ),
        diverse_road_travel=bool(np.ptp(a["time"]) > 0 and np.min(a["time"]) > 0),
    )


PROBLEM = "P0322"
EXTENSION = False
SCOPE = "灾区物资、伤员及车辆联合网络流"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "505002", "--joint-evacuation-dispatch": None, "--exact-out": None}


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
