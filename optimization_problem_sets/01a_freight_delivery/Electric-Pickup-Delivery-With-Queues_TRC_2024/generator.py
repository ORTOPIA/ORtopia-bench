#!/usr/bin/env python3
"""P0011 · 考虑共用站点排队的电动车取送安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    requests, sites, chargers, windows = (
        (3, 5, 2, 2) if small else (45, 22, 6, 7) if medium else (478, 98, 24, 11)
    )
    # Distinct sites share the same planar road metric. Each customer visit has
    # its own paired request, demand, service duration and time window.
    coords = rng.choice(26 * 26, sites + chargers + 1, replace=False)
    xy = np.column_stack((coords % 26, coords // 26)).astype("i2")
    xy[0] = [13, 13]
    if np.any((xy[1:] == xy[0]).all(axis=1)):
        used = {tuple(v) for v in xy[1:]}
        xy[0] = next((x, y) for x in range(10, 18) for y in range(10, 18) if (x, y) not in used)
    probabilities = rng.uniform(0.6, 1.5, sites)
    probabilities[: max(1, sites // 12)] *= 3
    pickup = rng.choice(
        np.arange(1, sites + 1), size=requests, p=probabilities / probabilities.sum()
    )
    drop = rng.choice(np.arange(1, sites + 1), size=requests, p=probabilities / probabilities.sum())
    while np.any(pickup == drop):
        same = pickup == drop
        drop[same] = rng.choice(
            np.arange(1, sites + 1), size=same.sum(), p=probabilities / probabilities.sum()
        )
    if small:
        pickup[1] = pickup[0]
        if drop[1] == pickup[1]:
            drop[1] = 1 + pickup[1] % sites
    demand = rng.integers(2, 8, requests)
    count = chargers * windows
    # Fixed scale parameters, independent of any constructed dispatch.
    # Keep scarce charging copies, a finite fleet and binding energy limits.
    horizon = 1600 if small else 2500 if medium else 2800
    starts = rng.integers(0, 85 if small else 430, requests)
    early = np.r_[starts, starts + rng.integers(10, 120, requests)]
    width = (780, 1240) if small else (1150, 1800) if medium else (1450, 2150)
    late = early + rng.integers(*width, 2 * requests)
    grid = np.tile(np.linspace(0, horizon * 0.69, windows, dtype=int), chargers)
    opening = np.maximum(0, grid + rng.integers(-40, 41, count))
    closing = np.minimum(
        horizon,
        opening
        + np.floor(horizon * (1.2 / windows + 0.13)).astype(int)
        + rng.integers(29, 100, count),
    )
    sid = np.r_[
        0, pickup, drop, np.repeat(np.arange(sites + 1, sites + chargers + 1), windows), 0
    ].astype("i4")
    service = np.r_[0, rng.integers(8, 27, 2 * requests), np.zeros(count + 1, dtype=int)]
    return dict(
        requests=requests,
        customer_sites=sites,
        charging_sites=chargers,
        charging_windows=windows,
        vehicles=3 if small else 11 if medium else 65,
        load_capacity=12,
        battery=420 if small else 335 if medium else 350,
        horizon=horizon,
        charge_time_per_unit=0.32,
        distance_weight=0.7,
        waiting_weight=0.3,
        scope="Paired electric routing, heterogeneous 2-D facilities, first-come-first-served queues, finite fleet, battery, full recharge, load and operation time windows.",
        paper_difference="The physically executed battery and load transitions use exact selected-arc balances. Optional charging copies have explicit overlapping service availability windows; their common station remains one FIFO server. Terminal arrivals are checked against a common depot deadline. Queue orders between different physical facilities are eliminated, as are interchangeable vehicle names.",
    ), dict(
        site_xy=xy,
        site=sid,
        early=np.r_[0, early, opening, 0].astype("i4"),
        late=np.r_[0, late, closing, horizon].astype("i4"),
        service=service.astype("i2"),
        change=np.r_[0, demand, -demand, np.zeros(count + 1, dtype=int)].astype("i2"),
    )


def network(d, a):
    n = d["requests"]
    site = a["site"]
    last = len(site) - 1
    xy = a["site_xy"][site].astype(float)
    # Integer distances in tenths of the physical unit retain the triangle inequality.
    dist = np.ceil(10 * np.hypot(xy[:, 0, None] - xy[:, 0], xy[:, 1, None] - xy[:, 1])).astype("i2")
    feasible = (dist <= d["battery"]) & (
        a["early"][:, None] + a["service"][:, None] + dist <= a["late"][None, :]
    )
    np.fill_diagonal(feasible, False)
    feasible[:, 0] = False
    feasible[last, :] = False
    feasible[0, last] = False
    feasible[0, n + 1 : 2 * n + 1] = False
    feasible[1 : n + 1, last] = False
    ids = np.arange(1, n + 1)
    feasible[ids + n, ids] = False
    charge = np.arange(2 * n + 1, last)
    feasible[np.ix_(charge, charge)] &= site[charge, None] != site[charge]
    i, j = np.nonzero(feasible)
    qa, qb = np.nonzero(np.triu(site[:, None] == site, 1))
    qmask = (qa != 0) & (qb != last)
    return (
        i.astype("i4"),
        j.astype("i4"),
        dist[i, j].astype("i4"),
        qa[qmask].astype("i4"),
        qb[qmask].astype("i4"),
    )


def _feasible_dispatch(d, a, dist, routes):
    """Replay all routes together. No vehicle or station reservations leave this check."""
    from heapq import heappush, heappop

    n, battery = d["requests"], d["battery"]
    last = len(dist) - 1
    if not routes or len(routes) > d["vehicles"] or not all(routes):
        return False
    owner = np.full(last, -1, dtype=int)
    available = np.zeros(len(a["site_xy"]))
    events = []
    for r, route in enumerate(routes):
        leg = int(dist[0, route[0]])
        heappush(events, (leg, r, 0, leg, 0))
    while events:
        arrival, r, idx, spent, load = heappop(events)
        route = routes[r]
        u = route[idx]
        if not 0 < u < last or owner[u] >= 0 or spent > battery:
            return False
        if n < u <= 2 * n and owner[u - n] != r:
            return False
        owner[u] = r
        # The global event order determines the FIFO order at each physical
        # facility. In particular, different copies do not have separate servers.
        site = a["site"][u]
        start = max(arrival, a["early"][u], available[site])
        if start > a["late"][u]:
            return False
        if u <= 2 * n:
            leave = start + a["service"][u]
            load += int(a["change"][u])
            if not 0 <= load <= d["load_capacity"]:
                return False
        else:
            leave = start + spent * d["charge_time_per_unit"]
            spent = 0
        available[site] = leave
        if idx + 1 == len(route):
            leg = int(dist[u, last])
            if load or spent + leg > battery or leave + leg > d["horizon"]:
                return False
        else:
            v = route[idx + 1]
            if u > 2 * n and v > 2 * n and site == a["site"][v]:
                return False
            leg = int(dist[u, v])
            heappush(events, (leave + leg, r, idx + 1, spent + leg, load))
    return bool(np.all(owner[1 : 2 * n + 1] >= 0))


def _small_service(d, a, dist):
    """For three requests, try one route per request and at most one charge each."""
    from itertools import product

    n = d["requests"]
    choices = []
    for p in range(1, n + 1):
        stops = (p, p + n)
        if dist[0, p] + dist[p, p + n] + dist[p + n, 0] <= d["battery"]:
            choices.append([stops])
        else:
            choices.append(
                [
                    stops[:k] + (c,) + stops[k:]
                    for c in range(2 * n + 1, len(dist) - 1)
                    for k in range(3)
                ]
            )
    return any(_feasible_dispatch(d, a, dist, routes) for routes in product(*choices))


def _group_requests(d, a, dist):
    """Try pooling pairs whose joint trip is shorter than separate service."""
    n = d["requests"]
    p = np.arange(1, n + 1)
    q = p[:, None]
    demand = a["change"]
    single = dist[p, p + n]
    # For both pickup orders compare both possible delivery orders.
    group = dist[q, p] + dist[q + n, p + n] + np.minimum(single[None, :], dist[p, q + n])
    saving = single + single[:, None] - group
    saving[demand[q] + demand[p] > d["load_capacity"]] = 0
    np.fill_diagonal(saving, 0)
    pairs = np.flatnonzero(saving > 0)
    left = set(p.tolist())
    grouped = []
    for pair in pairs[np.argsort(-saving.ravel()[pairs], kind="stable")]:
        x, y = divmod(int(pair), n)
        u, v = x + 1, y + 1
        if u in left and v in left:
            left.remove(u)
            left.remove(v)
            if dist[v, u + n] < single[y]:
                grouped.append([u, v, u + n, v + n])
            else:
                grouped.append([u, v, v + n, u + n])
    grouped.extend([[u, u + n] for u in sorted(left)])
    # Compute release and due times for the start of each group before
    # queuing and refuelling. Actual windows are rechecked during replay.
    priority = []
    for stops in grouped:
        duration = release = 0
        due = d["horizon"]
        prev = None
        for u in stops:
            if prev is not None:
                duration += int(dist[prev, u])
            due = min(due, int(a["late"][u]) - duration)
            release = max(release, int(a["early"][u]) - duration)
            duration += int(a["service"][u])
            prev = u
        priority.append((due + 0.58 * release - 0.2 * duration, stops, release, duration))
    return sorted(priority)


def _dispatch(d, a, dist, groups, bias):
    """Construct an ephemeral candidate, rejecting any failed dispatch."""
    from heapq import heappush, heappop

    n, B, w = d["requests"], d["battery"], d["charging_windows"]
    last = len(dist) - 1
    plans = [[] for _ in range(d["vehicles"])]
    finish = np.zeros(len(plans))
    current = np.zeros(len(plans), dtype=int)
    for _, stops, release, duration in groups:
        travel = dist[current, stops[0]]
        arrival = finish + travel
        r = int(np.argmin(arrival + bias * travel))
        plans[r].extend(stops)
        current[r] = stops[-1]
        finish[r] = max(release, arrival[r]) + duration

    # Backward energy requirement at each visit: continue directly or
    # travel to a station that can reach the next visit on a full battery.
    copies = np.arange(2 * n + 1, last).reshape(-1, w)
    stations = copies[:, 0]
    reserve = np.zeros(last + 1, dtype=int)
    for route in plans:
        target = last
        for node in reversed(route):
            direct = dist[node, target] + reserve[target]
            reachable = dist[stations, target] + reserve[target] <= B
            via = dist[node, stations][reachable].min(initial=B + 1)
            reserve[node] = min(direct, via)
            if reserve[node] > B:
                return []
            target = node

    # Assign the actual one-use charging copy on arrival, as another
    # vehicle can reach the same station first even if it left later.
    pending = np.zeros(len(stations), dtype=int)
    free = np.zeros(len(a["site_xy"]))
    early, late = a["early"], a["late"]
    unclaimed = np.ones_like(copies, dtype=bool)
    routes = [[] for _ in plans]
    events = [(0.0, r, 0, 0, 0) for r in range(len(plans))]
    rate = d["charge_time_per_unit"]
    while events:
        elapsed, r, idx, u, spent = heappop(events)
        if u:
            site = a["site"][u]
            if u > 2 * n:
                z = (u - (2 * n + 1)) // w
                pending[z] -= 1
                left = copies[z]
                candidates = np.flatnonzero(unclaimed[z] & (max(elapsed, free[site]) <= late[left]))
                if not len(candidates):
                    return []
                c = candidates[np.argmin(late[left[candidates]])]
                unclaimed[z, c] = False
                u = left[c]
            start = max(elapsed, free[site], early[u])
            if start > late[u]:
                return []
            if u > 2 * n:
                elapsed = start + spent * rate
                spent = 0
            else:
                elapsed = start + a["service"][u]
                idx += 1
            free[site] = elapsed
            routes[r].append(int(u))
        v = plans[r][idx] if idx < len(plans[r]) else last
        if spent + dist[u, v] + reserve[v] > B:
            to = dist[u, stations]
            onward = dist[stations, v]
            eligible = (spent + to <= B) & (onward + reserve[v] <= B)
            ready = np.maximum(free[a["site"][stations]] + pending * 0.25 * B, elapsed + to)
            arrival = np.maximum(early[copies], ready[:, None])
            ok = unclaimed & eligible[:, None] & (arrival <= late[copies])
            ok &= (ok.sum(axis=1) > pending)[:, None]
            if not ok.any():
                return []
            score = arrival + onward[:, None] + rate * to[:, None] + 0.12 * early[copies]
            station = int(np.argmin(np.where(ok, score, np.inf))) // w
            v = stations[station]
            pending[station] += 1
        if v != last:
            leg = int(dist[u, v])
            heappush(events, (elapsed + leg, r, idx, v, spent + leg))
    return [route for route in routes if route]


def _joint_service(d, a, dist):
    # Discard all temporary routing choices. The exported instance retains the
    # entire admissible arc set and all station windows, not these assignments.
    if d["requests"] == 3:
        return _small_service(d, a, dist)
    groups = _group_requests(d, a, dist)
    for bias in (1.0, 2.0, 0.15):
        if _feasible_dispatch(d, a, dist, _dispatch(d, a, dist, groups, bias)):
            return True
    return False


def _fleet_bounds(d, a, dist):
    """Necessary workload by each completion deadline, allowing perfect pooling."""
    n, fleet = d["requests"], d["vehicles"]
    p = np.arange(1, n + 1)
    v = np.arange(1, 2 * n + 1)
    due = np.minimum(a["late"][v] + a["service"][v], d["horizon"])
    order = np.argsort(due)
    # Passenger/cargo distance divided by capacity bounds all vehicle travel.
    work = dist[p, p + n].astype(float) * a["change"][p] / d["load_capacity"]
    travel = np.cumsum(np.r_[np.zeros(n), work][order])
    top_up = np.maximum(0, travel - fleet * d["battery"])
    hours = travel + np.cumsum(a["service"][v][order]) + top_up * d["charge_time_per_unit"]
    copies = len(dist) - 2 * n - 2
    if np.any(hours > fleet * due[order] + 1e-8) or top_up[-1] > copies * d["battery"] + 1e-8:
        return False
    for site in np.unique(a["site"][v]):
        at = order[a["site"][v][order] == site]
        available = due[at] - np.minimum.accumulate(a["early"][v[at]])
        if np.any(np.cumsum(a["service"][v[at]]) > available):
            return False
    return bool(np.all(a["change"][p] <= d["load_capacity"]))


def structure(d, a):
    i, j, dist, qa, qb = network(d, a)
    n = d["requests"]
    st = 2 * n + 1
    last = len(a["site"]) - 1
    xy = a["site_xy"][a["site"]]
    centered = xy[1 : 2 * n + 1] - xy[1 : 2 * n + 1].mean(axis=0)
    metric = lambda x, y: np.ceil(10 * np.hypot(*(xy[x] - xy[y]).T))
    p = np.arange(1, n + 1)
    tri = metric(0, p) + metric(p, p + n) + metric(p + n, last)
    # The ordered single-job depot tour is a lower bound for any route
    # serving the same pair. A longer tour cannot avoid the required charge.
    energy_test = bool(np.any(tri > d["battery"]) and np.any(tri < d["battery"]))
    lengths = np.ceil(10 * np.hypot(xy[:, 0, None] - xy[:, 0], xy[:, 1, None] - xy[:, 1])).astype(
        "i2"
    )
    checks = dict(
        two_dimensional_sites=bool(np.linalg.matrix_rank(centered) == 2),
        real_arc_choices=bool(len(i) > 4 * n),
        pickup_drop_alternatives=bool(
            np.min(np.bincount(i, minlength=last + 1)[1 : 2 * n + 1]) > 1
        ),
        customer_and_charger_queues=bool(np.any(qa < st) and np.any(qa >= st)),
        overlapping_charge_windows=bool(np.any((qa >= st) & (a["early"][qb] < a["late"][qa]))),
        variable_time_windows=bool(np.ptp(a["late"][1 : 2 * n + 1]) > 0),
        limited_load=bool(sum(a["change"][p]) > d["load_capacity"]),
        discriminating_energy=energy_test,
        joint_fifo_dispatch=energy_test and _joint_service(d, a, lengths),
        fleet_and_station_bounds=_fleet_bounds(d, a, lengths),
        shared_chargers=bool(len(set(a["site"][st:last])) == d["charging_sites"]),
    )
    if n == 478:
        # Each battery- and time-feasible arc has a binary and transition rows.
        checks["large_model_size"] = len(i) > 1_000_000
    return checks


PROBLEM = "P0011"
EXTENSION = False
SCOPE = "Paired electric routing, heterogeneous 2-D facilities, first-come-first-served queues, finite fleet, battery, full recharge, load and operation time windows."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "512"}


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
