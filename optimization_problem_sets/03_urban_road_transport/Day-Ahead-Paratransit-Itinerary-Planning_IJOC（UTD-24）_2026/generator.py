#!/usr/bin/env python3
"""P0015 · 辅助客运行程的提前安排与后续路线调整

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    slots, per_slot, scenarios = (4, 2, 3) if smoke else (6, 7, 24) if medium else (8, 60, 368)
    n = slots * per_slot
    slot = np.repeat(np.arange(slots), per_slot)
    origin = rng.random((n, 2))
    destination = np.clip(origin + rng.normal(0, 0.15, (n, 2)), 0, 1)
    length = np.linalg.norm(destination - origin, axis=1)
    # Service slots are 60 minutes apart. A 15–25 minute service and up to
    # 29 minutes' relocation fit between consecutive departures.
    catalog = [(r,) for r in range(n)]
    for size in (2, 3, 4):
        paths = set()
        while len(paths) < n:
            times = np.sort(rng.choice(slots, size, replace=False))
            path = [int(rng.integers(per_slot) + times[0] * per_slot)]
            for t in times[1:]:
                options = np.arange(t * per_slot, (t + 1) * per_slot)
                dist = np.linalg.norm(origin[options] - destination[path[-1]], axis=1)
                weight = np.exp(-3 * dist)
                path.append(int(rng.choice(options, p=weight / weight.sum())))
            paths.add(tuple(path))
        catalog.extend(sorted(paths))
    i_count = len(catalog)
    i_base = np.repeat(np.arange(i_count, dtype=np.int32), list(map(len, catalog)))
    r_base = np.array([r for p in catalog for r in p], dtype=np.int32)
    wages = rng.uniform(11, 16, n) + 5 * length
    staff_cost = []
    in_i, in_r = [], []
    for i, p in enumerate(catalog):
        relocation = sum(np.linalg.norm(destination[u] - origin[v]) for u, v in zip(p, p[1:]))
        gaps = (slot[p[-1]] - slot[p[0]]) - len(p) + 1
        staff_cost.append(wages[list(p)].sum() + 4 * relocation + 2 * (len(p) - 1) + 1.5 * gaps)
        # An insertion needs an unused service slot. Pool adjacent feasible
        # slots and sample from them before the disruption is known.
        possible = np.flatnonzero(~np.isin(slot, slot[list(p)]))
        for r in rng.choice(possible, min(3, len(possible)), replace=False):
            in_i.append(i)
            in_r.append(r)
    in_i = np.array(in_i, dtype=np.int32)
    in_r = np.array(in_r, dtype=np.int32)
    arc_from, arc_to = [], []
    for r in range(n):
        possible = np.flatnonzero((slot > slot[r]) & (slot <= slot[r] + 2))
        k = min(4, len(possible))
        if k:
            dist = np.linalg.norm(origin[possible] - destination[r], axis=1)
            weight = np.exp(-3 * dist)
            succ = rng.choice(possible, k, replace=False, p=weight / weight.sum())
            arc_from.extend([r] * k)
            arc_to.extend(succ)
    arc_from = np.array(arc_from, dtype=np.int32)
    arc_to = np.array(arc_to, dtype=np.int32)
    live = rng.random((scenarios, n)) > 0.09
    live[0, ~live.any(axis=0)] = True  # preserve the day-ahead route union in (5)
    ns = np.zeros_like(live)
    for w in range(scenarios):
        present = np.flatnonzero(live[w])
        ns[w, rng.choice(present, max(1, len(present) // 7), replace=False)] = True
    weights = rng.integers(4, 16, scenarios)
    data = dict(
        i_base=i_base,
        r_base=r_base,
        in_i=in_i,
        in_r=in_r,
        arc_from=arc_from,
        arc_to=arc_to,
        slot=slot,
        origin=origin,
        destination=destination,
        staff_cost=np.array(staff_cost),
        weights=weights,
        live=live,
        ns=ns,
        in_open=rng.random((scenarios, len(in_i))) < 0.76,
        arc_open=rng.random((scenarios, len(arc_from))) < 0.81,
        removal_credit=rng.integers(5, 35, (scenarios, len(i_base)), dtype=np.int16),
        insertion_cost=rng.integers(4, 28, (scenarios, len(in_i)), dtype=np.int16),
        route_cost=8 + 10 * length + rng.uniform(0, 4, n),
        link_cost=(3 + 6 * np.linalg.norm(origin[arc_to] - destination[arc_from], axis=1))[None, :]
        + rng.uniform(0, 13, (scenarios, len(arc_from))),
    )
    d = dict(
        routes=n,
        itineraries=i_count,
        scenarios=scenarios,
        fleet=int(np.ceil(0.75 * n)),
        dispatch_cost=15,
        formulation="SIPPAR (3)-(11), scenario-dependent route cancellations, insertion and subcontractor links; indistinguishable no-show outsourcing columns aggregated by route",
    )
    return d, data


def operating_day(d, a, w):
    n, ni = d["routes"], d["itineraries"]
    live, ns = a["live"][w], a["ns"][w]
    base = live[a["r_base"]]
    active = np.flatnonzero(np.bincount(a["i_base"][base], minlength=ni))
    active_mask = np.zeros(ni, dtype=bool)
    active_mask[active] = True
    y = np.flatnonzero(base & ~ns[a["r_base"]])
    ins = np.flatnonzero(a["in_open"][w] & live[a["in_r"]] & active_mask[a["in_i"]])
    has_in = np.bincount(a["in_r"][ins], minlength=n) > 0
    b = y[has_in[a["r_base"][y]]]
    arcs = np.flatnonzero(a["arc_open"][w] & live[a["arc_from"]] & live[a["arc_to"]])
    outgoing = np.unique(a["arc_from"][arcs])
    incoming = np.unique(a["arc_to"][arcs])
    return (
        np.flatnonzero(ns),
        y,
        ins,
        b,
        arcs,
        np.flatnonzero(has_in & ~ns),
        outgoing,
        incoming,
        active,
    )


def structure(d, a):
    n = d["routes"]
    n_members = np.bincount(a["i_base"])
    # A matching of actual two-route shifts witnesses staffing feasibility.
    # It plays no part in construction costs, model bounds or starting values.
    used = set()
    pairs = a["r_base"][np.repeat(n_members == 2, n_members)].reshape(-1, 2)
    for u, v in pairs:
        if u not in used and v not in used:
            used.update((u, v))
    # For short timetables a longer shift alone may meet the staffing quota.
    enough = n - len(used) // 2 <= d["fleet"] or n - int(n_members.max()) + 1 <= d["fleet"]
    ns, y, ins, b, arcs, bal, out, inc, act = operating_day(d, a, 0)
    checks = dict(
        overlapping_multiroute_shifts=bool(
            np.any(n_members == 3) and np.any(n_members == 4) and np.max(np.bincount(a["r_base"])) >= 3
        ),
        finite_staffing_and_feasible_cover=bool(enough and d["fleet"] < n),
        isolated_labor_costs_favor_more_staff=bool(
            np.all(
                a["staff_cost"][n:]
                > np.add.reduceat(a["staff_cost"][:n][a["r_base"]], np.r_[0, np.cumsum(n_members)[:-1]])[
                    n:
                ]
            )
        ),
        scenario_specific_disruption=bool(
            np.unique(a["ns"], axis=0).shape[0] >= 2 and np.all(a["live"].any(axis=0))
        ),
        insertion_exchange_outsourcing_chaining=bool(
            min(map(len, (ns, y, ins, b, arcs, bal, out, inc, act))) > 0
        ),
        heterogeneous_recourse_economics=bool(
            np.any(a["removal_credit"] > d["dispatch_cost"] + a["route_cost"][a["r_base"]])
            and np.any(a["link_cost"] < d["dispatch_cost"])
        ),
    )
    if n == 480:
        # Only live decisions and balances are assembled for each disruption.
        variables, rows = d["itineraries"], 1 + n
        for scenario in range(d["scenarios"]):
            day = operating_day(d, a, scenario)
            variables += sum(map(len, day[:5]))
            rows += len(day[0]) + sum(map(len, day[5:]))
        checks["large_model_size"] = min(variables, rows) > 1_000_000
    return checks


PROBLEM = "P0015"
EXTENSION = False
SCOPE = "SIPPAR 情景模型式 (3)–(11)"
DIFFERENCE = "合成运营日包含场景相关的取消、插单及外包；同一路线内无法区分的未出现乘客外包列合并。"
RETIRED_OPTIONS = {"--size": "125003"}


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
