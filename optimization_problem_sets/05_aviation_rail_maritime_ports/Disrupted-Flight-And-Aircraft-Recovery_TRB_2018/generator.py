#!/usr/bin/env python3
"""P0046 · 机场容量限制下的飞机路径恢复与航班取消

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    airports, types, legs, tails, banks, variants = (
        (2, 1, 6, 2, 4, 5) if smoke else (16, 3, 12, 8, 9, 7) if medium else (256, 8, 16, 12, 32, 9)
    )
    nd = airports * types * legs
    nr = nd * variants
    group_count = airports * types
    nc = group_count * tails
    phase = 3
    flight = np.arange(nd, dtype=np.int32)
    kind = flight // (airports * legs)
    home = flight // legs % airports
    local = flight % legs
    dst = np.empty((banks, nd), dtype=np.int16)
    for j in range(banks):
        offset = rng.integers(1, airports, size=(types, legs))
        dst[j] = (home + offset[kind, local]) % airports
    rotations = np.empty((nr, banks), dtype=np.int32)
    rotations[:, 0] = np.tile(flight, variants)
    for j in range(1, banks):
        # Sample compatible through connections independently at each airport,
        # time and aircraft type. All alternatives are retained in the master.
        changes = np.argsort(rng.random((variants, types, airports, legs)), axis=-1)
        prev = rotations[:, j - 1].reshape(variants, nd) % nd
        station = dst[j - 1, prev]
        next_local = changes[np.arange(variants)[:, None], kind[prev], station, local[prev]]
        rotations[:, j] = ((kind[prev] * airports + station) * legs + next_local + j * nd).ravel()
    # Tight turns can force delay into a following bank. A route may
    # finish early, represented by a trailing -1 in rotations and actual.
    end = rng.integers(3,banks+1,nr)
    end[:2*nd]=banks
    active=np.arange(banks)<end[:,None]
    nominal = rng.integers(0, phase, size=(banks, nd), dtype=np.int8)
    actual = np.minimum(
        phase - 1, nominal.ravel()[rotations] + rng.binomial(1, 0.28, (nr, banks))
    ).astype(np.int8)
    scheduled = nominal.ravel()[rotations]
    forced = np.zeros_like(active)
    spacing = rng.integers(0,2,(nr,banks-1),dtype=np.int8)
    for j in range(1,banks):
        # The scheduled phase difference plus one slot is the bank slack.
        floor=actual[:,j-1]-spacing[:,j-1]
        forced[:,j]=(actual[:,j]<floor)&active[:,j]
        actual[:,j]=np.maximum(actual[:,j],floor)
    delay = ((actual - scheduled)*active).sum(axis=1)
    # Inspection options use real shared hangar bays during a layover.
    classes = np.resize(np.array([-1, -1, -1, 0, 0, 1], dtype=np.int8), legs * variants)
    shuffled = classes[np.argsort(rng.random((group_count, legs * variants)), axis=1)]
    maint_class = shuffled.reshape(group_count, variants, legs).transpose(1, 0, 2).ravel()
    midpoint = rng.integers(1,end-1)
    estation = dst.ravel()[rotations[np.arange(nr), midpoint]]
    bay_count = 2 if smoke else 4
    bay = ((midpoint * airports + estation) * bay_count + rng.integers(bay_count, size=nr)).astype(
        np.int32
    )
    bay[maint_class < 0] = -1
    # Compact the identifiers without merging distinct bay inspections.
    visits = bay >= 0
    _, bay[visits] = np.unique(bay[visits], return_inverse=True)
    req = np.full(nc, -1, dtype=np.int8)
    req[::4] = rng.integers(0, 2, len(req[::4]))
    tail_group = np.repeat(np.arange(group_count, dtype=np.int32), tails)
    route_group = rotations[:, 0] // legs
    candidates = route_group[:, None] * tails + np.arange(tails)
    admitted = (req[candidates] < 0) | (req[candidates] == maint_class[:, None])
    rid, col = (v.astype(np.int32) for v in np.nonzero(admitted))
    aircraft = candidates[rid, col].astype(np.int32)
    # Each tail has a home, type and specific dispatch costs. Noncompatible
    # positions cannot fly a supplied rotation. In the full Cartesian TeX
    # matrix they may equivalently be given cost above the all-ground recovery.
    fuel = rng.uniform(0.7, 1.5, nc)
    block_time = rng.uniform(1.2, 3.0, (banks, nd))
    hours = (block_time.ravel()[rotations]*active).sum(axis=1)
    rotations[~active]=-1
    actual[~active]=-1
    cost = (
        hours[rid] * fuel[aircraft]
        + delay[rid] * rng.uniform(1, 5, len(rid))
        + rng.uniform(0.3, 11, len(rid))
    )
    # Each maintenance-due tail can keep its prebooked ground-only inspection;
    # alternative rotations may release that appointment and share field bays.
    ground_price = rng.uniform(4, 14, nc)
    alpha = rng.uniform(4, 34, (banks, nd))
    slots = (banks, airports, 2, phase)
    capacity = np.maximum(1, np.rint(rng.uniform(0.60, 1.16, slots) * types * legs / phase)).astype(
        np.int32
    )
    return dict(
        airports=airports,
        types=types,
        departures_per_type=legs,
        tails_per_group=tails,
        banks=banks,
        phases=phase,
        rotations=nr,
        aircraft=nc,
        night_maintenance_bays=bay_count,
        model="Aircraft recovery (1)-(8); distinct real flight legs, individually costed aircraft, transferable rotations, bay visits, retiming and congested airport departure/arrival slots",
    ), dict(
        rotations=rotations,
        duty_length=end,
        turn_slack=spacing,
        forced_delay=forced,
        destination=dst,
        nominal=nominal,
        actual=actual,
        maint_class=maint_class,
        bay=bay,
        required=req,
        tail_group=tail_group,
        route_group=route_group,
        aircraft=aircraft,
        route=rid,
        cost=cost,
        ground_price=ground_price,
        cancel_price=alpha,
        capacity=capacity,
    )


def structure(d, a):
    f = a["cancel_price"].size
    routes = a["rotations"]
    per = np.bincount(a["route"], minlength=d["rotations"])
    banks = d["banks"]
    first_group = a["route_group"]
    legs = a["destination"].shape[1]
    match = all(
        np.all((routes[:,j+1]<0) | (
            a["destination"][j,routes[:,j]%legs] ==
            (routes[:,j+1]%legs)//d["departures_per_type"]%d["airports"]))
        for j in range(banks - 1)
    )
    involved = a["required"][a["aircraft"]] >= 0
    offered = np.bincount(a["aircraft"][involved], minlength=d["aircraft"])
    bays = a["bay"][a["bay"] >= 0]
    nominal = a["nominal"].ravel()[routes]
    return dict(
        cross_tail_recovery=bool(
            np.max(per) >= 2 and np.all(a["tail_group"][a["aircraft"]] == first_group[a["route"]])
        ),
        competing_multileg_rotations=bool(
            banks >= 3 and np.min(np.bincount(routes[routes>=0], minlength=f)) >= 2
        ),
        continuous_airport_connections=bool(match),
        delays_change_slot_consumption=bool(np.any((routes>=0)&(nominal!=a["actual"]))),
        some_tails_have_multiple_flying_maintenance_choices=bool(offered.max() > 1),
        shared_maintenance_windows=bool(len(bays) > len(np.unique(bays))),
        variable_airport_capacity=bool(
            np.ptp(a["capacity"]) > 0
            and np.any(a["capacity"] < d["types"] * d["departures_per_type"] / d["phases"])
        ),
        full_cover_requires_more_aircraft=bool(d["aircraft"] < legs),
    )


PROBLEM = "P0046"
EXTENSION = False
SCOPE = "航班中断后的飞机恢复模型式 (1)–(8)"
DIFFERENCE = "航段、飞机成本、可转接轮转、维修机会及拥挤机场的到发时隙按合成运营数据给定。"
RETIRED_OPTIONS = {"--size": "500003"}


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
