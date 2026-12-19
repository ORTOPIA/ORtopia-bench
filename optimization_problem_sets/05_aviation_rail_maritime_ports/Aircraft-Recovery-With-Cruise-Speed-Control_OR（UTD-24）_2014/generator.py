#!/usr/bin/env python3
"""P0179 · 航班扰动后的机型分配、巡航速度与飞机交换

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    groups, tails, stages = (1, 3, 2) if smoke else (8, 21, 3) if medium else (82, 235, 3)
    T = groups * tails
    L = T * (stages + 1)
    nf = 2 if smoke else 3
    assigned = np.empty(T, dtype=np.int32)
    for h in range(groups):
        assigned[h * tails : (h + 1) * tails] = rng.permutation(tails) % nf
    fl = lambda: rng.uniform(0, 1, (stages + 1, T))
    dep = 240 + np.arange(stages + 1)[:, None] * 112 + 12 * fl()
    distance = 285 + 245 * fl()
    distance[-1] = 0
    nc = 6 + 6 * rng.random((L, nf))
    nc[-T:] = 0.0
    low = rng.uniform(9.0, 11.5, (L, nf))
    high = low + rng.uniform(2.0, 5.5, (L, nf))
    basecoeff = np.array(
        [[0.0016, 0.100, 1.55, 390.0], [0.0007, 0.139, 0.9, 510.0], [0.0013, 0.127, 1.35, 430.0]]
    )[:nf]
    coeff = basecoeff[None, :, :] * rng.uniform(0.83, 1.17, (L, nf, 4))
    orig = np.tile(assigned, stages + 1)
    allf = np.arange(L)
    target = rng.uniform(0.13, 0.86, L)
    arr = (
        dep.ravel()
        + nc[allf, orig]
        + distance.ravel() / (low[allf, orig] + (high[allf, orig] - low[allf, orig]) * target)
    )
    turn = rng.uniform(8, 18, L)
    turn[-T:] = 0
    # Independent turnaround buffers, with a tight connection on each rotation.
    for stage in range(stages):
        idx = stage*T + np.arange(T)
        slack = rng.uniform(0.4, 14., T)
        slack[stage%T] = rng.uniform(.15,.65)
        new = arr[idx] + turn[idx] + slack
        arr[idx+T] += new-dep[stage+1]
        dep[stage+1] = new
    seats = np.array([148, 172, 180])[:nf]
    # Respect the direction of the archived passenger inequality exactly. Some
    # flights allow every type, others exclude one or two larger types.
    psg = np.maximum(seats[orig], rng.integers(146, 207, L))
    psg[-T:] = max(seats)  # terminal bookkeeping accepts all real aircraft types
    if smoke:
        psg[T : 2 * T] = np.maximum(psg[T : 2 * T], max(seats))
    partners1 = []
    partners2 = []
    for s in range(stages - 1):
        for h in range(groups):
            base = h * tails
            u, v = np.triu_indices(tails, k=1)
            mask = assigned[base + u] != assigned[base + v]
            for follow in range(s + 1, stages):
                mask &= (seats[assigned[base + u]] <= psg[follow * T + base + v]) & (
                    seats[assigned[base + v]] <= psg[follow * T + base + u]
                )
            partners1.append((s * T + base + u[mask]).astype(np.int32))
            partners2.append((s * T + base + v[mask]).astype(np.int32))
    p1 = np.concatenate(partners1)
    p2 = np.concatenate(partners2)
    ops = rng.uniform(0.6, 4.4, (len(p1), 2))
    data = dict(
        types=assigned,
        origin_type=orig,
        distance=distance.ravel(),
        depart=dep.ravel(),
        scheduled=arr,
        turnaround=turn,
        noncruise=nc,
        original_speed=low,
        upper_speed=high,
        coeff=coeff,
        seats=seats,
        passengers=psg,
        delay_cap=rng.uniform(7.0, 18.0, L),
        delay_weight=rng.uniform(1.9, 6.1, L),
        spill_cost=rng.uniform(75.0, 180.0, L),
        prescribed=np.where(
            (np.arange(L) % 9 == 0) & (distance.ravel() > 0), rng.uniform(2.0, 8.0, L), 0.0
        ),
        left=p1,
        right=p2,
        swap_cost=ops,
    )
    return (
        dict(
            groups=groups,
            tails_per_group=tails,
            stages=stages,
            fleet_types=nf,
            carbon_factor=3.15,
            fuel_price=0.62,
            carbon_price=0.048,
            allowed_increment_fraction=0.045,
            scope="Exact source fleet-speed/swap rules and shared emissions limit. Closed successor map uses zero-distance terminal records. The displayed passenger and prescribed scalar-delay inequalities retain their archived direction and scope.",
        ),
        data,
    )


def indices(d):
    T = d["groups"] * d["tails_per_group"]
    L = (d["stages"] + 1) * T
    return T, L, np.minimum(np.arange(L) // T + 1, d["stages"]) * T + np.arange(L) % T


def structure(d, a):
    T, L, nxt = indices(d)
    u = a["left"]
    v = a["right"]
    orig = a["origin_type"]
    seats = a["seats"]
    options = (seats[orig[v]] <= a["passengers"][nxt[u]]) & (seats[orig[u]] <= a["passengers"][nxt[v]])
    return dict(
        different_aircraft_types_can_exchange=bool(options.any() and np.all(orig[u] != orig[v])),
        true_cruise_interval=bool(np.all(a["upper_speed"] > a["original_speed"])),
        multiple_delay_costs=bool(np.ptp(a["delay_weight"]) > 1),
        native_speed_and_emissions_tradeoff=bool(
            d["allowed_increment_fraction"] > 0
            and np.ptp(a["coeff"][:, 0, 0]) > 0
            and d["carbon_price"] > 0
        ),
        distinct_pair_costs=bool(np.ptp(a["swap_cost"]) > 0),
        real_commercial_rotation=bool(d["stages"] >= 2 and np.all(a["distance"][:-T] > 0)),
    )


PROBLEM = "P0179"
EXTENSION = False
SCOPE = "Exact source fleet-speed/swap rules and shared emissions limit. Closed successor map uses zero-distance terminal records. The displayed passenger and prescribed scalar-delay inequalities retain their archived direction and scope."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1002", "--annual-aircraft": "1002"}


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
