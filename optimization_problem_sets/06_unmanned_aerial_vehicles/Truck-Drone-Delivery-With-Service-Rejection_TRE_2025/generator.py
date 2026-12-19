#!/usr/bin/env python3
"""P0145 · 固定需求下卡车搭载单架无人机的协同配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, k, side = (5, 2, 3.0) if smoke else (112, 3, 11.0) if medium else (1040, 3, 34.0)
    V = n + 2
    hub = np.array([[0.47, 0.53]]) * side
    xy = np.vstack((hub, rng.uniform(0, side, (n, 2)), hub))
    delta = xy[:, None, :] - xy[None, :, :]
    straight = np.linalg.norm(delta, axis=2)
    road = 1.45 * np.abs(delta).sum(axis=2) + 0.4
    road[((xy[:, 0] < 0.52 * side)[:, None] != (xy[:, 0] < 0.52 * side)[None, :])] += 1.8
    road[0, -1] = 0.0
    air = 0.65 * straight + 0.16
    demand = rng.integers(1, 9, n)
    # Keep parcels of different payload classes in small operational snapshots.
    if smoke:
        demand[0], demand[1] = 2, 7
    permit = rng.random(n) < 0.86
    if smoke:
        permit[0] = True
    eligible = permit & (demand <= 5)
    endurance = 3.5 if smoke else 2.75
    fi, fj, fl = [], [], []
    for j in np.flatnonzero(eligible) + 1:
        take = np.flatnonzero(air[:-1, j] < endurance)
        land = np.flatnonzero(air[j, 1:] < endurance) + 1
        take = take[take != j]
        land = land[land != j]
        feasible = (air[take, j, None] + air[j, land][None, :] <= endurance) & (
            take[:, None] != land[None, :]
        )
        left, right = np.nonzero(feasible)
        fi.extend(take[left].tolist())
        fj.extend([int(j)] * len(left))
        fl.extend(land[right].tolist())
    T = 26.0 if smoke else 490.0
    deadline = rng.uniform(0.1 * T, 0.73 * T, n)
    alpha = rng.uniform(0.25, 1.25, n)
    penalty = rng.uniform(11, 43, n)
    d = dict(
        customers=n,
        vehicles=k,
        horizon=T,
        truck_capacity=int(np.ceil(0.78 * demand.sum() / k)),
        drone_capacity=5,
        endurance=endurance,
        truck_cost=0.81,
        drone_cost=0.43,
        model="Complete repaired static truck-drone formulation, with stop clocks shared across mutually exclusive service modes; single-drone transport and truck capacity maintained separately for each vehicle.",
    )
    return d, dict(
        xy=xy,
        truck_time=road,
        air_time=air,
        demand=demand,
        permit=permit,
        deadline=deadline,
        late_price=alpha,
        rejection=penalty,
        launch=np.array(fi, dtype=np.int32),
        delivery=np.array(fj, dtype=np.int32),
        recover=np.array(fl, dtype=np.int32),
    )


def structure(d, a):
    n = d["customers"]
    i, j, l = a["launch"], a["delivery"], a["recover"]
    eligible = a["permit"] & (a["demand"] <= d["drone_capacity"])
    return dict(
        distinct_customer_locations=bool(len(np.unique(a["xy"][1:-1], axis=0)) == n),
        mixed_ground_and_air_parcels=bool(np.any(eligible) and np.any(~eligible)),
        alternate_launch_and_rendezvous=bool(np.bincount(j, minlength=n + 2).max() >= 2),
        multiple_real_trucks=bool(d["vehicles"] >= 2),
        heterogeneous_deadlines_and_financial_penalties=bool(
            np.ptp(a["deadline"]) > 0 and np.ptp(a["rejection"]) > 0
        ),
        payload_requires_tradeoffs=bool(d["vehicles"] * d["truck_capacity"] < a["demand"].sum()),
        overland_and_air_times_differ=bool(np.any(a["truck_time"][i, j] > a["air_time"][i, j])),
    )


PROBLEM = "P0145"
EXTENSION = False
SCOPE = "归档修订的卡车与无人机协同取送模型"
DIFFERENCE = (
    "每辆车配一架可重复出动的无人机；互斥服务方式共享到站时钟，每辆车与各自无人机分别满足容量约束。"
)
RETIRED_OPTIONS = {"--size": "56", "--shift-horizon-factor": "2"}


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
