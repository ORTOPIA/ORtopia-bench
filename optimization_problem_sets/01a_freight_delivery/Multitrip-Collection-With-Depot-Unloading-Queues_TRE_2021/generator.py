#!/usr/bin/env python3
"""P0094 · 带客户时间窗与车场卸货排队的多趟收集运输

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n = 6 if small else 72 if medium else 1060
    xy = rng.uniform(0.0, 1.0, (n + 1, 2))
    xy[n] = [0.48, 0.51]
    dist = np.linalg.norm(xy[:, None] - xy[None, :], axis=2) * (3.0 if small else 7.0)
    drive = np.ceil(dist).astype("i2")
    demand = (
        rng.permutation([1, 1, 1, 1, 2, 2]) if small else rng.choice([1, 2, 3], n, p=[0.35, 0.43, 0.22])
    )
    length = 3 if small else 6
    slots = 15 if small else int(np.ceil(1.55 * demand.sum() / length))
    horizon = length * slots
    release = rng.integers(0, int(0.46 * horizon) + 1, n)
    width = rng.integers(int(0.48 * horizon), int(0.70 * horizon) + 1, n)
    late = np.minimum(horizon - 1, release + width)
    d = dict(
        model_scope="原完整整数单趟集合 (44)–(48) 的紧凑等价编码",
        paper_difference="合成二维客户、相交时间窗、多趟车队和单个卸货位置。使用真实卸货起始槽标识每趟，客户间弧表示顺序，保留完整可行行程集合。整数时长使每趟总能推迟到整时点发车；保留每个槽内真实车队占用和连续卸货预留。原计数无限的列集合无需逐列存储。",
        capacity=5 if small else 13,
        fleet=2 if small else 5,
        slot_length=length,
        slots=slots,
        unload_per_unit=1,
    )
    a = dict(
        coordinates=xy,
        distance=dist,
        drive=drive,
        demand=demand,
        early=release,
        late=late,
        service=rng.integers(1, 3, n),
    )
    return d, a


def valid_arcs(d, a):
    n = len(a["demand"])
    travel = a["drive"][:n, :n] + a["service"][:, None]
    valid = (~np.eye(n, dtype=bool)) & (a["demand"][:, None] + a["demand"] <= d["capacity"])
    valid &= (np.maximum(a["early"], a["drive"][n, :n]) + a["service"])[:, None] + a["drive"][
        :n, :n
    ] <= a["late"]
    i, j = np.nonzero(valid)
    return i.astype("i4"), j.astype("i4"), travel[i, j]


def structure(d, a):
    n = len(a["demand"])
    i, j, _ = valid_arcs(d, a)
    # Explicit feasible ordered triples from mutually competing customers,
    # independent of the full solution's chosen routes.
    route_count = 0
    customers_in_triples = set()
    ng = min(n, 14)
    for u in range(ng):
        for v in range(ng):
            for w in range(ng):
                if len({u, v, w}) < 3 or a["demand"][[u, v, w]].sum() > d["capacity"]:
                    continue
                clock = 0
                prev = n
                for loc in (u, v, w):
                    clock = max(clock + a["drive"][prev, loc], a["early"][loc])
                    if clock > a["late"][loc]:
                        break
                    clock += a["service"][loc]
                    prev = loc
                else:
                    arrival = clock + a["drive"][w, n]
                    load = a["demand"][[u, v, w]].sum()
                    if (
                        np.ceil(arrival / d["slot_length"]) + np.ceil(load / d["slot_length"])
                        <= d["slots"]
                    ):
                        route_count += 1
                        customers_in_triples.update((u, v, w))
    return dict(
        many_alternate_successors=bool(len(i) > n * 2),
        overlapping_feasible_multistop_trips=bool(route_count >= 4 and len(customers_in_triples) >= 4),
        fleet_and_queue_compete=bool(d["fleet"] > 1 and d["slot_length"] < d["capacity"]),
        differing_time_windows=bool(np.ptp(a["early"]) > 0 and np.ptp(a["late"]) > 0),
        demand_exceeds_one_trip=bool(a["demand"].sum() > d["capacity"]),
        two_dimensional_network=bool(
            np.linalg.matrix_rank(a["coordinates"] - a["coordinates"].mean(axis=0)) == 2
        ),
    )


PROBLEM = "P0094"
EXTENSION = False
SCOPE = "原完整整数单趟集合 (44)–(48) 的紧凑等价编码"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--collection-wheel": None, "--size": "1000032"}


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
