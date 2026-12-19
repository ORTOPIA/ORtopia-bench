#!/usr/bin/env python3
"""P0460 · 为零担货运选择每日运输路线

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    T = 4 if smoke else 12 if medium else 20
    # Scheduled unit-capacity services. Both origin terminals can also act as relays.
    arcs = np.array([(0, 2), (1, 2), (0, 1), (1, 0)], dtype=np.int16)
    schedules = [rng.permutation(4) for _ in range(T // 4)]
    moves = arcs[np.concatenate(schedules)]
    mass = np.stack([rng.multinomial(10, [0.32, 0.41, 0.27]) + 2 for _ in range(T)]).astype(np.int16)
    leg = np.array(
        [
            [0, rng.integers(3, 7), rng.integers(9, 15)],
            [rng.integers(4, 8), 0, rng.integers(5, 9)],
            [6, 7, 0],
        ],
        dtype=np.int16,
    )
    return dict(
        days=T,
        due_after=0 if smoke else 2,
        late_tolerance=3 if smoke else 9,
        discount_numerator=7,
        discount_denominator=8,
        arrival_denominator=16,
        delivery_revenue=int(rng.integers(28, 40)),
        late_fee=int(rng.integers(3, 7)),
        outsourcing_cost=int(rng.integers(3, 6)),
        initial_origin=0,
        formulation="Discounted state-action occupation flow for the observed day-zero origin shipment. Each release day has finite joint demand at the two origin terminals, with day-specific positive probabilities. Both terminals offer the direct delivery and interterminal relay option; one capacity-limited service is scheduled each day.",
    ), dict(service=moves, arrival_mass=mass, leg_length=leg)


def distances(d, a):
    T = d["days"]
    travel = np.full((T, 3), 2 * T + 1, dtype=np.int32)
    travel[:, 2] = 0
    for _ in range(2 * T + 1):
        for q in reversed(range(T)):
            i, j = a["service"][q]
            tomorrow = travel[(q + 1) % T]
            travel[q, :2] = tomorrow[:2] + 1
            travel[q, i] = min(travel[q, i], 1 + tomorrow[j])
    length = np.asarray(a["leg_length"], dtype=np.int32).copy()
    for middle in range(3):
        length = np.minimum(length, length[:, middle, None] + length[None, middle, :])
    return travel, length[:, 2]


def layout(d, a):
    T = d["days"]
    travel, dist = distances(d, a)
    layers = []
    first = 0
    for day in range(T):
        levels = []
        stride = 1
        for age in range(T):
            locations = [
                loc
                for loc in (0, 1)
                if age == 0 or age - 1 + travel[day, loc] - d["due_after"] < d["late_tolerance"]
            ]
            if not locations:
                break
            levels.append((locations, stride))
            stride *= 1 + len(locations)
        layers.append(dict(levels=levels, size=stride, start=first))
        first += stride
    return layers, travel, dist


def structure(d, a):
    layers, _, _ = layout(d, a)
    return dict(
        # Each surviving state has its own balance equation and at least
        # one action (holding). Calendar changes alter the reachable ages.
        state_action_scale=d["days"] < 20 or sum(v["size"] for v in layers) > 1_000_000,
        all_days_have_actual_dispatches=len(a["service"]) == d["days"],
        both_delivery_and_transfer_choices=set(map(tuple, a["service"]))
        == {(0, 1), (1, 0), (0, 2), (1, 2)},
        stochastic_competing_shippers=bool(
            np.all(a["arrival_mass"] > 0)
            and np.all(a["arrival_mass"].sum(axis=1) == d["arrival_denominator"])
        ),
        no_carry_into_new_release=all(
            len(v["levels"]) < d["days"]
            or len(v["levels"]) == d["days"]
            and d["due_after"] + d["late_tolerance"] <= d["days"]
            for v in layers
        ),
        capacities_compete=any(len(l["levels"]) > 1 for l in layers),
    )


PROBLEM = "P0460"
EXTENSION = False
SCOPE = "零担网络的折现随机调度"
DIFFERENCE = "两个出发站在每天观察联合需求，共享有限容量的服务。直送和站间中转进入原折现状态占用流。"
RETIRED_OPTIONS = {}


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
