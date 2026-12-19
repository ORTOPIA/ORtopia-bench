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
    # Three services per day. A third terminal can be a destination
    # independently of which shipper originates the parcel.
    extra=arcs[(np.concatenate(schedules)+2)%4]
    daily=np.stack((moves,extra,np.column_stack((rng.integers(2,size=T),np.full(T,3)))),axis=1)
    mass = np.stack([rng.multinomial(10, [0.32, 0.41, 0.27]) + 2 for _ in range(T)]).astype(np.int16)
    leg = np.array(
        [
            [0, rng.integers(3, 7), rng.integers(9, 15)],
            [rng.integers(4, 8), 0, rng.integers(5, 9)],
            [6, 7, 0],
        ],
        dtype=np.int16,
    )
    leg=np.pad(leg,((0,1),(0,1)))
    leg[:3,3]=rng.integers(5,13,3)
    leg[3,:3]=rng.integers(5,13,3)
    return dict(
        destination_law="Given a release, destination 2 or 3 is drawn with destination_mass[day,origin,:]/16. Use all daily_service arcs with service_capacity.",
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
        initial_destination=2,
        arrival_order="arrival_mass[t] indexes no arrival, one at origin 0, one at origin 1. Given origin i, allowed next movements are to 1-i or the shipment destination, plus holding.",
        timing="Shipment released at day t, due at end of day t+due_after. Outsource if earliest remaining arrival would be late by late_tolerance or more.",
        formulation="Discounted state-action occupation flow for the observed day-zero origin shipment. Each release day has finite joint demand at the two origin terminals, with day-specific positive probabilities. Both terminals offer the direct delivery and interterminal relay option; three capacity-limited services are scheduled each day.",
    ), dict(service=moves,arrival_mass=mass,leg_length=leg,
            daily_service=daily,service_capacity=rng.integers(1,3,daily.shape[:2]),
            destination_mass=np.stack([rng.multinomial(14,[.5,.5],size=2)+1 for _ in range(T)]))


def structure(d,a):
    net=a["daily_service"]
    return dict(positive_capacity=bool(np.all(a['service_capacity']>0)),
                origin_choices=bool(len(set(net[:,:,0].ravel()))==2),
                multiple_destinations=bool(set(net[:,:,1].ravel())=={0,1,2,3}),
                valid_law=bool(np.all(a["arrival_mass"].sum(1)==16) and np.all(a["destination_mass"].sum(2)==16)))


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
