#!/usr/bin/env python3
"""P0080 · 提前取消与扰动发生后的飞机恢复安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def slot_codes(a, flight, delay):
    start = a["depart"][flight] + delay
    end = start + a["duration"][flight]
    # An airport's interval counts every departure and arrival within it.
    return (
        int(a["origin"][flight] * 100 + start // 10),
        int(a["destination"][flight] * 100 + end // 10),
    )


def _draw(rng, small, medium=False):
    bases, aircraft, waves = (2, 3, 4) if small else (5, 7, 5) if medium else (8, 10, 6)
    flights = aircraft * waves
    homes = rng.permutation(np.arange(aircraft) % bases)
    current = homes.copy()
    origins, destinations, departures = [], [], []
    wave_start=np.r_[6,6+np.cumsum(rng.integers(23,34,waves-1))]
    for w in range(waves):
        origins.extend(current)
        current = (current + rng.integers(1, bases, aircraft)) % bases
        destinations.extend(current)
        departures.extend(wave_start[w] + rng.integers(0, 8, aircraft))
    nominal = np.tile(np.arange(aircraft), waves)
    compat = rng.random((aircraft, flights)) < 0.72
    compat[nominal, np.arange(flights)] = True
    for f in range(flights):
        if compat[:, f].sum() < 2:
            compat[(nominal[f] + 1) % aircraft, f] = True
    nprofiles = 3 if small else 6 if medium else 10
    ready = np.zeros((nprofiles, aircraft), dtype="i4")
    for p in range(1, nprofiles):
        count=aircraft if p==nprofiles-1 else rng.integers(1,aircraft)
        affected=rng.choice(aircraft,count,replace=False)
        ready[p,affected]=rng.integers(15,47,count)
    a = dict(
        home=homes,
        needed=np.bincount(homes, minlength=bases),
        origin=np.array(origins),
        destination=np.array(destinations),
        depart=np.array(departures),
        duration=rng.integers(15, 20, flights),
        turn=rng.integers(2, 5, aircraft),
        delay=np.array([0, 5]),
        allowed=compat,
        ready=ready,
        swap=rng.uniform(3, 15, (aircraft, flights)),
        delay_rate=rng.uniform(0.9, 4.0, flights),
        advance_cost=rng.uniform(22, 62, flights),
        base_cost=rng.uniform(18, 55, bases),
    )
    a["swap"][nominal, np.arange(flights)] = 0.0
    buckets = {}
    for f in range(flights):
        for dt in a["delay"]:
            for h in slot_codes(a, f, dt):
                buckets.setdefault(h, set()).add(f)
    # Single-flight intervals cannot impose a competing-flight restriction.
    keys = sorted(h for h, fs in buckets.items() if len(fs) >= 2)
    a["slots"] = np.array(keys, dtype="i4")
    counts = np.array([len(buckets[k]) for k in keys])
    rows_per = flights + aircraft + len(keys) + bases
    samples = 5 if small else 87 if medium else (1_005_000 // rows_per + 1)
    profiles = np.arange(samples) % nprofiles
    rng.shuffle(profiles)
    weather_base = rng.integers(0, bases, samples)
    weather_wave = rng.integers(0, waves, samples)
    affected = (np.asarray(keys)[None, :] // 100 == weather_base[:, None]) | (
        np.abs(np.asarray(keys)[None, :] % 100 - wave_start[weather_wave[:, None]] // 10) <= 1
    )
    # Whole airports and periods experience correlated disruption; individual
    # slot restrictions and flight-specific real-time costs also vary.
    restrict = rng.random((samples, len(keys))) < np.where(affected, 0.78, 0.27)
    cap = np.where(restrict, 1, np.maximum(2, np.minimum(4, counts)))
    if small:
        cap[0] = 1
        cap[1] = np.maximum(2, np.minimum(4, counts))
    expensive = (a["origin"][None, :] == weather_base[:, None]) | (
        np.arange(flights)[None, :] // aircraft == weather_wave[:, None]
    )
    a.update(
        profile=profiles,
        cap=cap.astype("i2"),
        weights=rng.integers(1, 5, samples),
        realtime=a["advance_cost"]
        + rng.uniform(10, 55, (samples, flights))
        + expensive * rng.uniform(5, 24, flights),
    )
    d = dict(
        model_scope="原论文两阶段完整航线模型内变参",
        horizon=int(max(a["depart"] + a["duration"]) + max(a["delay"])),
        paper_difference="合成多航班、多飞机可用时间与机型资格、两档延误、机场时隙容量和恢复成本。对每个飞机可用性情景完整枚举可行航线，保留跨情景共同预取消与逐情景改派、实时取消和终场基地缺口。",
    )
    return d, a


def routes(d, a, profile):
    """DFS of all chronological flight-copy sequences, including the idle route."""
    planes = len(a["home"])
    schedules = []
    for plane in range(planes):
        options = [[] for _ in a["needed"]]
        for flight in np.flatnonzero(a["allowed"][plane]):
            for copy, dt in enumerate(a["delay"]):
                start = a["depart"][flight] + dt
                end = start + a["duration"][flight]
                if end <= d["horizon"]:
                    options[a["origin"][flight]].append((int(start), int(end), int(flight), copy))
        choices = []

        def extend(base, earliest, legs, chosen):
            choices.append((base, tuple(legs)))
            for start, end, flight, copy in options[base]:
                if start >= earliest and flight not in chosen:
                    extend(
                        a["destination"][flight],
                        end + a["turn"][plane],
                        legs + [(flight, copy)],
                        chosen | {flight},
                    )

        extend(a["home"][plane], a["ready"][profile, plane], [], set())
        schedules.append(choices)
    return schedules


def structure(d, a):
    base = routes(d, a, 0)
    alts = [set(f for _, legs in choices for f, _ in legs) for choices in base]
    profile_changes = any(
        len(choices) != len(base[plane]) for plane, choices in enumerate(routes(d, a, 1))
    )
    return dict(
        shared_flight_decisions=bool(
            len(a["depart"]) >= 6 and (len(a["profile"]) < 100 or len(a["depart"]) >= 25)
        ),
        aircraft_compete_for_flights=bool(
            any(alts[i] & alts[j] for i in range(len(alts)) for j in range(i))
        ),
        real_multileg_routes=bool(any(len(legs) >= 2 for choices in base for _, legs in choices)),
        alternate_timing_copies=bool(
            any(copy > 0 for choices in base for _, legs in choices for _, copy in legs)
        ),
        competing_airport_windows=bool(len(a["slots"]) >= 2 and np.any(np.ptp(a["cap"], axis=0) > 0)),
        changing_aircraft_availability=bool(
            profile_changes and len(np.unique(a["profile"])) == len(a["ready"])
        ),
        alternative_end_bases=bool(all(len(set(end for end, _ in choices)) >= 2 for choices in base)),
        distinct_cost_and_capacity_scenarios=bool(
            np.unique(a["realtime"][:, 0]).size == len(a["profile"])
            and np.all(a["realtime"] > a["advance_cost"])
        ),
    )


PROBLEM = "P0080"
EXTENSION = False
SCOPE = "原论文两阶段完整航线模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--aircraft": "1", "--waves": "2", "--scenarios": "170003"}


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
