"""Inspect ties in the primary fleet objective while retaining the published timetable."""
from hashlib import sha256
import json
from pathlib import Path
from random import Random
from time import perf_counter

from charge_capacity import solve


def assign(d, seed):
    ready=[a+b+c for a,b,c in zip(d["end"],d["service_duration"],d["deadhead_duration"])]
    order=sorted(d["service_trips"],key=lambda i:(d["start"][i],i))
    rng=Random(seed)
    buses=[]
    for trip in order:
        available=[chain for chain in buses if ready[chain[-1]]<=d["start"][trip]]
        if available:
            rng.choice(available).append(trip)
        else:
            buses.append([trip])
    active=max(([i for i in order if d["start"][i]<=t<ready[i]] for t in d["start"]),key=len)
    assert len(active)==len(buses)==len(d["transit_witness"]["chains"])
    assert sorted(i for bus in buses for i in bus)==d["service_trips"]
    return buses,active
