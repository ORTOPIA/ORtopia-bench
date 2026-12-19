#!/usr/bin/env python3
"""P0071 · 同时考虑机场与航路容量的航班时刻安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, airports, sectors, width = (
        (9, 3, 4, 6) if smoke else (642, 5, 6, 26) if medium else (8600, 8, 9, 35)
    )
    horizon = 145 if smoke else 303 if medium else 1440
    airports_of = rng.integers(airports,size=(n,2))
    count=rng.integers(1,5,n)
    airspace=np.argsort(rng.random((n,sectors)),axis=1)[:,:4]
    airspace[np.arange(4)>=count[:,None]]=-1
    # After the final active airspace leg repeat the arrival event.
    travel=rng.integers(2,6,(n,5))*(np.arange(5)<=count[:,None])
    turn=rng.integers(3,8,n)
    chain=rng.integers(1,4,n)
    chain[0]=3
    owner=np.repeat(np.arange(n),chain)[:n]
    first=np.flatnonzero(owner[1:]==owner[:-1])
    following=first+1
    start=4*rng.integers(1,(horizon-width-95)//4,n)
    spare=rng.integers(-2,5,len(first))
    spare[0]=-1
    offsets=rng.integers(1,airports,n)
    airports_of[:,1]=(airports_of[:,0]+offsets)%airports
    for i,j,s in zip(first,following,spare):
        airports_of[j,0]=airports_of[i,1]
        airports_of[j,1]=(airports_of[j,0]+offsets[j])%airports
        start[j]=start[i]+travel[i].sum()+turn[i]+s
    base=start[:,None]+np.column_stack([np.zeros(n,int),travel.cumsum(axis=1)])
    departure = rng.choice([1, 2, 3], (airports, horizon), p=[0.16, 0.64, 0.2])
    arrival = rng.choice([1, 2, 3], (airports, horizon), p=[0.14, 0.6, 0.26])
    occupancy = rng.integers(8, 13, (sectors, horizon))
    if smoke:
        # Overlapping sector windows in the smoke instance exercise the airspace rows.
        occupancy[:] = 2
    # Retain a recoverable window even in heavily bunched waves.
    delta=rng.integers(0,width-4,n)
    for i,j in zip(first,following):
        delta[j]=max(delta[j],start[i]+delta[i]+travel[i].sum()+turn[i]-start[j])
    probe=dict(airports=airports_of,sectors=airspace,depart_cap=departure,arrive_cap=arrival,sector_cap=occupancy)
    for cap,used in zip((departure,arrival,occupancy),usage(probe,base+delta[:,None])):
        np.maximum(cap,used,out=cap)
    ground = rng.integers(1, 6, n)
    return dict(
        model_scope="原模型内变参",
        width=width,
        paper_difference="每班前 sector_count 个扇区有效，-1 为补齐，重复的到达事件忽略。保留固定航路、起降架次、航段在空飞机数与前序航班周转。按航班各事件的可行窗口建立累计到达变量，末时刻固定为一。使用有波峰的发布时刻和独立的逐时段容量。",
    ), dict(
        airports=airports_of,
        sectors=airspace,
        sector_count=count,
        base=base,
        turn=turn,
        previous=first,
        next=following,
        depart_cap=departure,
        arrive_cap=arrival,
        sector_cap=occupancy,
        ground=ground,
        air=ground + rng.integers(1, 8, n),
    )


def usage(a, times):
    airports = a["airports"]
    sectors = a["sectors"]
    departures = np.zeros_like(a["depart_cap"])
    arrivals = np.zeros_like(a["arrive_cap"])
    occupancy = np.zeros_like(a["sector_cap"])
    np.add.at(departures, (airports[:, 0], times[:, 0]), 1)
    np.add.at(arrivals, (airports[:, 1], times[:, -1]), 1)
    for leg in range(1,sectors.shape[1]+1):
        use=sectors[:,leg-1]>=0
        idx = sectors[use, leg - 1]
        np.add.at(occupancy, (idx, times[use, leg]), 1)
        np.add.at(occupancy, (idx, times[use, leg + 1]), -1)
    return departures, arrivals, occupancy.cumsum(axis=1)


def structure(d, a):
    base = a["base"]
    pr, nx = a["previous"], a["next"]
    dep, arr, sec = usage(a, base)
    return dict(
        on_time_schedule_infeasible=bool(
            np.any(dep > a["depart_cap"])
            or np.any(arr > a["arrive_cap"])
            or np.any(sec > a["sector_cap"])
            or np.any(base[pr, -1] + a["turn"][pr] > base[nx, 0])
        ),
        linked_aircraft_require_delay=bool(np.any(base[pr, -1] + a["turn"][pr] > base[nx, 0])),
        consistent_aircraft_connections=bool(np.all(a["airports"][pr, 1] == a["airports"][nx, 0])),
        varying_cost_of_delay=bool(np.ptp(a["ground"]) > 0 and np.all(a["air"] > a["ground"])),
        shared_sectors=bool(np.unique(a["sectors"], return_counts=True)[1].max() > 1),
        separate_airport_calendars=bool(np.any(a["depart_cap"] != a["arrive_cap"])),
        positive_traversal_windows=bool(
            np.array_equal(np.diff(base,axis=1)>0,np.arange(5)<=a["sector_count"][:,None]) and np.max(base) + d["width"] < a["depart_cap"].shape[1]
        ),
    )


PROBLEM = "P0071"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "333340"}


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
