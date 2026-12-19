#!/usr/bin/env python3
"""P0055 · 分时充电的电动共享乘车服务

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, k, ns, nperiod = (6, 2, 2, 4) if smoke else (28, 6, 12, 9) if medium else (120, 20, 12, 16)
    sign = rng.choice([-1, 1], n)
    sign[:2]=[1,-1]
    p = np.column_stack((32 + sign * rng.uniform(12, 25, n), rng.uniform(8, 48, n)))
    q = np.column_stack((32 - sign * rng.uniform(12, 25, n), rng.uniform(8, 48, n)))
    same=rng.random(n)<.4
    same[:2]=[True,False]
    q[same,0]=32+sign[same]*rng.uniform(12,25,same.sum())
    depot = np.array([32.0, 28.0])
    stations = (
        np.array([[32.0, 29.0], [51.0, 26.0]])
        if smoke
        else np.array([[x, y] for x in (12.0, 32.0, 52.0) for y in (8.0, 21.0, 34.0, 47.0)])
    )
    stations = stations + rng.uniform(-1.5, 1.5, stations.shape)
    # Distinct time-event copies allow a vehicle to revisit the same physical
    # charger after other trips, as in the paper's C' set.
    stations[:2]=np.array([[31.,30.],[33.,26.]])+rng.uniform(-1,1,(2,2))
    sites = np.repeat(np.arange(ns), 2)
    sites = np.r_[sites,np.arange(n//2)%2]
    coords = np.vstack((depot, p, q, stations[sites], depot))
    N = len(coords)
    H = 520 if smoke else 1100
    load = rng.integers(1, 3, n)
    lo = np.zeros(N)
    hi = np.full(N, H, dtype=float)
    lo[1 : n + 1] = rng.integers(0, 30 if smoke else 75, n)
    hi[1 : 2 * n + 1] = rng.integers(int(0.72 * H), H, 2 * n)
    service = rng.integers(1, 4, N).astype(float)
    service[[0, -1]] = 0
    direct = np.linalg.norm(p - q, axis=1)
    rates = rng.permutation(nperiod).astype(float) / (2 * nperiod) + 0.32
    knots = np.linspace(0, H, nperiod + 1)
    desc = dict(
        requests=n,
        vehicles=k,
        time_bands=nperiod,
        capacity=4,
        battery=270.0,
        initial=18.0,
        reserve=5.0,
        time_per_km=1.0,
        kwh_per_km=1.0,
        charge_rate=3.0,
        km_cost=2.0,
        excess_cost=2.7,
        big_m=10 * H,
        paper_scope="Fixed-model Eq.15 excludes the direct pickup-to-its-own-dropoff edge even for one customer; exact grouping and all-vehicle precedence/ride-time rows are retained. The full two-dimensional city, multi-vehicle fleet, positive nonuniform tariffs, finite battery and station event copies replace the archived single radial corridor.",
    )
    return desc, dict(
        coords=coords,
        site=sites,
        load=np.r_[0, load, -load, np.zeros(len(sites) + 1)],
        service=service,
        lo=lo,
        hi=hi,
        rho=direct + rng.uniform(119, 147, n),
        rates=rates,
        knots=knots,
    )


def network(d, a):
    n = d["requests"]
    N = len(a["coords"])
    end = N - 1
    P = np.arange(1, n + 1)
    D = P + n
    C = np.arange(2 * n + 1, end)
    arcs = ~np.eye(N, dtype=bool)
    arcs[:, 0] = False
    arcs[end] = False
    # A positive pickup load cannot be followed by an empty charger or end depot.
    # A negative dropoff load cannot immediately follow an empty left depot or
    # empty charger. Summing Eq.15 with the mandatory visits forces x[p,d(p)]=0.
    arcs[np.ix_(P, np.r_[C, end])] = False
    arcs[np.ix_(np.r_[0, C], D)] = False
    arcs[P, D] = False
    arcs[np.ix_(C, C)] &= a["site"][:, None] != a["site"]
    i, j = np.nonzero(arcs)
    dist = np.linalg.norm(a["coords"][:, None, :] - a["coords"][None, :, :], axis=2)
    return P, D, C, i, j, dist


def _paired_dispatch(d,a,dist):
    # Route disjoint pairs through distinct copies at a depot-area station.
    # Each pair is picked up together, then dropped off in pickup order.
    n=d["requests"]
    positions=np.arange(len(a["coords"])-1-n//2,len(a["coords"])-1)
    k=d["vehicles"]
    for truck in range(k):
        node,t,battery=0,0.,d["initial"]
        for pair in range(truck,n//2,k):
            i=1+2*pair
            station=positions[pair]
            battery-=dist[node,station]
            if battery<0:
                return False
            t+=dist[node,station]+a["service"][station]+(d["battery"]-battery)/d["charge_rate"]
            node,battery=station,d["battery"]
            onboard=0
            pickup={}
            for j in (i,i+1,i+n,i+n+1):
                t=max(t+dist[node,j],a["lo"][j])
                if t>a["hi"][j]:
                    return False
                battery-=dist[node,j]
                onboard+=a["load"][j]
                t+=a["service"][j]
                if j<=n:
                    pickup[j]=t
                elif t-pickup[j-n]>a["rho"][j-n-1]:
                    return False
                if battery<0 or not 0<=onboard<=d["capacity"]:
                    return False
                node=j
        if battery-dist[node,-1]<d["reserve"] or t+dist[node,-1]>a["hi"][-1]:
            return False
    return True


def structure(d, a):
    P, D, C, i, j, dist = network(d, a)
    energy_floor = (dist[P, D] @ a["load"][P]) / d["capacity"] * d["kwh_per_km"]
    return dict(
        feasible_dispatch=_paired_dispatch(d,a,dist),
        two_dimensional_city=int(np.linalg.matrix_rank(a["coords"] - a["coords"][0])) == 2,
        obligatory_charging=d["requests"] < 3
        or bool(energy_floor > d["vehicles"] * (d["initial"] - d["reserve"])),
        positive_varying_tou=bool(a["rates"].min() > 0 and np.ptp(a["rates"]) > 0),
        many_to_many_pairing=d["requests"] > 1,
        physical_charger_choice=len(set(a["site"])) > 1,
        heterogeneous_windows=bool(np.ptp(a["hi"]) > 0),
        positive_boarding_times=bool(np.all(a["service"][np.r_[P, D]] > 0)),
    )


PROBLEM = "P0055"
EXTENSION = False
SCOPE = "含分时充电计费的电动接送模型"
DIFFERENCE = "每个请求对应一对取送点；保留同站重复充电、车上乘客数、电池状态和跨电价时段计量。"
RETIRED_OPTIONS = {"--size": "520"}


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
