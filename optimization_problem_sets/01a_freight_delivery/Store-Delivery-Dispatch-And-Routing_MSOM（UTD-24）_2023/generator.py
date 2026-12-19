#!/usr/bin/env python3
"""P0067 · 当前配送路线与未来司机派遣安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial.distance import cdist
import numpy as np


def _draw(rng, smoke, medium=False):
    n, h, K = (6, 4, 4) if smoke else (138, 9, 69) if medium else (1040, 14, 247)
    coords = rng.uniform(0, 65, (n + 1, 2))
    coords[-1] = [31, 37]
    base = cdist(coords, coords)
    travel = (
        np.ceil(base * (1 + 0.1 * (coords[:, 0, None] < coords[:, 0])))
        + rng.integers(1, 7, (n + 1, n + 1))
    ).astype(np.int16)
    np.fill_diagonal(travel, 0)
    demands = rng.integers(1, 5, n, dtype=np.int16)
    k = np.arange(K + 1)
    retention=np.zeros((h,h,K+1),dtype=np.int16)
    for p in range(h):
        # Increasing the number dispatched adds one independent service history.
        length=np.minimum(h-p,1+rng.geometric(rng.uniform(.26,.62),size=K))
        if p==0:
            length[rng.integers(K)]=h
        for f in range(p,h):
            retention[p,f,1:]=np.cumsum(length>f-p)
    clock = np.cumsum(rng.integers(10, 23, h))
    occupied = np.sort(rng.integers(1, 3 if smoke else 15, h + 1))[::-1]
    if smoke:
        occupied[:] = 0
    minimum=np.zeros(h,dtype=np.int16) if smoke else rng.integers(2,6 if medium else 12,h,dtype=np.int16)
    # Independently generated discrete marginal savings and dispatch overhead.
    scale=rng.uniform(125,300,h) if smoke else rng.uniform(2e5,7e5,h)
    savings=rng.lognormal(0.,1.35,(h,K))
    savings.sort(axis=1)
    savings*=scale[:,None]/savings.sum(axis=1,keepdims=True)
    costs=np.rint(.05*scale[:,None]+np.c_[np.cumsum(savings,axis=1)[:,::-1],np.zeros(h)]
                  +rng.uniform(.01,.1,(h,1))*scale[:,None]*k/K).astype("i4")
    return dict(
        customers=n,
        periods=h,
        fleet=K,
        capacity=10 if smoke else 18,
        latest_delivery=150 if smoke else 185,
        service=3,
        scope="Paper Section 5 AJRP F1 with fixed offline future cost and retention estimates, elementary current routes and strict future occupation only after the return threshold.",
    ), dict(
        travel=travel,
        demand=demands,
        clock=clock,
        occupied=occupied,
        minimum=minimum,
        costs=costs,
        retention=retention,
    )


def _packing(d,a):
    n=d["customers"]
    dist=a["travel"]
    used=np.zeros(n,dtype=bool)
    trips=[]
    for i in np.argsort(-dist[n,:n]):
        if used[i]:
            continue
        load,t=int(a["demand"][i]),int(dist[n,i])
        used[i]=True
        while True:
            available=(~used)&(load+a["demand"]<=d["capacity"])&(t+d["service"]+dist[i,:n]<=d["latest_delivery"])
            if not available.any():
                break
            j=int(np.argmin(np.where(available,dist[i,:n],np.inf)))
            load+=int(a["demand"][j])
            t+=int(dist[i,j])+d["service"]
            used[j]=True
            i=j
        trips.append(t+d["service"]+dist[i,n])
    if len(trips)+a["occupied"][0]>d["fleet"]:
        return False
    for p in range(d["periods"]):
        demand=a["occupied"][p+1]+np.count_nonzero(np.array(trips)>a["clock"][p])
        demand+=sum(int(a["retention"][j,p,a["minimum"][j]]) for j in range(p+1))
        if demand>d["fleet"]:
            return False
    return True


def structure(d, a):
    n = d["customers"]
    q = a["demand"]
    H = d["periods"]
    return dict(
        reference_dispatch=bool(_packing(d,a)),
        three_stop_capacity=bool(np.sort(q)[:3].sum() <= d["capacity"]),
        directed_routes=bool(np.any(a["travel"] != a["travel"].T)),
        multiple_future_waves=bool(H >= 4),
        interactions_after_two_waves=bool(np.any(a["retention"][0, 2] > 0)),
        many_admissible_dispatches=bool(np.all(a["minimum"] + 2 <= d["fleet"])),
        nonconstant_costs=bool(np.all(np.ptp(a["costs"], axis=1) > 0)),
    )


PROBLEM = "P0067"
EXTENSION = False
SCOPE = "Paper Section 5 AJRP F1 with fixed offline future cost and retention estimates, elementary current routes and strict future occupation only after the return threshold."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "3", "--periods": "250002"}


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
