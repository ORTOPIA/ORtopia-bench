#!/usr/bin/env python3
"""P0446 · 航空公司旅程预订接受决策问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    nodes=5 if smoke else 6 if medium else 7
    edges=np.array([(i,i+1) for i in range(nodes-1)]+
                   [(i,j) for i in range(nodes-2) for j in range(i+2,nodes) if rng.random()<.35],dtype="i2")
    capacity=rng.integers(1,4,len(edges),dtype="i2")
    T = 5 if smoke else 16 if medium else 36
    paths = [(i,) for i in range(len(edges))]
    for length in range(2,nodes):
        paths.extend(
            path + (i,)
            for path in list(paths)
            if len(path) == length - 1
            for i, e in enumerate(edges)
            if e[0] == edges[path[-1], 1]
        )
    use = np.zeros((len(paths), len(edges)), dtype="i2")
    for j, path in enumerate(paths):
        use[j, list(path)] = 1
    length = use.sum(axis=1)
    demand = rng.uniform(0.35, 2.3, (T, len(paths)))
    prob = demand / demand.sum(axis=1, keepdims=True) * rng.uniform(0.76, 0.96, (T, 1))
    base = rng.uniform(4, 12, len(paths)) * np.sqrt(length)
    lo = base[None, :] * rng.uniform(0.28, 0.90, (T, len(paths)))
    hi = lo + base[None, :] * rng.uniform(0.45, 1.65, (T, len(paths)))
    return dict(
        model_scope="原模型内变参",
        paper_difference="在真实连接的航段上生成跨段行程和多期独立请求。每期每种行程的正报价为连续幂分布，观察报价后决定接受；保留每条航段的库存约束。",
        fare_law="CDF ((x-lo)/(hi-lo))^fare_exponent on [lo,hi] conditional on the itinerary arriving; at most one request per period.",
        formulation="For any state and itinerary, accepting the highest fare fraction maximizes revenue at fixed transition probability. For acceptance probability u and shape b=fare_exponent, expected revenue conditional on arrival is lo*u+(hi-lo)*b/(b+1)*(1-(1-u)^(1+1/b)).",
    ), dict(fare_exponent=rng.uniform(.7,2.4,lo.shape),legs=edges, capacity=capacity, itinerary=use, prob=prob, lo=lo, hi=hi)


def structure(d, a):
    p = a["prob"]
    A = a["itinerary"]
    mask = A.sum(axis=1) >= 2
    return dict(
        multistage_horizon=len(p) > 3,
        shared_legs=bool(np.max(A[mask].sum(axis=0)) >= 2),
        conditional_continuous_fares=bool(np.min(a["hi"] - a["lo"]) > 0),
        competing_products=bool(np.all(A.sum(axis=0) >= 2)),
        nonconstant_arrivals=bool(np.all(np.ptp(p, axis=0) > 0) and np.max(p.sum(axis=1)) < 1),
    )


PROBLEM = "P0446"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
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
