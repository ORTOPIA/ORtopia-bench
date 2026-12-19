#!/usr/bin/env python3
"""P0527 · Dynamic-Euclidean-Repairperson-Routing

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

GRID = 16384


def _draw(rng, smoke, medium=False):
    n = 8 if smoke else 104 if medium else 1440
    points = rng.choice((GRID + 1) ** 2, size=n, replace=False)
    arrays = dict(
        x=(points % (GRID + 1)).astype("i4"),
        y=(points // (GRID + 1)).astype("i4"),
        weight=rng.permutation(np.arange(1, n + 1, dtype="i4")),
    )
    i, j = np.triu_indices(n, 1)
    arrays.update(first=i.astype("i2"), second=j.astype("i2"))
    data = dict(
        stations=n,
        coordinate_denominator=GRID,
        arrival_rate="1/4",
        service_times=["1/2", "3/2"],
        service_probabilities=["1/2", "1/2"],
        speed=1,
        server_count=1,
        anchor=[GRID // 2, GRID // 2],
        counted_rows="At departure from the central standby point, exactly two distinct customers are pending. Each listed unordered pair has two immediate dispatch probabilities and one physical single-server row p_i+p_j<=1. Idling is allowed. All pairs are jointly reachable with positive probability under a return-to-centre policy. States with any other backlog, other positions, and all later arrivals remain in the full policy domain and are excluded from the finite lower counts.",
        scope="An infinite sequence of independent marked Poisson arrivals. Serve one request at a time at unit travel speed with no preemption of on-site service. All causal routing, waiting and standby policies are admissible; the actual duration is unknown when dispatched. Minimize stationary expected time from arrival to completed service. The weighted, finite, irregular service sites replace the original continuous uniform locations. There is no fixed batch release, fleet, horizon, or pre-specified route.",
    )
    return data, arrays


def structure(d, a):
    n = d["stations"]
    pairs = n * (n - 1) // 2
    points = np.stack([a["x"], a["y"]], axis=1)
    return dict(
        irregular_sites=bool(
            np.unique(points, axis=0).shape[0] == n and np.linalg.matrix_rank(points - points[0]) == 2
        ),
        heterogeneous_rate=bool(np.all(a["weight"] > 0) and np.unique(a["weight"]).size == n),
        pending_pairs=bool(
            len(a["first"]) == len(a["second"]) == pairs and np.all(a["first"] < a["second"])
        ),
        stochastic_duration=len(set(d["service_times"])) > 1
        and all(t != "0" for t in d["service_probabilities"]),
        joint_server=d["server_count"] == 1 and d["arrival_rate"] != "0",
    )


PROBLEM = "P0527"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "An infinite sequence of independent marked Poisson arrivals. Serve one request at a time at unit travel speed with no preemption of on-site service. All causal routing, waiting and standby policies are admissible; the actual duration is unknown when dispatched. Minimize stationary expected time from arrival to completed service. The weighted, finite, irregular service sites replace the original continuous uniform locations. There is no fixed batch release, fleet, horizon, or pre-specified route.\n将连续均匀服务位置改为带不同到达权重的离散地址。保留连续时间泊松到达、无限期、单车和一般非预知策略。"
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
