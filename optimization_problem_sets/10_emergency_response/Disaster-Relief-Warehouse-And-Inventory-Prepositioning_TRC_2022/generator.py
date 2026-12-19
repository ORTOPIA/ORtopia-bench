#!/usr/bin/env python3
"""P0464 · 救灾仓库开设、物资预置与灾后响应安排问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    N, T = (3, 2) if small else (4, 2) if medium else (5, 3)
    roads = np.array([(i,(i+1)%N) for i in range(N)]+[(0,2),(2,1)], dtype="int32")
    E = len(roads)
    k = 2 * N + 2 * N * T + E
    mean = rng.permutation(np.linspace(0.13, 0.84, k))
    mean[:N] = np.linspace(.18,.54,N)
    # Demand, purchasing, usable stock and highway service all have genuine intervals.
    dlo = rng.integers(8, 20, (N, T))
    dhi = dlo + rng.integers(18, 35, (N, T))
    plo = rng.integers(1, 5, (N, T))
    phi = plo + rng.integers(5, 12, (N, T))
    rlo = rng.integers(20, 42, N) / 100
    rhi = rng.integers(67, 86, N) / 100
    vlo = rng.integers(4, 9, E)
    vhi = vlo + rng.integers(8, 14, E)
    second=rng.uniform(.12,.66,k)
    second[:N]=rng.uniform(.08,.25,N)
    return dict(
        level_order="Leading level axis on all interval tables. Mean is [level, normalized hits, demands, procurement, survival, road capacity] with each level flattened. At most one hit level per site.",
        sites=N,
        items=T,
        roads=E,
        disaster_levels=2,
        support="Full Cartesian product of local disaster indicators and continuous demand, procurement, stock-survival and road-capacity intervals. Dependence is unrestricted subject to all marginal means.",
        transformation="For each fixed hit pattern the recourse LP is convex in its affine uncertain right-hand side. Interpolate to box vertices preserving all moments. An inactive endpoint column is minimized analytically over its full range in the moment-dual epigraph.",
        paper_difference="Synthetic directed relief corridor with one disaster level. All nodes may open warehouses; distinct commodities compete for each warehouse and road. Post-event procurement, shortage and holding are represented by their exact three-piece cost.",
    ), dict(
        road=roads,
        demand_lo=np.stack((dlo,dlo+5)),
        demand_hi=np.stack((dhi,dhi+11)),
        procure_lo=np.stack((plo,plo*0.7)),
        procure_hi=np.stack((phi,phi*0.8)),
        rho_lo=np.stack((rlo,rlo*0.7)),
        rho_hi=np.stack((rhi,rhi*0.85)),
        road_lo=np.stack((vlo,vlo*0.65)),
        road_hi=np.stack((vhi,vhi*0.8)),
        nominal=vhi + rng.integers(2, 8, E),
        mean=np.stack((mean,second)),
        opening=rng.integers(12, 27, N),
        space=rng.integers(24, 45, N),
        volume=np.arange(1, T + 1),
        handling=np.arange(T, 0, -1),
        acquire=rng.integers(1, 3, T),
        buy=rng.integers(8, 15, T),
        unmet=rng.integers(47, 68, T),
        hold=rng.integers(1, 3, T),
        trans=rng.integers(1, 5, (E, T)),
    )


def structure(d, a):
    n, t = d["sites"], d["items"]
    lohi = [
        ("demand_lo", "demand_hi"),
        ("procure_lo", "procure_hi"),
        ("rho_lo", "rho_hi"),
        ("road_lo", "road_hi"),
    ]
    out = dict(
        all_candidates_have_finite_capacity=bool(np.all(a["space"] > 0) and np.all(a["opening"] > 0)),
        full_support_intervals=bool(
            all(np.all(a[lo] < a[hi]) for lo, hi in lohi)
            and np.all(a["road_hi"] < a["nominal"])
            and np.all(a["rho_hi"] < 1)
        ),
        interior_moments=bool(np.all((a["mean"] > 0) & (a["mean"] < 1))),
        connected_relief_corridor=all((i,(i+1)%n) in set(map(tuple,a['road'])) for i in range(n)),
        feasible_cost_order=bool(
            np.all(a["unmet"] > a["buy"]) and np.all(a["buy"] > a["acquire"]) and np.all(a["hold"] > 0)
        ),
        no_answers_in_inputs=not any(
            k in a for k in ("solution", "policy", "start", "worst_distribution")
        ),
    )
    if n >= 3:
        out.update(
            no_two_atom_law_can_match_hit_means=len(set(a["mean"][0,:n])) >= 3,
            multiple_items_share_storage_and_roads=bool(
                t > 1 and np.all(a["volume"] > 0) and np.all(a["handling"] > 0)
            ),
            high_demands_exceed_local_warehouse_space=bool(
                np.all(a["demand_hi"] @ a["volume"] > a["space"])
            ),
        )
    return out


PROBLEM = "P0464"
EXTENSION = False
SCOPE = "矩约束分布鲁棒救援模型"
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
