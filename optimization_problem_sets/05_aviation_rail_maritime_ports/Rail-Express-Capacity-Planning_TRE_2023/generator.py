#!/usr/bin/env python3
"""P0195 · 高铁快递运力预留与包裹分配

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    S, K1, K2, K3, N, W = (
        (4, 1, 1, 1, 4, 3) if small else (9, 8, 12, 8, 33, 48) if medium else (9, 8, 12, 8, 33, 3251)
    )
    K = K1 + K2 + K3
    ods = np.array([(i, j) for i in range(S - 1) for j in range(i + 1, S)])
    if small:
        use = np.array([[0, 2], [1, 3], [0, 3], [2, 3]])
    else:
        keep = [(i, i + 1) for i in range(S - 1)] + [(0, 4), (2, 7), (3, 8)]
        rest = np.array([x for x in ods if tuple(x) not in keep])
        use = np.vstack([keep, rest[rng.choice(len(rest), N - len(keep), replace=False)]])
    origins, ends = use.T
    demand = rng.integers(1, 3 if small else 10, (W, N), dtype="i2")
    if not small:
        # Market-specific demand shocks with a common daily loading factor.
        demand += rng.integers(0, 4, (W, 1), dtype="i2") * (1 + (origins % 3 == 0)).astype("i2")
    weights = rng.integers(1, 8, W)
    return dict(
        model_scope="原论文两阶段高铁货运运力预留与整数分配",
        stations=S,
        k1=K1,
        k2=K2,
        k3=K3,
        coaches=3,
        c1=3 if small else 7,
        c2=2 if small else 5,
        c3=3 if small else 9,
        paper_difference="合成各站装卸上限、不同起讫站的订单与多列车报价，预留和开行决策在全部情景间共用。把原式逐站递推的在途件数按起讫站直接求和，严格保留各区段的运力。",
    ), dict(
        origin=origins.astype("i4"),
        end=ends.astype("i4"),
        demand=demand,
        weights=weights,
        spare=rng.integers(1, 3 if small else 6, (W, K2), dtype="i2"),
        handling=rng.integers(2, 5 if small else 13, (K, S), dtype="i2"),
        revenue=rng.uniform(16, 27, N),
        tariff=rng.uniform(2, 17, (K, N)),
        penalty=rng.uniform(3, 9, N),
        coach_cost=rng.uniform(5, 16, K2),
        train_cost=rng.uniform(11, 35, K3),
    )


def structure(d, a):
    o = a["origin"]
    t = a["end"]
    S = d["stations"]
    D = a["demand"]
    i, j = np.triu_indices(len(o), 1)
    crossed = ((o[i] < o[j]) & (o[j] < t[i]) & (t[i] < t[j])) | (
        (o[j] < o[i]) & (o[i] < t[j]) & (t[j] < t[i])
    )
    checks = dict(
        overlapping_non_nested_trips=bool(np.any(crossed)),
        intermediate_unloading=bool(np.any(t < S - 1)),
        prices_favor_different_trains=bool(len(np.unique(np.argmin(a["tariff"], axis=0))) > 1),
    )
    if len(D) > 3:
        base = d["k1"] * d["c1"] + a["spare"].sum(axis=1)
        checks.update(
            distinct_scenarios=bool(len(np.unique(D, axis=0)) == len(D)),
            no_upgrade_cannot_meet_demand=bool(np.all(base < D.sum(axis=1))),
            many_shared_configurations=(d["coaches"] + 1) ** d["k2"] * 2 ** d["k3"] > 1_000_000,
            handling_can_bind=bool(
                np.all(
                    [
                        np.any(D[:, (o == s) | (t == s)].sum(axis=1) > a["handling"][:, s].min())
                        for s in range(S)
                    ]
                )
            ),
        )
    return checks


PROBLEM = "P0195"
EXTENSION = False
SCOPE = "原论文两阶段高铁货运运力预留与整数分配"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "14", "--scenarios": "30002"}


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
