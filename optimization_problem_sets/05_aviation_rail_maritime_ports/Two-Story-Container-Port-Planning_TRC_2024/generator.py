#!/usr/bin/env python3
"""P0202 · 双层集装箱港的泊位岸桥与堆场安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, B, H, W = (3, 2, 8, 2) if smoke else (24, 5, 44, 16) if medium else (132, 12, 74, 128)
    slow = rng.integers(2, 4, n)
    fast = slow - 1
    h = np.column_stack((slow, fast))
    # The slow crane profile uses one crane on each floor. The faster one
    # allocates more and changes floor emphasis over the operation.
    one = np.zeros((n, 2, 3), dtype=int)
    two = np.zeros_like(one)
    for i in range(n):
        one[i, 0, : slow[i]] = two[i, 0, : slow[i]] = 1
        one[i, 1, : fast[i]] = rng.integers(2, 5, fast[i])
        two[i, 1, : fast[i]] = rng.integers(2, 4, fast[i])
    af = rng.integers(1, 3 if smoke else 13, n)
    bf = rng.integers(H // 2 + 1, H + 1, n) if not smoke else np.full(n, H - 1)
    release = np.maximum(af[None, :], af[None, :] + rng.integers(-2, 3 if smoke else 9, (W, n)))
    if smoke:
        release = np.array([af, af + 1])
    ae = af + rng.integers(0, 2 if smoke else 5, n)
    be = ae + slow - 1 + rng.integers(0, 2 if smoke else 9, n)
    z = 10
    loading = rng.integers(10, 37, (W, n))
    unloading = rng.integers(3, 33, (W, n))
    # Integer dedicated blocks may exceed a scenario requirement by <1.
    loading[0,0] = rng.integers(11,19)
    loading[1,0] = rng.integers(23,36)
    minimum = np.ceil(loading.min(axis=0)/z).astype(int)
    minimum[1::3] -= 1
    prob = rng.uniform(0.3, 1.6, W)
    prob /= sum(prob)
    yard = int(np.ceil(np.maximum(loading/z,minimum).sum(axis=1).max()))
    power = (
        rng.integers(5, 9, H) if smoke else rng.integers(7, 11, H) if medium else rng.integers(16, 24, H)
    )
    return dict(
        ships=n,
        berths=B,
        horizon=H,
        scenarios=W,
        block_size=z,
        yard=yard,
        crane_limit=8 if smoke else 10 if medium else 22,
        floor_gap=3 if smoke else 4 if medium else 5,
        dedicated=1.35,
        shared=0.94,
        loaded_dedicated=0.32,
        loaded_shared=0.71,
        unload=0.28,
        scope="Two-stage model with all legal starts and complete crane profiles; berth assignment stays fixed in every scenario. Shared yard blocks are continuous as specified in the frozen version.",
    ), dict(
        h=h,
        upper=one,
        lower=two,
        af=af,
        bf=bf,
        ae=ae,
        be=be,
        release=release,
        load=loading,
        unload=unloading,
        yard_min=minimum,
        prob=prob,
        cap=power,
        plan=rng.uniform(0.7, 1.8, n),
        delay=rng.uniform(1.1, 3.4, n),
    )


def structure(d, a):
    n = d["ships"]
    L = a["load"] / d["block_size"]
    return dict(
        excess_dedication=bool(np.any(a["yard_min"] > L)),
        shared_required=bool(np.any(a["yard_min"] < L)),
        many_independent_recoveries=bool(
            np.unique(a["release"], axis=0).shape[0] == d["scenarios"]
            and np.all(np.ptp(a["load"], axis=0) > 0)
            if d["scenarios"] > 4
            else np.unique(a["release"], axis=0).shape[0] >= 2
        ),
        shared_berth_conflicts=bool(
            n > d["berths"] and (a["release"].max(axis=1) < np.min(a["bf"])).all()
        ),
        multiple_crane_profiles=bool(
            (a["h"][:, 0] > a["h"][:, 1]).all()
            and np.max(a["upper"][:, 1]) > 1
            and np.max(a["lower"][:, 1]) > 1
        ),
        power_and_cranes_limit_overlap=bool(min(a["cap"]) < 2 * d["berths"] * np.max(a["upper"])),
        competing_yard_policies=bool(
            np.all((a["yard_min"][None, :] <= L + 1))
            and np.max(np.maximum(L, a["yard_min"]).sum(axis=1)) <= d["yard"]
        ),
        fractional_shared_space=bool(np.any(abs(L - np.rint(L)) > 0.01)),
        nonconstant_penalties=bool(np.ptp(a["delay"]) > 0 and np.ptp(a["plan"]) > 0),
    )


PROBLEM = "P0202"
EXTENSION = False
SCOPE = "Two-stage model with all legal starts and complete crane profiles; berth assignment stays fixed in every scenario. Shared yard blocks are continuous as specified in the frozen version."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "2", "--scenarios": "128000"}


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
