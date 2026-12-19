#!/usr/bin/env python3
"""P0034 · 氢能服务设施与电力供给协同安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False, *, test_sites=None):
    n = test_sites if test_sites is not None and small else (5 if small else 109 if medium else 1001)
    shape = (n, n - 1)
    idx = np.arange(n)[:, None]
    station = ((np.arange(1, n)[None, :] + idx + rng.integers(0, n, (n, 1))) % n).astype("i2")
    other = ((station + rng.integers(1, n, shape, dtype="i2")) % n).astype("i2")
    base = rng.integers(30, 66, shape, dtype="u1")
    short = base + rng.integers(1, 5, shape, dtype="u1")
    long = base + rng.integers(5, 20, shape, dtype="u1")
    d = dict(
        stations=n,
        producers=n,
        trips=n * (n - 1),
        model="Single-level MISOCP M1-M35",
        scope="Original investment, buyer-service risk, shortest-fuel-route response and DC grid planning. Each of n(n-1) ordered OD round trips has two physically distinct refuelling options and an outside option. All n by n producer-to-station flows are unrestricted.",
        physical_units="xi=tau=rho=1. Coverage target Gamma=1/6, distance threshold=(5/4)*base+1/8 (ties excluded), implemented as gamma=1/4 with d_ij=base+1/10. Outside length=3*base. DC susceptances are one.",
        geometry="Ordered destinations j=(i+k) mod n, k=1,...,n-1; k=0 is self. Two routes use their indexed individual refuelling sites. Station rows remain distinct across origins, trip weights, retail and shipping costs.",
        covariance="Sigma_i = n diag(diag_i) + factor_i factor_i^T. Every diagonal coefficient is strictly positive.",
        certificate="Exact rational q and integer openings determine all shortest paths and hydrogen demand. The witness assigns each positive station demand to one producer and supplies all renewable and import flows according to its DC angles. All feasible fractional shipments and all other DC angles are retained in the problem and in the global lower bound.",
    )
    mu = rng.integers(1, 7, (n, n), dtype="u1")
    delta = np.abs(idx - idx.T)
    delta = np.minimum(delta, n - delta)
    shipping = (
        2 + np.minimum(70, delta // max(1, n // 64)) + rng.integers(0, 24, (n, n), dtype="u1")
    ).astype("u1")
    a = dict(
        first=station,
        second=other,
        base=base,
        short=short,
        long=long,
        trip_weight=rng.integers(1, 6, shape, dtype="u1"),
        eta_first=rng.integers(1, 4, shape, dtype="u1"),
        eta_second=rng.integers(1, 4, shape, dtype="u1"),
        mu=mu,
        threshold=(mu.sum(1, dtype="i8") * rng.integers(35, 57, n) // 100).astype("i4"),
        diagonal=rng.integers(1, 5, (n, n), dtype="u1"),
        factor=rng.integers(-2, 3, (n, n), dtype="i1"),
        site_cost=rng.integers(3, 14, n, dtype="u1"),
        site_capacity=rng.integers(6 * n, 12 * n, n, dtype="i4"),
        plant_cost=rng.integers(2, 11, n, dtype="u1"),
        renew_cost=rng.integers(2, 7, n, dtype="u1"),
        import_cost=rng.integers(14, 34, n, dtype="u1"),
        renew_cap=rng.integers(n, 5 * n, n, dtype="i4"),
        line_cost=rng.integers(1, 5, n, dtype="u1"),
        shipping=shipping,
    )
    return d, a


S = 65536


def load(a, x):
    n = len(x)
    one = x[a["first"]]
    two = (~one) & x[a["second"]]
    available = one | two
    length = np.where(one, a["short"], np.where(two, a["long"], 0))
    # 8*length <= 10*base+1 is the true threshold; all coefficients are integral.
    off = available & (8 * length.astype("i4") <= 10 * a["base"].astype("i4") + 1)
    phi = np.column_stack((x, off))
    avg = (phi * a["mu"]).sum(1, dtype="i8")
    var = n * (phi * a["diagonal"]).sum(1, dtype="i8") + (phi * a["factor"]).sum(1, dtype="i8") ** 2
    gap = np.maximum(0, avg - a["threshold"]) * x
    numerator = gap**2
    den = np.maximum(1, var + numerator)
    low = S * numerator // den
    up = (S * numerator + den - 1) // den
    place = np.where(one, a["first"], a["second"])
    H = a["trip_weight"].astype("i4") * np.where(one, a["eta_first"], np.where(two, a["eta_second"], 0))

    def scatter(q):
        # All sums are nonnegative integers below 2^53 (n<=1001, N<=5, eta<=3).
        return np.bincount(place.ravel(), weights=(H * q[:, None]).ravel(), minlength=n).astype("i8")

    physical_lo = scatter(low)
    physical_hi = scatter(up)
    driven = (length.astype("i4") * a["trip_weight"]).sum(1, dtype="i8")
    outside = (a["base"].astype("i4") * a["trip_weight"]).sum(1, dtype="i8")
    slack = int(5 * (low @ driven) - (S - low) @ outside)
    if slack < 0 or np.any(physical_hi > S * a["site_capacity"].astype("i8") * x):
        return None
    return physical_lo, physical_hi, numerator, den, slack


def structure(d, a):
    n = d["stations"]
    available = np.ones(n, dtype=bool)
    all_open = load(a, available) is not None
    # Check a changed siting decision against the service and capacity rows.
    # Only feasibility is tested. No station policy is saved in the input.
    changed = False
    for station in range(min(n, 4)):
        available[station] = False
        changed = load(a, available) is not None
        available[station] = True
        if changed:
            break
    return dict(
        full_rank_covariance=bool(a["diagonal"].shape == (n, n) and np.all(a["diagonal"] > 0)),
        heterogeneous_risk_factors=bool(np.ptp(a["factor"]) > 0),
        origin_specific_thresholds=bool(
            np.all((a["threshold"] > 0) & (a["threshold"] < a["mu"].sum(1)))
        ),
        substitute_stations=bool(np.all(a["first"] != a["second"]) and np.all(a["short"] < a["long"])),
        serviceable_siting_alternatives=bool(all_open and changed),
        shipping_alternatives=bool(
            a["shipping"].shape == (n, n) and np.any(np.ptp(a["shipping"], axis=0) > 0)
        ),
        alternative_generation=bool(
            np.all(a["renew_cap"] > 0) and np.all(a["renew_cost"] < a["import_cost"])
        ),
    )


PROBLEM = "P0034"
EXTENSION = False
SCOPE = "Original investment, buyer-service risk, shortest-fuel-route response and DC grid planning. Each of n(n-1) ordered OD round trips has two physically distinct refuelling options and an outside option. All n by n producer-to-station flows are unrestricted."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "5003"}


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
