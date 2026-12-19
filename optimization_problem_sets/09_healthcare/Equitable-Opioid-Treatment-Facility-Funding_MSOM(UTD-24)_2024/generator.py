#!/usr/bin/env python3
"""P0053 · 阿片类药物治疗设施布局与分期预算

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    C, T, N = (4, 6, 8) if small else (64, 52, 104) if medium else (1600, 651, 2510)
    facilities = rng.choice([1, 2], size=C, p=[0.76, 0.24]).astype("int32")
    pop = rng.uniform(0.4, 2.1, C)
    sv = rng.uniform(0.05, 0.98, C)
    pres = rng.uniform(0.1, 1.4, C)
    week = np.arange(T)[:, None]
    phase = rng.uniform(0, 6.2, C)
    low = (
        facilities[None, :]
        + rng.uniform(0.04, 0.32, (T, C))
        + 0.08 * (1 + np.sin(2 * np.pi * week / 52 + phase))
    )
    high = low + rng.uniform(1.4, 4.3, (T, C)) * (0.72 + 0.46 * pop)
    total = low.sum(1) + rng.uniform(0.28, 0.45, T) * (high - low).sum(1)
    rates = np.array([0.028, 0.063, 0.076, 0.030, 0.025, 0.045, 0.011, 0.026, 0.007])
    init = np.array([890.0, 45.0, 21.0, 92.0, 38.0, 2.0]) * C
    return dict(
        counties=C,
        periods=T,
        cap=N,
        delta=1 / 13,
        mat=1.25,
        rmin=1.0,
        drop=0.57,
        lambda_D=2.2,
        lambda_A=0.60 if small else 0.17,
        lambda_pr=0.045 if small else 0.32,
        lambda_SVI=0.035 if small else 0.26,
        lambda_Pop=0.017,
        lambda_inf=12.0,
        scope="Practical MILP relaxation (27)-(29) with six initial conditions. A week is 1/13 quarter; appropriations and MAT expenditures use quarterly-equivalent rates at each weekly decision. Original cost terms are summed over decision dates.",
        paper_difference="Synthetic administrative catchments sharing one appropriation each date. A binary place-value representation encodes the original integer facility count and reciprocal exactly. All four original McCormick funding inequalities are preserved.",
    ), dict(
        n=facilities,
        pop=pop,
        svi=sv,
        prescription=pres,
        low=low,
        high=high,
        budget=total,
        rates=rates,
        initial=init,
    )


def structure(d, a):
    return dict(
        independent_county_funding_profiles=len(np.unique(a["high"][:4].T, axis=0)) == d["counties"],
        independent_county_costs=len(np.unique(a["pop"])) == d["counties"],
        common_budget_scarce=bool(
            np.all(a["budget"] < a["high"].sum(1)) and np.all(a["budget"] > a["low"].sum(1))
        ),
        cuts_link_periods=bool(np.all(a["high"][:-1] - a["low"][1:] > d["drop"])),
        facility_expansion_permitted=bool(np.all(a["n"] < d["cap"])),
        valid_physical_initial_state=bool(
            np.all(a["initial"] > 0) and np.all(a["rates"] > 0) and d["delta"] > 0
        ),
        no_daily_contract_allocation=not any(
            k in a for k in ("payment", "schedule", "distribution", "basis", "start")
        ),
    )


PROBLEM = "P0053"
EXTENSION = False
SCOPE = "Practical MILP relaxation (27)-(29) with six initial conditions. A week is 1/13 quarter; appropriations and MAT expenditures use quarterly-equivalent rates at each weekly decision. Original cost terms are summed over decision dates."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--provider-payments": None, "--size": "27"}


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
