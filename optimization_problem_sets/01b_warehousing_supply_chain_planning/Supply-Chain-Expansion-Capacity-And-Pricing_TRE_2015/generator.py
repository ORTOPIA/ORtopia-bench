#!/usr/bin/env python3
"""P0184 · 多周期供应链的设施、产能、定价与资金安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    P, W, C, M, O, E, L, T, N = (
        (2, 2, 4, 2, 2, 2, 2, 2, 2)
        if small
        else (10, 12, 60, 3, 2, 3, 4, 7, 6) if medium else (10, 12, 2200, 3, 2, 3, 4, 7, 6)
    )
    f = T * N
    pos = rng.uniform(0, 1, (P + W + C, 2))
    factory = pos[:P]
    ware = pos[P : P + W]
    client = pos[P + W :]
    unit = rng.uniform(13.0, 30.0, M)
    price = np.sort(rng.uniform(0.84, 1.47, (f, M, L)), axis=2) * unit[None, :, None]
    base = rng.uniform(2.7, 17.0, (C, M))
    elastic = rng.uniform(0.65, 2.8, (C, M))
    season = rng.uniform(0.66, 1.39, (f, C, M))
    demand = (
        season[:, :, :, None]
        * base[None, :, :, None]
        * (price[:, None, :, :] / unit[None, None, :, None]) ** (-elastic[None, :, :, None])
    )

    def shipping(x, y):
        distance = np.linalg.norm(x[:, None, :] - y[None, :, :], axis=2)
        return (0.4 + distance[:, :, None] * rng.uniform(2.0, 7.0, M)) * rng.uniform(
            0.85, 1.2, (len(x), len(y), M)
        )

    # Carry inventory over distinct seasonal cycles. All gates and capacities
    # are independently priced and tied to the same multi-year finance account.
    load = np.mean(demand[:, :, :, L // 2], axis=0).sum()
    plants = load / P
    wh = load / W
    K = rng.uniform(0.68, 1.28, (P, E, O)) * (np.arange(E)[None, :, None] + 1) * plants * 0.39
    c_F = rng.uniform(0.75, 1.20, M)
    c_SW = rng.uniform(0.65, 1.15, M)
    c_OW = rng.uniform(0.65, 1.3, M)
    x0 = np.zeros(P, dtype="int8")
    y0 = np.zeros(W, dtype="int8")
    x0[0] = 1
    y0[: max(1, W // 4)] = 1
    H0 = rng.uniform(0.002, 0.009, (W, M)) * wh * y0[:, None]
    opening_p = rng.uniform(0.55, 1.05, (T, P)) * plants * 6.0
    opening_w = rng.uniform(0.45, 0.86, (T, W)) * wh * 3.0
    invest = rng.uniform(0.6, 1.25, (T, P, E, O)) * K[None, :, :, :] * 2.5
    budget = rng.uniform(0.16, 0.33, T) * (
        opening_p[0].sum() + opening_w[0].sum() + invest[0, :, -1].sum()
    )
    budget[0] *= 1.65
    if small:
        budget[0] = opening_w[0, 1] + invest[0, 0, 0].sum() + 1.0
    desc = dict(
        plants=P,
        warehouses=W,
        customers=C,
        products=M,
        processes=O,
        options=E,
        prices=L,
        years=T,
        subperiods=N,
        scope="Full paper equations (1)-(22), products share manufacturing and warehouses, common price per product and subperiod, cash rolls across years.",
        paper_difference="Synthetic independently located customers with heterogeneous elasticities, seasonal demand and destination-specific unit freight. Each arc in the three published arc families is present.",
    )
    return desc, dict(
        positions=pos,
        PR=price,
        Dem=demand,
        MC=rng.uniform(0.65, 2.5, (P, O, M)),
        HC=rng.uniform(0.09, 0.53, (W, M)),
        SC=rng.uniform(1.0, 7.0, (C, M)),
        TC_pw=shipping(factory, ware),
        TC_ww=shipping(ware, ware),
        TC_wc=shipping(ware, client),
        f_pw=rng.uniform(1.5, 6, (P, W)),
        f_ww=rng.uniform(1.5, 6, (W, W)),
        CO_plant=opening_p,
        CO_wh=opening_w,
        CU_plant=rng.uniform(0.005, 0.025, (T, P)) * plants,
        CU_wh=rng.uniform(0.01, 0.03, (T, W)) * wh,
        CA=invest,
        CC=rng.uniform(0.01, 0.055, (T, P, E, O)) * K[None, :, :, :],
        K=K,
        SW=rng.uniform(0.65, 1.05, W) * wh,
        OW=rng.uniform(0.74, 1.22, W) * wh,
        UF_p=rng.uniform(0.33, 0.85, P) * wh,
        UF_w=rng.uniform(0.45, 1.15, W) * float(np.median(demand[:, :, :, L // 2].sum(2))),
        c_F=c_F,
        c_SW=c_SW,
        c_OW=c_OW,
        c_M=rng.uniform(0.68, 1.24, (O, M)),
        c_Cap=rng.uniform(0.79, 1.18, O),
        Umax=rng.uniform(0.86, 1.14, (P, O)),
        Capmax=rng.uniform(1.9, 3.3, P) * plants,
        IR=rng.uniform(1.005, 1.04, T + 1),
        B=budget,
        X0=x0,
        Y0=y0,
        H0=H0,
    )


def structure(d, a):
    c = d["customers"]
    price = a["PR"]
    demand = a["Dem"]
    curves = demand[0, :, 0, :] / demand[0, :, 0, :1]
    return dict(
        all_customer_locations_distinct=len(np.unique(a["positions"], axis=0)) == len(a["positions"]),
        all_customer_price_responses_distinct=len(np.unique(curves, axis=0)) == c,
        all_freight_profiles_distinct=len(
            np.unique(a["TC_wc"].transpose(1, 0, 2).reshape(c, -1), axis=0)
        )
        == c,
        multiple_price_choices=bool(
            np.all(np.diff(price, axis=2) > 0) and np.all(np.diff(demand, axis=3) < 0)
        ),
        interyear_stock_and_budget=d["years"] >= 2
        and d["subperiods"] >= 2
        and bool(np.any(a["H0"] > 0))
        and bool(np.all(a["IR"] > 1)),
        opening_candidates=bool(np.any(a["X0"] == 0) and np.any(a["Y0"] == 0)),
        investment_is_scarce=bool(
            a["B"][0] < a["CA"][0, :, -1].sum() + a["CO_plant"][0].sum() + a["CO_wh"][0].sum()
        ),
        shared_product_capacity=d["products"] >= 2 and bool(np.all(a["c_M"] > 0)),
        no_district_or_initial_plan=not any(
            k in a for k in ("district", "market_assembly", "basis", "schedule", "start")
        ),
    )


PROBLEM = "P0184"
EXTENSION = False
SCOPE = "Full paper equations (1)-(22), products share manufacturing and warehouses, common price per product and subperiod, cash rolls across years."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--stores-per-district": "284", "--exact-out": None}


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
