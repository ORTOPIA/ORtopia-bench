#!/usr/bin/env python3
"""P0169 · 电力企业的发电、远期交易与利润安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    T, J, m = (3, 6, 4) if small else (30, 16, 24) if medium else (120, 48, 96)
    trade, delivery = np.triu_indices(T)
    N = len(trade)
    peak = np.arange(J) % 2
    hours = np.array([16.0, 8.0])
    kind = np.arange(m) % 3
    capacity = rng.uniform(15, 45, m)
    minimum = capacity * rng.uniform(0.16, 0.52, m)
    C = capacity.sum()
    # Volatile peak days and locally different forward premiums create
    # an actual conflict between profitable positions and per-day risk.
    spot = rng.uniform(28, 49, (T, J)) + 9 * (peak == 0)
    demand = C * rng.uniform(0.74, 0.95, (T, J)) * (1 + 0.13 * (peak == 0))
    high = rng.integers(0, J // 2, T)
    spot[np.arange(T), 2 * high] += rng.uniform(71, 110, T)
    demand[np.arange(T), 2 * high] *= 1.17
    gasprice = rng.uniform(23, 32, T)
    coalprice = rng.uniform(17, 24, T)
    nucprice = rng.uniform(10, 14, T)
    slope = rng.uniform(12.0, 34.0, m)
    intercept = rng.uniform(0.1, 1.3, m)
    pp = np.stack(
        [
            spot[
                delivery,
                :,
            ][
                ..., e::2
            ].mean(axis=1)
            for e in range(2)
        ],
        axis=1,
    ) + rng.uniform(-19, 20, (N, 2))
    pg = gasprice[delivery] * rng.uniform(0.85, 1.16, N)
    raw = rng.uniform(0.11, 0.20, (T, 2)) * C
    holdings = np.stack((raw * rng.uniform(0.97, 1.04, (T, 2)), raw), axis=2)
    tradelimit = rng.uniform(0.08, 0.27, (N, 2, 2)) * C
    holdlimit = holdings[delivery] + rng.uniform(0.19, 0.52, (N, 2, 2)) * C
    available = rng.random((T, J, m)) > 0.07
    forced = rng.random((T, J, m)) > 0.025
    # Two reserve units are contractually available; whether and when to
    # commit either of them remains a decision, subject to minimum durations.
    available[:, :, [0, 2]] = True
    forced[:, :, [0, 2]] = True
    initially = rng.integers(0, 2, (T, m), dtype="i4")
    minup = rng.integers(2, 5, m)
    mindown = rng.integers(2, 5, m)
    return dict(
        periods=T,
        segments=J,
        units=m,
        regulated=53.0,
        liquidity=0.50,
        loss_limit=float(145 * C),
        model_scope="Original deterministic single-scenario integrated electricity/gas forwards and physical generation (1)-(24), including period profit and daily loss tests.",
        paper_difference="Commercial and physical choices are both free. Signed spot, fuel totals and intermediate gas inventories are recovered algebraically without loss: gas forwards are purchases only and the paper imposes no intermediate gas holding cap. Affine fuel intercepts apply even when units are off. Each delivery period retains its supplied independent initial unit states.",
    ), dict(
        peak=peak,
        hours=hours,
        spot=spot,
        demand=demand,
        kind=kind,
        capacity=capacity,
        minimum=minimum,
        pp=pp,
        pg=pg,
        coalprice=coalprice,
        nucprice=nucprice,
        slope=slope,
        intercept=intercept,
        holdings=holdings,
        tradelimit=tradelimit,
        holdlimit=holdlimit,
        gasinitial=np.zeros(T),
        available=available,
        forced=forced,
        initially=initially,
        minup=minup,
        mindown=mindown,
        required=C * J * rng.uniform(-6.0, 10.0, T),
    )


def _dispatch_feasible(d, a):
    """Conservatively reject draws lacking a constructive daily-risk certificate.

    A schedule is only tested in memory. No choices or objective values are
    persisted, fixed in the model, or offered to a solver as a starting point.
    All commitments and trades remain free in the published instance.
    """
    T, J, m = d["periods"], d["segments"], d["units"]
    # Only start units that can stay online through the minimum run time.
    actual = a["available"] & a["forced"]
    on = np.zeros_like(actual)
    prev = a["initially"].astype(bool)
    remaining = np.zeros((T, m), dtype="i4")
    for j in range(J):
        workable = actual[:, j].copy()
        for k in range(1, min(int(a["minup"].max()), J - j)):
            workable &= (a["minup"] <= k) | actual[:, j + k]
        now = actual[:, j] & (prev | ((remaining == 0) & workable))
        remaining = np.where(prev & ~now, a["mindown"] - 1, np.maximum(remaining - 1, 0))
        on[:, j] = now
        prev = now
    # Gas purchases have no volume cap and are averaged over each period.
    trade, delivery = np.triu_indices(T)
    gas_price = np.full(T, np.inf)
    np.minimum.at(gas_price, delivery, a["pg"])
    price = np.stack([gas_price, a["coalprice"], a["nucprice"]], axis=1)[:, a["kind"]]
    spot = a["spot"]
    hours = a["hours"][a["peak"]]
    gain = spot[:, :, None] * hours[None, :, None] - (price * a["slope"])[:, None, :]
    generation = on * np.where(gain > 0, a["capacity"], a["minimum"])
    fuel = (a["intercept"] + generation * a["slope"]) * price[:, None, :]
    gas = a["kind"] == 0
    fuel[:, :, gas] = fuel[:, :, gas].mean(axis=1, keepdims=True)
    net = a["holdings"][:, :, 0] - a["holdings"][:, :, 1]
    spot_trade = a["demand"] - generation.sum(axis=2) - net[:, a["peak"]]
    base = (
        ((a["demand"] * d["regulated"] - spot_trade * spot) * hours - fuel.sum(axis=2))
        .reshape(T, J // 2, 2)
        .sum(axis=2)
    )

    def fits(p):
        return (p.min(axis=1) >= -d["loss_limit"] + 1e-7) & (p.sum(axis=1) >= a["required"] + 1e-7)

    ok = fits(base)
    if np.all(ok):
        return True
    # A conservative individual buy cap also meets aggregate liquidity,
    # since these hedges never reduce the long position. Each delivery can
    # independently choose one price threshold, peak only, both, or no buys.
    allowance = a["holdlimit"][:, :, 0] - a["holdings"][delivery, :, 0]
    # Remaining holding limit after each possible first purchase
    mark = np.full((T, T, 2), np.inf)
    mark[trade, delivery] = allowance
    allowance = np.minimum.accumulate(mark[::-1], axis=0)[::-1][trade, delivery]
    cap = np.minimum(a["tradelimit"][:, :, 0], d["liquidity"] * a["holdings"][delivery, :, 0])
    floor = np.full((T, 2), np.inf)
    np.minimum.at(floor, delivery, a["pp"])
    for premium in (0, 8, 20, 50):
        left = np.zeros((T, 2))
        paid = left.copy()
        for t in range(T):
            k = t * T - t * (t - 1) // 2
            sl = slice(k, k + T - t)
            buy = np.minimum(cap[sl], np.maximum(0, allowance[sl] - left[t:]))
            buy[a["pp"][sl] > floor[t:] + premium] = 0
            paid[t:] += buy * a["pp"][sl]
            left[t:] += buy
        hedge_gain = (spot.reshape(T, -1, 2) * left[:, None, :] - paid[:, None, :]) * a["hours"]
        ok |= fits(base + hedge_gain[:, :, 0]) | fits(base + hedge_gain.sum(axis=2))
        if np.all(ok):
            return True
    return False


def structure(d, a):
    T, J = d["periods"], d["segments"]
    s, t = np.triu_indices(T)
    mean = np.column_stack([a["spot"][:, e::2].mean(axis=1) for e in (0, 1)])
    markup = a["pp"] - mean[t]
    return dict(
        physical_and_financial_feasibility=_dispatch_feasible(d, a),
        two_sided_contract_opportunities=bool(
            markup.min() < 0 < markup.max() and a["holdings"].min() > 0
        ),
        intra_period_price_shocks=bool(np.max(np.ptp(a["spot"], axis=1)) > 35),
        independent_physical_commitments=bool(
            np.all(a["minimum"] > 0) and np.max(a["minup"]) > 1 and np.max(a["mindown"]) > 1
        ),
        three_fuel_technologies=bool(len(np.unique(a["kind"])) == 3),
        real_forward_liquidity=bool(0 < d["liquidity"] < 1),
        changing_physical_availability=bool(np.any(~(a["available"] & a["forced"]))),
    )


PROBLEM = "P0169"
EXTENSION = False
SCOPE = "Original deterministic single-scenario integrated electricity/gas forwards and physical generation (1)-(24), including period profit and daily loss tests."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "45001", "--periods": "4"}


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
