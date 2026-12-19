#!/usr/bin/env python3
"""P0173 · 电动公交接续充电与站点能源投资

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


LARGE_TRIPS = 122


def _draw(rng, small, medium=False):
    n, H, B = (3, 27, 2) if small else (26, 480, 4) if medium else (LARGE_TRIPS, 480, 4)
    start = np.array([1, 6, 12]) if small else np.sort(rng.integers(1, 330, n))
    finish = start + (rng.integers(2, 5, n) if small else rng.integers(9, 20, n))
    trip = rng.uniform(0.8, 1.6, n) if small else rng.uniform(10.0, 19.0, n)
    transfer = rng.integers(1, 3 if small else 9, (n, n))
    dead = transfer * rng.uniform(0.055 if small else 0.16, 0.12 if small else 0.32, (n, n))
    t = (np.arange(H) + 0.5) / H
    sun = 0.22 + 0.76 * np.maximum(0.0, np.sin(np.pi * (t + 0.12)))
    clouds = []
    for j in range(3):
        sky = np.interp(t, np.linspace(0,1,8), rng.uniform(.54,1.,8))
        clouds.append(np.roll(sun, int((j-1)*H*.11)) * sky)
    weather = np.stack(clouds)
    price = 0.78 + 0.30 * (t > 0.5) + 0.45 * (t > 0.72)
    loc = rng.integers(0, B - 1, n)
    cap = np.full(B, 345.0 if not small else 66.0)
    cap[-1] = 510.0 if not small else 100.0
    return dict(
        trips=n,
        minutes=H,
        sites=B,
        battery=6.5 if small else 95.0,
        bus_cost=1.7 if small else 14.0,
        bus_power=28.0 if small else 85.0,
        pv_unit_cost=0.011 if small else 0.045,
        bes_unit_cost=0.008 if small else 0.045,
        pv_max=38.0 if small else 370.0,
        bes_max=18.0 if small else 220.0,
        charge_eff=0.94,
        discharge_eff=0.93,
        pvf=1.0,
        model_scope="Integrated bus chaining, shared charger counts and charging schedules, PV/storage sizing, and weather-specific radial-grid operation.",
        paper_difference="The repaired source uses a one-minute grid, three equally likely irradiance conditions and day-end battery closure. Site indicators have no fixed price and can always be set to one; their bounds are projected exactly. Solar input represents a daylight operating window; all vehicles must restore depot SOC by its end.",
    ), dict(
        start=start,
        finish=finish,
        trip=trip,
        transfer=transfer,
        dead=dead,
        site=loc,
        outbound=rng.uniform(0.06, 0.15, n) if small else rng.uniform(0.5, 2.6, n),
        end_energy=rng.uniform(0.07, 0.19, n) if small else rng.uniform(0.5, 2.6, n),
        return_minutes=rng.integers(1, 3 if small else 7, n),
        charger_power=np.array([16.0, 30.0]) if small else np.array([42.0, 85.0]),
        charger_cost=np.array([0.25, 0.48]) if small else np.array([0.82, 1.74]),
        installed_cap=cap,
        grid_cap=cap + 55.0,
        pv=weather,
        price=price,
        load=rng.uniform(8, 20, (B, H)),
        resistance=rng.uniform(0.00010, 0.00016, B),
        reactance=rng.uniform(0.00007, 0.00012, B),
        qcap=rng.uniform(12, 19, B),
    )


def mapping(d, a):
    n, H = d["trips"], d["minutes"]
    start_time = a["finish"][:, None] + a["transfer"]
    i, j = np.nonzero(start_time <= a["start"][None, :])
    count = a["start"][j] - start_time[i, j]
    link = np.repeat(np.arange(len(i), dtype="i4"), count)
    t = (
        np.arange(len(link), dtype="i4")
        + np.repeat(start_time[i, j] - (np.cumsum(count) - count), count)
    ).astype("i4")
    endtime = a["finish"] + a["return_minutes"]
    count = H - endtime
    bus = np.repeat(np.arange(n, dtype="i4"), count)
    td = (
        np.arange(len(bus), dtype="i4") + np.repeat(endtime - (np.cumsum(count) - count), count)
    ).astype("i4")
    return i, j, link, t, bus, td


def structure(d, a):
    i, j, ext, _, bus, _ = mapping(d, a)
    # Every feasible connection minute has two variables and two rows.
    # Depot minutes contribute at least one of each per charger technology.
    minute_decisions = 2 * len(ext) + len(bus) * len(a["charger_power"])
    return dict(
        large_model_size=bool(d["trips"] < LARGE_TRIPS or minute_decisions > 1_000_000),
        full_minute_shared_plug_choices=bool(len(ext) > 0 and len(bus) > 0 and len(i) > 0),
        multiple_charger_technologies=bool(np.ptp(a["charger_power"]) > 0),
        distinct_weather_recourse=bool(np.all(a["pv"] > 0) and np.unique(a["pv"], axis=0).shape[0] == 3),
        real_time_tariff_and_irradiance=bool(np.ptp(a["price"]) > 0.2 and np.ptp(a["pv"][0]) > 0.1),
        network_limits_finite=bool(np.all(a["grid_cap"] > 0) and np.all(a["resistance"] > 0)),
    )


PROBLEM = "P0173"
EXTENSION = False
SCOPE = "Integrated bus chaining, shared charger counts and charging schedules, PV/storage sizing, and weather-specific radial-grid operation."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "6", "--weather-scenarios": "19233"}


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
