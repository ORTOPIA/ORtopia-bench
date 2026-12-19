#!/usr/bin/env python3
"""P0035 · 车辆电池提供可靠调频服务的充放电安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n = 8 if small else 288 if medium else 1013
    hour = np.arange(n) / 12
    drive = rng.uniform(0.3, 1.3, n) + 3.6 * (np.sin(2 * np.pi * hour / 12) > 0.48)
    buy = (0.23 + 0.12 * np.sin(2 * np.pi * (hour - 7) / 24) + rng.uniform(-0.07, 0.07, n)) / 12
    premium = rng.uniform(0.09, 0.46, n) / 12
    return dict(
        model_scope="原论文单电池有限窗口鲁棒线性规划",
        dt=1 / 12,
        state_window=3 if small else 17,
        terminal_window=4 if small else 23,
        state_budget_steps=1.45 if small else 4.35,
        terminal_budget_steps=1.7 if small else 6.25,
        eta_charge=0.91,
        eta_discharge=0.87,
        lower=12.0,
        upper=64.0,
        initial_lo=31.0,
        initial_hi=36.0,
        terminal_target=43.0,
        terminal_under=1.2,
        terminal_over=0.65,
        paper_difference="保留单车、连续电量轨迹及原式(27)至(35)。调频事件使用有重叠的有限滚动窗口，状态与终端的不确定预算都能覆盖多个时段。电价、调频补偿、充放电上限及行驶耗能按五分钟合成。",
    ), dict(
        draw=drive,
        buy=buy,
        premium=premium,
        charge=rng.uniform(8, 14, n),
        discharge=rng.uniform(5, 12, n),
    )


def structure(d, a):
    n = len(a["draw"])
    w = d["state_window"]
    g = d["state_budget_steps"]
    # A unit reserve profile can activate one full interval at the beginning
    # of each of these disjoint windows. Depositing all uncertainty in one
    # period cannot certify this feasible activation pattern.
    pattern = np.zeros(n)
    pattern[::w] = 1
    checks = dict(
        multiple_disjoint_activations=bool(
            pattern.sum() > g and np.convolve(pattern, np.ones(w), "full").max() <= g
        ),
        overlapping_state_and_terminal_windows=bool(
            1 < g < w < n and 1 < d["terminal_budget_steps"] < d["terminal_window"] < n
        ),
        nonproportional_bid_prices=bool(np.ptp(a["buy"] / a["premium"]) > 0.02),
        feasible_baseline=bool(np.all(a["charge"] > a["draw"] / d["eta_charge"])),
        all_power_caps_vary=bool(np.ptp(a["charge"]) > 0.1 and np.ptp(a["discharge"]) > 0.1),
    )
    if n > 8:
        up = a["charge"]
        down = a["discharge"]
        ep = d["eta_charge"]
        em = d["eta_discharge"]
        bases = np.array([-down, up, (up - down) / 2])
        reserves = np.array([up * 0, up * 0, (up + down) / 2])
        best = np.argmin(bases * a["buy"] - reserves * a["premium"], axis=0)
        period = np.arange(n)
        b = bases[best, period]
        r = reserves[best, period]
        m = np.maximum(ep * r, r / em - (1 / em - ep) * b)
        net = np.cumsum(d["dt"] * (ep * b - a["draw"]))
        fraction = g / w
        checks["price_only_schedule_violates_battery"] = bool(
            np.any(d["initial_lo"] + net - d["dt"] * fraction * np.cumsum(m) < d["lower"])
            or np.any(d["initial_hi"] + net + d["dt"] * fraction * ep * np.cumsum(r) > d["upper"])
        )
    return checks


PROBLEM = "P0035"
EXTENSION = False
SCOPE = "原论文单电池有限窗口鲁棒线性规划"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--periods": "500003", "--bid-calendar": None}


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
