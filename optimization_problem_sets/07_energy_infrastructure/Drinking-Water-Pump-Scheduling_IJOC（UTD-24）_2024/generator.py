#!/usr/bin/env python3
"""P0208 · 采用参考点校核的水泵与配水运行安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    nr, nc, T = (2, 2, 3) if smoke else (6, 8, 24) if medium else (14, 17, 96)
    j = nr * nc
    grid = np.arange(j).reshape(nr, nc)
    hor = np.column_stack((grid[:, :-1].ravel(), grid[:, 1:].ravel()))
    vert = np.column_stack((grid[:-1].ravel(), grid[1:].ravel()))
    if smoke:
        stations = [(0, 0)]
        tank_sites = np.array([3])
        gates = np.array([[0, 3]])
    elif medium:
        stations = [(i, k) for i in (1, 4) for k in (1, 5)]
        tank_sites = grid[[0, 5], [4, 2]]
        gates = np.array([[int(grid[i, k]), int(grid[i + 1, k + 1])] for i in (0, 4) for k in (1, 5)])
    else:
        stations = [(i, k) for i in (1, 5, 9, 12) for k in (1, 6, 11, 15)]
        tank_sites = grid[np.array([0, 3, 6, 8, 10, 13]), np.array([9, 2, 14, 6, 1, 12])]
        gates = np.array(
            [
                [int(grid[i, k]), int(grid[i + 1, k + 1])]
                for i in range(0, nr - 1, 4)
                for k in range(1, nc - 1, 4)
            ]
        )
    R = len(stations)
    K = len(tank_sites)
    source = np.arange(j, j + R)
    tank = np.arange(j + R, j + R + K)
    pumps = np.array(
        [(source[s], grid[i, k + turn]) for s, (i, k) in enumerate(stations) for turn in (0, 1)]
    )
    pipes = np.vstack((hor, vert, np.column_stack((tank_sites, tank))))
    E = len(pipes)
    P = len(pumps)
    # Resistance, customer demand, storage and pump curves are sampled before
    # hydraulic simulation. All distribution junctions have cycles or tank ties.
    time = np.arange(T)
    phase = rng.uniform(0, 2 * np.pi, j)
    volume = rng.uniform(0.88, 1.8, j)
    demand = (
        volume[:, None]
        * (
            1
            + 0.40 * np.sin(2 * np.pi * time / 24 + phase[:, None])
            + 0.11 * np.cos(2 * np.pi * time / 12 + phase[:, None])
        )
        * rng.uniform(0.91, 1.09, (j, T))
    )
    high = np.where((time % 24 >= 7) & (time % 24 <= 20), 1.7, 0.69)
    tariff = np.maximum(0.12, high + 0.16 * np.sin(time * 0.4))[None, :] * rng.uniform(0.7, 1.28, (P, 1))
    length = rng.uniform(0.32, 1.35, E)
    resistance = rng.uniform(0.026, 0.093, E) / length
    Rhead = (
        65.0
        + rng.uniform(-0.55, 0.55, (R, 1))
        + 0.18 * np.sin(np.arange(T + 1) * 0.18 + rng.uniform(0, 5, (R, 1)))
    )
    intercept = rng.uniform(34.7, 35.6, P)
    curve = rng.uniform(0.035, 0.055, P)
    if smoke:
        curve = rng.uniform(0.65, 1.0, P)
    onlow = np.full(P, 0.10)
    onmax = np.sqrt((intercept - 0.40) / curve)
    cap = rng.uniform(28.0, 41.0, E)
    area = rng.uniform(320.0, 515.0, K)
    initial = rng.uniform(87.1, 88.3, K)
    bottom = np.full(K, 75.0)
    N = j + R + K
    lo = np.r_[rng.uniform(82.8, 85.0, j), np.full(R, 60.0), np.full(K, 83.0)]
    hi = np.r_[np.full(j, 105.0), np.full(R, 70.0), np.full(K, 100.4)]
    return dict(
        junctions=j,
        reservoirs=R,
        tanks=K,
        periods=T,
        alpha=1.852,
        tau_on=2,
        tau_off=1,
        model_scope="论文的流向混合整数分段线性水力松弛 MILP-PW",
        paper_difference="保留论文泵曲线与管损的切线和弦线包络、流向、相邻分段、阀门、时变费率、水池末期恢复及泵的连续启停限制。结果针对 MILP-PW 松弛；另回放候选的原始非线性水力残差。",
    ), dict(
        grid=grid,
        pipes=pipes.astype("i4"),
        pumps=pumps.astype("i4"),
        valves=gates.astype("i4"),
        length=length,
        resistance=resistance,
        demand=demand.round(7),
        reservoir_heads=Rhead.round(7),
        bottom=bottom,
        area=area,
        initial_head=initial,
        low_head=lo,
        high_head=hi,
        pipe_max=cap,
        valve_max=rng.uniform(15, 28, len(gates)),
        min_flow=onlow,
        max_flow=onmax,
        intercept=intercept,
        curve=curve,
        tariff=tariff.round(7),
        fixed_cost=(tariff * rng.uniform(0.85, 2.7, (P, 1))).round(7),
        max_starts=np.full(P, max(2, T // 8)),
        pipe_fractions=(
            np.array([0, 0.22, 0.53, 1.0])
            if smoke
            else np.array([0.0, 0.055, 0.14, 0.29, 0.49, 0.72, 1.0])
        ),
        pump_fractions=(
            np.array([0, 0.3, 0.65, 1.0]) if smoke else np.array([0.0, 0.1, 0.24, 0.41, 0.62, 0.82, 1.0])
        ),
    )


def structure(d, a):
    j = d["junctions"]
    edges = a["pipes"]
    pair = a["pumps"]
    T = d["periods"]
    network = edges[np.all(edges < j, axis=1)]
    return dict(
        independent_distribution_cycles=len(network) - j + 1 >= 1,
        multiple_pumping_choices=bool(
            np.all(np.unique(pair[:, 0], return_counts=True)[1] >= 2) and len(np.unique(pair[:, 1])) >= 2
        ),
        heterogeneous_cyclic_demands=bool(
            np.ptp(a["demand"].sum(axis=0)) > 0.1 and np.ptp(a["demand"]) > 0.2
        ),
        tank_couples_all_periods=T >= 3 and len(a["area"]) > 0,
        controllable_mesh_bypass=len(a["valves"]) > 0,
        nonidentical_pump_curves=bool(np.ptp(a["intercept"]) > 0 and np.ptp(a["curve"]) > 0),
        actual_partition_segments=bool(len(a["pipe_fractions"]) >= 4 and len(a["pump_fractions"]) >= 4),
        varying_pump_energy_price=bool(np.ptp(a["tariff"]) > 0.1),
    )


PROBLEM = "P0208"
EXTENSION = False
SCOPE = "论文的流向混合整数分段线性水力松弛 MILP-PW"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "10419", "--dual-feed": None}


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
