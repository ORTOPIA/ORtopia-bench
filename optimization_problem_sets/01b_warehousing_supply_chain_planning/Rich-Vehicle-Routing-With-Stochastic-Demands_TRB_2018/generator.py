#!/usr/bin/env python3
"""P0497 · 随机废物产生量下的清运库存路径问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, t, k, d = (2, 3, 2, 2) if smoke else (30, 4, 4, 3) if medium else (184, 5, 8, 3)
    copies = 2
    physical = n + d + k
    xy = rng.integers(0, 28, (physical, 2))
    height = rng.integers(0, 8, physical)
    v = np.abs(xy[:, None, :] - xy[None, :, :]).sum(axis=2) + np.maximum(
        0, height[None, :] - height[:, None]
    )
    dist = np.where(np.eye(physical, dtype=bool), 0, 1 + v).astype(np.int16)
    means = rng.integers(3, 6, (n, t))
    w = rng.integers(14, 20, n)
    ini = rng.integers(6, 10, n)
    capacity = rng.integers(50, 81, k) if not smoke else np.array([18, 23])
    q = np.array([n + j for j in range(d) for _ in range(copies)])
    service = rng.integers(4, 10, n + d)
    windows = np.zeros((n + d, 2), int)
    windows[:, 0] = rng.integers(0, 90, n + d)
    windows[:, 1] = rng.integers(400, 510, n + d)
    shifts = rng.integers(420, 495, (k, t))
    a = dict(
        mean=means,
        capacity=w,
        initial=ini,
        levels=np.stack([w-j for j in range(9, -1, -1)],axis=1),
        error_ticks=np.array([-2,-1,0,1,2]),
        error_weight=(lambda v: np.column_stack((v[:,0],v[:,1],v[:,2],v[:,1],v[:,0])))(rng.integers(1,8,(n,3))),
        vehicle_capacity=capacity,
        distance=dist,
        dump_physical=q,
        window=windows,
        service=service,
        shift=shifts,
        travel_factor=rng.integers(6, 13, (k, t)),
        fixed=rng.integers(8, 25, k),
        distance_rate=rng.integers(2, 5, k),
        duration_rate=rng.integers(1, 4, k),
        overflow=rng.integers(16, 73, n),
        emergency=rng.integers(25, 91, n),
        accessible=np.ones((k, n), bool),
        minimum_visits=rng.integers(1, min(t, 2) + 1, n),
    )
    if not smoke:
        # Each restricted bin has a physical truck incompatibility, leaving
        # other alternatives in the heterogeneous fleet.
        restricted = rng.choice(n, n // 3, replace=False)
        a["accessible"][rng.integers(0, k, len(restricted)), restricted] = False
    m = dict(
        bins=n,
        periods=t,
        trucks=k,
        disposals=d,
        replicas_per_disposal=copies,
        route_failure_multiplier=0.75,
        model_scope="多期废物收运库存路径 WCIRP，式(54)的运输、溢出紧急收运及分段行程超载风险联合优化",
        paper_difference="各桶取独立五点中心误差，逐行归一化 error_weight。设固定车辆跨日返回本车基地，终期无常规收运，仓库取货量为零；维护容量离散目标、按期自由访问、车辆异质性、多个异质处置点及同日重复卸载。每条路线依正时间/流守恒从单一起点至终点。各点往返最近处置点的平均行驶费用按车辆和日期计入 C_S。",
    )
    return m, a


def structure(d, a):
    return dict(
        multiple_days_fleet_and_distinct_dumps=d["periods"] >= 3
        and d["trucks"] >= 2
        and d["disposals"] >= 2,
        alternative_fill_levels=bool(np.all(a["levels"][:, 0] < a["levels"][:, 1])),
        staggered_windows_and_heterogeneous_costs=bool(
            np.ptp(a["window"][:, 0]) > 0 and np.ptp(a["service"]) > 0
        ),
        positive_day_and_route_risks=bool(
            a["mean"].min() > 2 and d["route_failure_multiplier"] > 0 and a["overflow"].min() > 0
        ),
        overnight_inventory_and_multiple_unloads=d["replicas_per_disposal"] >= 2
        and bool(np.all(a["initial"] > 0)),
    )


PROBLEM = "P0497"
EXTENSION = False
SCOPE = "多期废物收运库存路径 WCIRP，式(54)的运输、溢出紧急收运及分段行程超载风险联合优化"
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
