#!/usr/bin/env python3
"""P0493 · 考虑交通与环境成本的快充设施选址

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import special
import numpy as np


def _draw(rng, smoke, medium=False):
    n, profiles = (8, 12) if smoke else (4000, 96) if medium else (1_003_200, 384)
    # A connected road corridor with local cross-corridors. Directions are
    # private OD access/egress roads; each edge has two competing physical sites.
    left = np.arange(n - 1, dtype=np.int32)
    right = left + 1
    chords = []
    for offset in range(0, n, 20):
        v = np.arange(offset, min(offset + 20, n))
        rng.shuffle(v)
        pairs = v[: 2 * (len(v) // 2)].reshape(-1, 2)
        pairs = np.sort(pairs, axis=1)
        chords.append(pairs[np.diff(pairs, axis=1).ravel() > 1])
    pair = np.concatenate(chords)
    left = np.r_[left, pair[:, 0]].astype(np.int32)
    right = np.r_[right, pair[:, 1]].astype(np.int32)
    # The discrete road engineering classes describe lengths, free speeds and
    # capacities. The site topology, construction and operating costs are local.
    pc = rng.integers(profiles, size=len(left), dtype=np.int16)
    ev = rng.integers(1, 5, profiles)
    gas = rng.integers(1, 5, profiles)
    fr = rng.integers(3, 7, (profiles, 2, 2))
    cap = rng.integers(7, 16, (profiles, 2, 2))
    length = rng.integers(22, 37, (profiles, 2, 2))
    centre = rng.integers(2, 6, (profiles, 2, 2))
    demand = ev[pc]
    maxload = np.bincount(left, demand, n) + np.bincount(right, demand, n)
    a = dict(
        left=left,
        right=right,
        profile=pc,
        ev=ev,
        gas=gas,
        free=fr,
        cap=cap,
        length=length,
        centre=centre,
        fixed_cents=rng.integers(32, 1025, n, dtype=np.int16),
        unit_cents=rng.integers(1, 54, n, dtype=np.int16),
        mu=maxload.astype(np.int16) + rng.integers(1, 5, n, dtype=np.int16),
    )
    d = dict(
        sites=n,
        max_chargers=2,
        range_uniform_upper_km=74,
        risk_probability=0.5,
        perception_scale=0.375,
        value_of_time=1,
        co_unit_cost=0.03125,
        cost_units_per_currency=16,
        model_scope="交通随机用户均衡约束下的快充站选址、充电桩数量及拥堵与排放联合目标",
        paper_difference="每个起讫点有两条实际候选路线，每条在不同中间站充电。符合附录 A 的独立正态路段感知误差，采用作者给出的随机均衡式(14)解释式(23)中的积分记号。桩数依附录 A 取 0、1、2。支路长度逐一满足概率界，全程无充电超过界。站点共享不同 OD 的充电到达；道路独立，站点要同时满足全部行程。附录 B 在这组路径每个可用 EV 路径有一个必需的充电站。",
    )
    return d, a


def profile_values(a):
    # Options are both sites open, left only, right only. Gas always has both.
    ev = a["ev"]
    gas = a["gas"]
    total = ev + gas
    fr = a["free"]
    cap = a["cap"]
    centre = a["centre"]
    sigma = 0.375 * np.sqrt(np.sum(fr.astype(float) ** 2, axis=(1, 2)))
    result = []

    def roads(flow):
        q = flow[:, :, None]
        return fr * (1 + 0.15 * ((q / cap) ** 4 + 6 * centre**2 * q / cap**4))

    for mode in range(3):
        base = ev if mode == 1 else np.zeros(len(ev))
        slope = total if mode == 0 else gas
        low = np.zeros(len(ev))
        hi = low + 1
        for _ in range(54):
            p = (low + hi) / 2
            l = base + slope * p
            q = np.stack([l, total - l], axis=1)
            terms = roads(q).sum(axis=2)
            up = p < special.ndtr((terms[:, 1] - terms[:, 0]) / sigma)
            low = np.where(up, p, low)
            hi = np.where(up, hi, p)
        prob = (low + hi) / 2
        l = base + slope * prob
        q = np.stack([l, total - l], axis=1)
        tt = roads(q)
        g = np.stack([gas * prob, gas * (1 - prob)], axis=1)
        cost = (q * tt.sum(axis=2)).sum(axis=1) + (
            0.03125 * 11.063927 * g[:, :, None] * tt * np.exp(0.008493 * a["length"] / tt)
        ).sum(axis=(1, 2))
        result.append((prob, cost))
    return np.array([s[0] for s in result]), np.array([s[1] for s in result])


def structure(d, a):
    n = d["sites"]
    u = a["left"]
    v = a["right"]
    p, values = profile_values(a)
    rng = d["risk_probability"] * d["range_uniform_upper_km"]
    return dict(
        unique_nonredundant_range_rows=len(np.unique(u.astype("i8") * n + v)) == len(u),
        either_station_individually_can_close=bool(u.min() >= 0 and v.max() < n and np.all(v > u)),
        two_routes_per_gas_and_open_ev=bool(np.all((p > 0) & (p < 1)) and np.ptp(p[0]) > 0.03),
        alternative_availability_changes_equilibrium=bool(np.all(p[1] < p[0]) and np.all(p[0] < p[2])),
        per_path_single_station_recharge=bool(
            np.all(a["length"] < rng) and np.all(a["length"].sum(axis=2) > rng)
        ),
        shared_station_queues=bool(max(np.bincount(np.r_[u, v], minlength=n)) >= 3),
        connected_network=bool(
            np.array_equal(u[: n - 1], np.arange(n - 1)) and np.array_equal(v[: n - 1], np.arange(1, n))
        ),
    )


PROBLEM = "P0493"
EXTENSION = False
SCOPE = "交通随机用户均衡约束下的快充站选址、充电桩数量及拥堵与排放联合目标"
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
