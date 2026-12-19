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
        serial_length=rng.integers(22,37,(len(left),3),dtype=np.int16),
        serial_free=rng.integers(2,6,(len(left),3),dtype=np.int16),
        serial_cap=rng.integers(7,16,(len(left),3),dtype=np.int16),
        serial_centre=rng.integers(2,6,(len(left),3),dtype=np.int16),
        fixed_cents=rng.integers(32, 1025, n, dtype=np.int16),
        unit_cents=rng.integers(1, 54, n, dtype=np.int16),
        mu=maxload.astype(np.int16) + rng.integers(1, 5, n, dtype=np.int16),
    )
    d = dict(
        sites=n,
        max_chargers=2,
        routes_per_od=3,
        route_links=[2,2,3],
        route_recharges=[['left'],['right'],['left','right']],
        road_scope='Disjoint road links for every route of each OD. Stations are shared across ODs. The first two routes use profile-indexed data and the third uses serial_* by OD. Every gas route is open. EV routes require each listed site.',
        equilibrium='Appendix A independent link-normal errors with equation (14) route choice. Equation (19) uses each link Taylor centre. Charging wait enters the upper cost only.',

        range_uniform_upper_km=74,
        risk_probability=0.5,
        perception_scale=0.375,
        value_of_time=1,
        co_unit_cost=0.03125,
        cost_units_per_currency=16,
        model_scope="交通随机用户均衡约束下的快充站选址、充电桩数量及拥堵与排放联合目标",
        paper_difference="每个 OD 在两条单站路线外有一条三段独立道路，经 left、right 两站串联补能，共享各站队列。校验按式 (14) 计算三路线均衡，附录 B 同时累计串联两站到达，式 (11) 至 (12) 核验队列。",
    )
    return d, a


def structure(d, a):
    n = d['sites']
    u,v = a['left'],a['right']
    limit = d['risk_probability']*d['range_uniform_upper_km']
    ev=a['ev'][a['profile']]
    maxload=np.bincount(u,ev,n)+np.bincount(v,ev,n)
    valid=all(a['serial_'+k].shape==(len(u),3) and a['serial_'+k].min()>0 for k in ['length','free','cap','centre'])
    return dict(unique_od_edges=len(np.unique(u.astype('i8')*n+v))==len(u),
        either_station_individually_can_close=bool(u.min()>=0 and v.max()<n and np.all(v>u)),
        all_routes_accounted=valid and d['routes_per_od']==3 and len(a['profile'])==len(u),
        three_route_mass=np.all(ev>0) and np.all(a['gas'][a['profile']]>0),
        direct_route_one_stop=np.all(a['length']<limit) and np.all(a['length'].sum(axis=2)>limit),
        third_route_two_stops=np.all(a['serial_length']<limit) and np.all(a['serial_length'][:,:2]+a['serial_length'][:,1:]>limit),
        queue_margin_all_open=np.all(a['mu']>maxload),
        shared_station_queues=max(np.bincount(np.r_[u,v],minlength=n))>=3,
        connected_network=np.array_equal(u[:n-1],np.arange(n-1)) and np.array_equal(v[:n-1],np.arange(1,n)))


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
