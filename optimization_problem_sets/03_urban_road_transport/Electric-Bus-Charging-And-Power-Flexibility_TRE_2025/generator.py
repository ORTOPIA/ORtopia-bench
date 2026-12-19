#!/usr/bin/env python3
"""P0481 · 电动公交车队的两阶段排班与充电调度

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke=False, medium=False):
    b, t, w, buses = (3, 16, 4, 2) if smoke else (10, 24, 64, 7) if medium else (10, 24, 1536, 7)
    wave = np.array([1, 6, 10]) if smoke else np.array([2, 8, 15])
    start = np.repeat(wave, buses) + rng.integers(0, 2 if smoke else 4, 3 * buses)
    duration = rng.integers(1, 3, len(start))
    dead = rng.integers(0, 2 if smoke else 3, len(start))
    end = start + duration
    station = rng.choice(np.arange(1, b), len(start), replace=True)
    supplier = np.arange(b) % min(b, 3)
    rng.shuffle(supplier)
    base = rng.integers(1, 3, (b, t)) * 8
    base += 8 * (rng.random((b, t)) < 0.12)
    prices = rng.integers(19, 29, t)
    for k in (0, t // 3, 2 * t // 3, t - 2):
        prices[k] = rng.integers(3, 8)
    market = prices[None, :] + rng.integers(0, 9, (w, t))
    pv_ratio = rng.integers(1, 5, (w, b))
    sunlight = np.maximum(0, np.rint(4 * np.sin(2 * np.pi * (np.arange(t) - t / 4) / t))).astype(int)
    solar = pv_ratio[:, :, None] * sunlight + np.where(sunlight, rng.integers(0, 3, (w, b, t)), 0)
    d = dict(
        nodes=b,
        periods=t,
        scenarios=w,
        aggregators=int(supplier.max() + 1),
        source_voltage=1,
        voltage_min_ticks=237,
        voltage_max_ticks=256,
        reactive_compensation_domain="Source (28) uses a scenario-common capacitor choice. The search exhibits admissible nonnegative injections; the economic lower and stress certificate also hold with unrestricted reactive choices.",
        domain="Paper Eq. (61) first minimizes the fleet on the timetable; fixed optimum chains then enter positive-payment (41), original follower (33),(35)-(40), lossy (25)-(30), time-profiled PV (32), and hard squared-voltage bounds. Physical periodic depot windows and shared nameplates are the registered physical variant in the archived formulation. No thermal ampacity has been added.",
        search_scope="Rational feasible incumbent policies use continuous-bus charging in real scheduling windows, scenario-specific aggregator offers, exact lower-level responses and a scenario-common capacitor schedule. Current ticks are candidate witnesses only; the global bound covers unrestricted continuous source decisions.",
        energy_convention="Power, squared current and injection units are 1/256. Branch impedance units are 1/8192. Trip energy uses 1/(256*T), respecting equations (20) and (21). Economic amounts combine price times power per the source (41).",
        full_battery=128,
        minimum_battery=16,
        unit_bus_cost=85,
        per_charger_capacity=46,
        unserved_compensation=55,
        depot_node=b - 1,
    )
    data = dict(
        start=start,
        end=end,
        duration=duration,
        dead=dead,
        station=station,
        spent=rng.integers(12, 24, len(start)),
        price=market,
        pv=solar,
        base=base,
        reactive=rng.integers(1, 5, (b, t)),
        supplier=supplier,
        compensation=rng.integers(7, 19, (b, t)),
        r=rng.integers(43, 81, b),
        x=rng.integers(1, 4, b),
        site_cap=rng.integers(92, 141, b),
        price_profile=prices,
    )
    # Short test feeders retain material voltage drop despite their shorter paths.
    if smoke:
        data["r"] *= 8
    return d, {k: np.array(v, dtype="<i2") for k, v in data.items()}


def dispatch(d, a, opps, even):
    """Two feasible timetable-only charging rules for the admission test."""
    load = np.zeros((d["nodes"], d["periods"]), dtype="i8")
    price = a["price"].mean(axis=0)
    for chain in opps:
        for trip, site, slots in chain:
            assigned = np.zeros(d["periods"], dtype="i8")
            if a["spent"][trip] > d["full_battery"] - d["minimum_battery"]:
                return None
            for _ in range(a["spent"][trip]):
                possible = [
                    h
                    for h in slots
                    if assigned[h] < d["per_charger_capacity"] and load[site, h] < a["site_cap"][site]
                ]
                if not possible:
                    return None
                if even:
                    h = min(possible, key=lambda h: (3 * load[site, h] + load[:, h].sum(), price[h]))
                else:
                    h = min(possible, key=lambda h: price[h])
                assigned[h] += 1
                load[site, h] += 1
    return load


U = 256

Z = 8192

V = U * Z * Z


def network(d, a, p, q):
    # All branch flows and voltages remain exact integers in their own
    # dyadic units. Only return a trajectory after checking each cone and row.
    b = d["nodes"]
    r = a["r"].astype("i8")[None, :, None]
    x = a["x"].astype("i8")[None, :, None]
    shape = p.shape
    current = np.zeros(shape, "i8")
    floor = d["voltage_min_ticks"] * (V // U)
    ceil = d["voltage_max_ticks"] * (V // U)
    for k in range(30):
        P = np.flip(np.cumsum(np.flip(p * Z + r * current, axis=1), axis=1), axis=1)
        Q = np.flip(np.cumsum(np.flip(q * Z + x * current, axis=1), axis=1), axis=1)
        drop = 2 * (r * P + x * Q) + (r * r + x * x) * current
        receiving = V - np.cumsum(drop, axis=1)
        if int(receiving.min()) < floor or int(receiving.max()) > ceil:
            return None
        sending = np.concatenate((np.full((shape[0], 1, shape[2]), V, "i8"), receiving[:, :-1]), axis=1)
        needed = -np.floor_divide(-(P * P + Q * Q), sending)
        if np.all(current >= needed):
            tail = np.zeros((shape[0], 1, shape[2]), dtype="i8")
            if (
                np.any(P - np.concatenate((P[:, 1:], tail), axis=1) != p * Z + r * current)
                or np.any(Q - np.concatenate((Q[:, 1:], tail), axis=1) != q * Z + x * current)
                or np.any(sending - receiving != drop)
                or np.any(sending * current < P * P + Q * Q)
            ):
                raise ValueError("Original feeder balance, voltage or cone fails")
            return (
                int(receiving.min()),
                int(receiving.max()),
                int(current.max()),
                int(np.count_nonzero(current)),
                k + 1,
            )
        current = np.maximum(current, needed)
    return None


def schedule(d, a):
    from scipy import sparse
    from scipy.sparse.csgraph import maximum_bipartite_matching

    # The original timetable uses end_i + service duration_i + deadhead_i in
    # (9), even though the charging opportunity begins at end_i + deadhead_i.
    ready = a["end"] + a["duration"] + a["dead"]
    compatible = ready[:, None] <= a["start"][None, :]
    n = len(ready)
    nxt = maximum_bipartite_matching(sparse.csr_matrix(compatible), perm_type="column")
    prev = {int(v): i for i, v in enumerate(nxt) if v >= 0}
    L = {i for i, v in enumerate(nxt) if v < 0}
    R = set()
    q = list(L)
    while q:
        i = q.pop()
        for j in np.flatnonzero(compatible[i]):
            j = int(j)
            if j == nxt[i] or j in R:
                continue
            R.add(j)
            if j in prev and prev[j] not in L:
                L.add(prev[j])
                q.append(prev[j])
    cover_left = set(range(n)) - L
    if len(cover_left) + len(R) != len(prev) or any(
        i not in cover_left and j not in R for i, j in zip(*np.nonzero(compatible))
    ):
        raise ValueError("Minimum fleet vertex-cover proof failed")
    chains = []
    opps = []
    for i in sorted(set(range(n)) - set(prev)):
        chain = [i]
        while nxt[chain[-1]] >= 0:
            chain.append(int(nxt[chain[-1]]))
        chains.append(chain)
        row = []
        for k, trip in enumerate(chain):
            latest = int(
                a["start"][chain[(k + 1) % len(chain)]] - a["dead"][chain[(k + 1) % len(chain)]]
            )
            earliest = int(a["end"][trip] + a["dead"][trip])
            if k == len(chain) - 1:
                latest += d["periods"]
                site = d["depot_node"]
            else:
                site = int(a["station"][trip])
            ts = sorted({v % d["periods"] for v in range(earliest, latest + 1)})
            row.append((trip, site, ts))
        opps.append(row)
    if sorted(i for ch in chains for i in ch) != list(range(n)):
        raise ValueError("Trip cover invalid")
    return (
        dict(
            chains=chains,
            min_fleet=n - len(prev),
            left_cover=sorted(cover_left),
            right_cover=sorted(R),
            compatibility_edges=int(compatible.sum()),
        ),
        opps,
    )


def stress_test(d, a, bus):
    # For any reactive schedule complete the square in the voltage drop.
    # The resulting upper bound witnesses a pressure point independently
    # of all capacitor choices. The offer is zero, so no demand is shifted.
    from fractions import Fraction

    p = a["base"] + bus - a["pv"]
    downstream = np.flip(np.cumsum(np.flip(p, axis=1), axis=1), axis=1)
    raw = np.sum(2 * a["r"][None, :, None] * downstream, axis=1)
    correction = sum(
        Fraction(int(x) ** 2 * d["voltage_max_ticks"], U * (int(r) ** 2 + int(x) ** 2))
        for r, x in zip(a["r"], a["x"])
    )
    voltage_upper = 1 - Fraction(int(raw.max()), Z * U) + correction
    return voltage_upper < Fraction(d["voltage_min_ticks"], U)


def structure(d, a):
    _, opps = schedule(d, a)
    flat = dispatch(d, a, opps, True)
    cheap = dispatch(d, a, opps, False)
    # Under zero offers and positive compensation the follower can serve baseline
    # demand unchanged. Compensate the reactive load and avoid solar exports.
    pressure = cheap is not None and stress_test(d, a, cheap)
    admissible = False
    if pressure and flat is not None:
        p = np.maximum(0, a["base"] + flat - a["pv"])
        admissible = network(d, a, p, np.zeros_like(p)) is not None
    return dict(
        voltage_can_bind=bool(pressure),
        feasible_charging=bool(admissible),
        distinct_scenarios=bool(
            np.ptp(a["price"], axis=0).max() > 0 and np.ptp(a["pv"], axis=0).max() > 0
        ),
        nonzero_losses=bool(np.all(a["r"] > 0) and np.all(a["x"] > 0)),
        multiple_aggregators=bool(np.unique(a["supplier"]).size > 1),
    )


PROBLEM = "P0481"
EXTENSION = False
SCOPE = "固定最优公交车队后的充电支付与配电网调度"
DIFFERENCE = "先按时刻表确定最小车队，再核对充电者响应、支路损耗和硬电压约束；结果针对已固定的运营链。"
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
