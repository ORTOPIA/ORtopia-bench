#!/usr/bin/env python3
"""P0436 · 设备故障下的配电网分阶段运行与储能规划

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, horizon = (4, 4) if smoke else (45, 5) if medium else (1800, 5)
    child = np.arange(1, n, dtype=np.int32)
    parent = (child - 1) // 3
    if not smoke:
        movable = child > 12
        parent[movable] = np.maximum(0, parent[movable] + rng.integers(-2, 3, movable.sum()))
    generators = np.arange(0, n, 3, dtype=np.int32)
    battery_bus = np.r_[np.arange(n), np.arange(1, n, 7)].astype(np.int32)
    nb, ng = len(battery_bus), len(generators)
    daily = rng.uniform(0.65, 1.4, (horizon, n)) * rng.uniform(0.55, 1.5, n)
    energy = rng.uniform(0.6, 2.4, nb)
    fidx=[0,n-2,int(rng.integers(1,n-2)),0,0,ng-1]
    desc = dict(
        model="Nested stochastic disruption-aware OPF, equations (1) and (2)",
        paper_difference="Synthetic radial feeder, non-proportional storage, and six positive-probability fault and delay combinations. Shared investment and entering states are identified directly. Failed lines have zero flow and redundant big-M voltage rows are eliminated.",
        horizon=horizon,
        buses=n,
        imbalance_penalty=12.0,
        period_hours=1.0,
        big_m=50.0,
        delays=[0,1,2,2,1,0],
        fault_kind=["line"]*4+["generator"]*2,
        fault_index=fidx,
    )

    def probabilities(count):
        # A common power-of-two denominator makes normalization exact both in the
        # native matrix and when independently replaying the probabilistic model.
        weights = rng.multinomial(4096 - count, rng.dirichlet(np.full(count, 8.0))) + 1
        return weights / 4096

    arrays = dict(
        parent=parent,
        child=child,
        generator_bus=generators,
        battery_bus=battery_bus,
        wait=probabilities(horizon),
        event=probabilities(len(fidx)),
        dp=daily,
        dq=daily * rng.uniform(0.19, 0.63, (horizon, n)),
        res=rng.uniform(0.002, 0.012, n - 1),
        react=rng.uniform(0.002, 0.013, n - 1),
        rating=rng.uniform(0.55, 3.0, n - 1),
        vlow=rng.uniform(0.90, 0.96, n),
        vhigh=rng.uniform(1.04, 1.10, n),
        pcap=rng.uniform(3.3, 6.4, ng),
        qcap=rng.uniform(0.5, 1.9, ng),
        ramp_dn=rng.uniform(0.45, 2.0, ng),
        ramp_up=rng.uniform(0.45, 2.0, ng),
        c1=rng.uniform(0.42, 3.2, ng),
        c2=rng.uniform(0.06, 0.21, ng),
        energy=energy,
        initial=energy * rng.uniform(0.24, 0.83, nb),
        ucap=rng.uniform(0.3, 1.3, nb),
        invest=rng.uniform(0.15, 1.6, nb),
        discharge=rng.uniform(0.76, 0.97, nb),
        charge=rng.uniform(0.72, 0.96, nb),
    )
    return desc, arrays


def history(d, a):
    """Each decision row has exactly one predecessor for energy and generation."""
    T = d["horizon"]
    nodes = [(0, -1, -1, 1.0)]
    row_at = {}
    time, previous, weights, faults = [], [], [], []
    for h, (start, event, parent, reach) in enumerate(nodes):
        delay = d["delays"][event] if event >= 0 else 0
        for t in range(start, T):
            old = -1 if t == 0 else row_at[parent if t == start else h, t - 1]
            row_at[h, t] = len(time)
            time.append(t)
            previous.append(old)
            weights.append(reach * a["wait"][max(0, t - start - delay) :].sum())
            faults.append(event if event >= 0 and t <= start + delay else -1)
        for gap, pgap in enumerate(a["wait"], 1):
            when = start + delay + gap
            if when >= T:
                break
            for e, prob in enumerate(a["event"]):
                nodes.append((when, e, h, reach * pgap * prob))
    return nodes, row_at, *(np.asarray(v) for v in (time, previous, weights, faults))


def structure(d, a):
    nodes, _, t, _, w, faults = history(d, a)
    n = d["buses"]
    coloc = a["battery_bus"][n:]
    pairs = np.arange(n, len(a["battery_bus"]))
    return dict(
        radial_feeder=bool(
            np.all(a["parent"] < a["child"]) and np.array_equal(a["child"], np.arange(1, n))
        ),
        unique_storage_sites=len(np.unique(a["battery_bus"])) == n,
        colocated_storage_has_distinct_efficiencies_and_unit_costs=bool(
            len(pairs)
            and all(
                np.all(a[field][coloc] != a[field][pairs]) for field in ("charge", "discharge", "invest")
            )
        ),
        generator_free_load_buses=len(a["pcap"]) < n,
        internal_disruptions_and_recovery=bool(
            np.all(np.isin([0, 1, 2], faults)) and any(p > 0 for _, _, p, _ in nodes) and np.all(w > 0)
        ),
        complete_history_occupancy=bool(np.allclose(np.bincount(t, weights=w), 1.0)),
        positive_loss_penalty_exceeds_local_generation_cost=bool(
            np.all(a["c1"] < d["imbalance_penalty"])
        ),
        strict_efficiency_kink=bool(np.all(a["discharge"] < 1 / a["charge"])),
        nonconstant_real_reactive_load=bool(
            np.all(np.ptp(a["dp"], axis=0) > 0) and np.all(np.ptp(a["dq"], axis=0) > 0)
        ),
    )


PROBLEM = "P0436"
EXTENSION = False
SCOPE = "配电网中断的嵌套随机潮流模型"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--ordinal": "3", "--size": "54"}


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
