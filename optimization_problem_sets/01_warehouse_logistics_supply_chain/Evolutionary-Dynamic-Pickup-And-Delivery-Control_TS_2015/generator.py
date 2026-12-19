#!/usr/bin/env python3
"""P0484 · 不确定订单下的预测接送路径规划

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    J, K = (2, 4) if smoke else (8, 48) if medium else (32, 512)
    # Rectilinear, directed-path convention gives integer travel times and
    # physical locations even when a request arrives midway through a leg.
    v=3 if smoke else 4 if medium else 6
    anchors=rng.integers(-18,19,(v,2),dtype='i2')
    first=rng.integers(-19,20,(2*v,2),dtype='i2')
    depth=1 if smoke else 2 if medium else 4
    root = rng.integers(-10, 12, (2, 2), dtype=np.int16)
    mid = rng.integers(-22, 23, (J, 2, 2), dtype=np.int16)
    last = rng.integers(-24, 25, (J, K, 2, 2), dtype=np.int16)
    for support in last:
        while True:
            _, first_seen = np.unique(support.reshape(-1, 4), axis=0, return_index=True)
            duplicates = np.setdiff1d(np.arange(K), first_seen)
            if not len(duplicates):
                break
            support[duplicates] = rng.integers(-24, 25, (len(duplicates), 2, 2), dtype=np.int16)

    def weights(shape):
        n = shape[-1]
        v = np.ones(shape, dtype=np.int16)
        for t in v.reshape(-1, n):
            t += np.bincount(rng.integers(0, n, n), minlength=n).astype(t.dtype)
        return v

    return dict(
        early_branches=J,
        terminal_branches=K,
        vehicles=v,
        decision_epochs=3+depth,
        additional_epochs="Following last[j,k], at each extra_interval, observe one independent binary extra_request[j,k,t,b]. Normalize extra_weight over b. Decisions depend on the realized history.",
        paper_scope="Multiple request epochs on a two-dimensional rectilinear street network, moving along the horizontal leg before the vertical leg, with unit speed and zero service dwell. The archived example used Euclidean constant-speed travel. Retains physical anchors, capacity at every stop, load-times-travel and pickup waiting, and the full stochastic nonanticipative insertion objective.",
    ), dict(
        anchors=anchors,
        first=first,
        root=root,
        mid=mid,
        last=last,
        capacity=np.r_[1,2,rng.integers(1,4,v-2)].astype("i1"),
        extra_request=rng.integers(-24,25,(J,K,depth,2,2,2),dtype='i2'),
        extra_weight=rng.integers(1,10,(J,K,depth,2),dtype='i2'),
        extra_interval=rng.integers(2,8,(J,K,depth),dtype='i2'),
        first_interval=rng.integers(2, 6, J, dtype=np.int8),
        second_interval=rng.integers(3, 8, J, dtype=np.int8),
        wmid=weights((J,)),
        wlast=weights((J, K)),
    )


def _placement_slots(load, route, capacity):
    """Counts p,q refer to old stops completed by pickup and drop-off."""
    loads = [load]
    for _, change in route:
        loads.append(loads[-1] + change)
    for p in range(len(loads)):
        for q in range(p, len(loads)):
            if loads[q] >= capacity:
                break
            yield p, q


def model_dimensions(d, a):
    """Count the actual nonanticipative LP without constructing terminal costs."""
    cars = [
        ((tuple(a["first"][2 * i]), 1), (tuple(a["first"][2 * i + 1]), -1))
        for i in range(d["vehicles"])
    ]
    pickup, drop = (tuple(a["root"][0]), 1), (tuple(a["root"][1]), -1)
    intervals, counts = np.unique(a["first_interval"], return_counts=True)
    roots = middle = 0
    for k, route in enumerate(cars):
        for p, q in _placement_slots(0, route, a["capacity"][k]):
            roots += 1
            chosen = cars.copy()
            chosen[k] = route[:p] + (pickup,) + route[p:q] + (drop,) + route[q:]
            for i, plan in enumerate(chosen):
                # Geometry affects which old stops are complete by the next call.
                # Feasible insertions thereafter use only load and remaining stops.
                times = []
                elapsed = 0
                xy = a["anchors"][i]
                for dest, _ in plan:
                    elapsed += abs(int(xy[0]) - int(dest[0])) + abs(int(xy[1]) - int(dest[1]))
                    times.append(elapsed)
                    xy = dest
                completed = np.searchsorted(times, intervals, side="right")
                for done, count in zip(completed, counts):
                    load = sum(change for _, change in plan[:done])
                    slots = _placement_slots(load, plan[done:], a["capacity"][i])
                    middle += int(count) * sum(1 for _ in slots)
    leaves = middle * d["terminal_branches"]
    columns = roots + middle + d["vehicles"] * leaves
    rows = 1 + roots * d["early_branches"] + leaves
    return columns, rows


def structure(d, a):
    return dict(
        large_model_size=(min(model_dimensions(d, a)) > 1_000_000 if d["early_branches"] >= 32 else True),
        extended_epochs=d["decision_epochs"] > 3,
        both_spatial_dimensions=bool(np.all(np.ptp(a["last"].reshape(-1, 2), axis=0) > 5)),
        competing_vehicle_capacity=bool(np.all(a["capacity"] >= 1) and a["capacity"].max() > 1),
        distinct_conditional_future=bool(np.array_equal(a["last"][0], a["last"][1]) is False),
        positive_branch_law=bool(a["wmid"].min() > 0 and a["wlast"].min() > 0),
        route_may_span_next_call=bool(
            np.max(np.sum(abs(a["first"][::2] - a["first"][1::2]), axis=1)) > a["first_interval"].min()
        ),
    )


PROBLEM = "P0484"
EXTENSION = False
SCOPE = "行驶中车辆的多阶段随机接送插单"
DIFFERENCE = (
    "在有物理位置的直角街网中沿横向再纵向行驶，保留每一站的载重和三次请求观测下的非预知插单决策。"
)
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
