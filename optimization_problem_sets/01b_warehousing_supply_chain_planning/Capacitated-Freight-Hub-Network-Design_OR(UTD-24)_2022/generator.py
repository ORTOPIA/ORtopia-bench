#!/usr/bin/env python3
"""P0063 · 枢纽开启与分服务类型的货物流分配

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n, h = (16, 3) if smoke else (1708, 9) if medium else (62507, 24)
    degree=6 if smoke else 10 if medium else 16
    # A random Hamiltonian backbone ensures that every site receives goods.
    sequence=rng.permutation(n)
    dest=np.empty((n,degree),dtype="i4")
    dest[sequence,0]=np.roll(sequence,1)
    for col in range(1,degree):
        bad=np.ones(n,dtype=bool)
        while bad.any():
            dest[bad,col]=rng.integers(n,size=bad.sum())
            bad=(dest[:,col]==np.arange(n)) | (dest[:,:col]==dest[:,col,None]).any(1)
    counts=rng.integers(2,degree+1,n)
    volume=rng.integers(1,13,(n,degree))*(np.arange(degree)<counts[:,None])
    total = int(volume.sum())
    coordinates = rng.uniform(size=(n, 2))
    hubs = coordinates[:h].copy()
    quote = rng.uniform(0, 1.8, (n, h)) + 2 * np.linalg.norm(
        coordinates[:, None] - hubs[None, :], axis=2
    )
    quote[: n // 2, 0] *= 0.13
    quote[np.arange(h), np.arange(h)] = 0
    cap = rng.uniform(1.20, 1.40, h) * total / h
    if smoke:
        cap = np.maximum(cap, np.bincount(np.arange(n) % h, weights=volume.sum(axis=1), minlength=h) + 1)
    dist = 0.4 + np.linalg.norm(hubs[:, None] - hubs[None, :], axis=2)
    np.fill_diagonal(dist, 0)
    unit = dist[:, :, None] * rng.uniform([0.55, 1.6], [1.20, 2.9], (h, h, 2))
    fixed = dist[:, :, None] * rng.uniform([0.011, 0.001], [0.02, 0.004], (h, h, 2)) * total / h
    transport_cap = rng.uniform([0.33, 1.0], [0.7, 1.35], (h, h, 2)) * total / h**2
    if smoke or medium or h>10:
        natural = (np.arange(n) % h)[:, None] * h + (dest % h)
        loads = np.bincount(natural.ravel(), weights=volume.ravel(), minlength=h * h).reshape(h, h)
        transport_cap[:, :, 1] = np.maximum(transport_cap[:, :, 1], loads + 1)
    return dict(
        model_scope="原模型内变参",
        paper_difference="各货站正货量 OD 数量可变，零值为填充，两端归属均参与优化。候选枢纽、开站费、进站容量、跨枢纽双服务的固定费用与运力均生效。同枢纽零距离的等价服务合并。",
    ), dict(
        dest=dest,
        volume=volume,
        quote=quote,
        opening=rng.uniform(0.015, 0.043, h) * total / h,
        hub_capacity=cap,
        unit=unit,
        fixed=fixed,
        transport_capacity=transport_cap,
    )


def structure(d, a):
    n, h = a["quote"].shape
    volume = a["volume"]
    dest = a["dest"]
    naive = np.argmin(a["quote"], axis=1)
    naive_load = np.bincount(naive, weights=volume.sum(axis=1), minlength=h)
    natural = np.arange(n) % h
    balanced = np.bincount(natural, weights=volume.sum(axis=1), minlength=h)
    flows = np.bincount(
        (natural[:, None] * h + natural[dest]).ravel(), weights=volume.ravel(), minlength=h * h
    ).reshape(h, h)
    off = ~np.eye(h, dtype=bool)
    return dict(
        multiple_candidate_hubs=bool(h >= 3),
        diverse_od_partners=bool(len(np.unique(dest)) == n and np.all(dest != np.arange(n)[:, None])),
        cheapest_access_overloads_hub=bool(np.any(naive_load > a["hub_capacity"])),
        single_hub_impossible=bool(volume.sum() > max(a["hub_capacity"])),
        spare_service_has_higher_unit_lower_fixed_cost=bool(
            np.all(a["fixed"][:, :, 0][off] > a["fixed"][:, :, 1][off])
            and np.all(a["unit"][:, :, 0][off] < a["unit"][:, :, 1][off])
        ),
        shared_service_capacity_matters=bool(np.any(flows[off] > a["transport_capacity"][:, :, 0][off])),
        feasible_multi_hub_routing=bool(
            np.all(balanced <= a["hub_capacity"])
            and np.all(flows[off] <= a["transport_capacity"].sum(axis=2)[off])
        ),
    )


PROBLEM = "P0063"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--regional-hubs": None, "--size": "250004"}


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
