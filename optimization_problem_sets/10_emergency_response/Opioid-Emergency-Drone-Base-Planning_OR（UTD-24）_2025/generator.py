#!/usr/bin/env python3
"""P0018 · 阿片类药物过量急救的无人机基地与响应延迟安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    side, places, options = (2, 7, 3) if small else (3, 117, 4) if medium else (5, 1200, 5)
    sites = side * side
    q, fleet, denominator = (3, 5, 42) if small else (7, 11, 207) if medium else (19, 29, 890)
    # Each cell has one candidate site, at a continuously perturbed position.
    mesh = np.array([(i, j) for i in range(side) for j in range(side)])
    bases = (mesh + rng.uniform(0.2, 0.8, (sites, 2))) / side
    requests = rng.uniform(0.0, 1.0, (places, 2))
    if small:
        # Represent each neighborhood even in the seven-location smoke cases.
        requests[:sites] = np.clip(bases + rng.uniform(-0.04, 0.04, (sites, 2)), 0.0, 1.0)
    distance = np.linalg.norm(requests[:, None, :] - bases[None, :, :], axis=2)
    allowed = np.argsort(distance, axis=1, kind="stable")[:, :options]
    distance = 17.0 * np.take_along_axis(distance, allowed, axis=1)
    weight = rng.integers(1, 4, places)
    rate = weight / (denominator + 1.0 / 3.0)
    # Keep E[S] on a hundredth-minute grid. Any positive fleet has a
    # rigorously nonzero stability margin because 100*k*(D+1/3) is
    # nonintegral for k=1,2, whereas assigned workload numerators are integers.
    service = np.round(3.2 + 0.78 * distance + rng.uniform(0.5, 2.0, distance.shape), 2)
    stilde = service / rng.uniform(2.31, 2.87, distance.shape)
    d = dict(
        model_scope="归档 R-MILP 原式内变参",
        max_bases=q,
        fleet=fleet,
        speed=1.45,
        epsilon=0.0,
        rate_denominator=denominator,
        paper_difference="使用二维服务区和重叠候选基地，按归档式 13d 纳入每个基地的全部无序地点对。9b 若对关闭基地也减正数会排除关站；沿用归档生成器可取的 ε=0。服务量格点使每个实际开站的稳定性不等式自动严格。",
    )
    return d, dict(
        bases=bases,
        requests=requests,
        allowed=allowed,
        distance=distance,
        weight=weight,
        rate=rate,
        service=service,
        stilde=stilde,
    )


def structure(d, a):
    opts = a["allowed"]
    nj = len(a["bases"])
    edges = np.bincount(opts.ravel(), minlength=nj)
    reachable = {0}
    for _ in range(nj):
        for choices in opts:
            if reachable.intersection(choices):
                reachable.update(choices)
    work = (a["rate"][:, None] * a["service"]).ravel()
    full_load = np.bincount(opts.ravel(), weights=work, minlength=nj)
    return dict(
        non_ring_cross_base_choices=bool(
            opts.shape[1] >= 3 and len(reachable) == nj and edges.min() >= 1
        ),
        genuine_two_dimensional_locations=bool(
            np.linalg.matrix_rank(a["bases"] - a["bases"].mean(axis=0)) == 2
        ),
        weighted_service_and_queue_heterogeneity=bool(
            np.unique(a["stilde"]).size == opts.size
            and np.ptp(a["rate"]) > 0
            and np.all(a["service"] > 2.0 * a["stilde"])
        ),
        binding_opening_budget=bool(
            len(np.unique(opts[:, 0])) > d["max_bases"] or (len(opts) < 20 and nj > d["max_bases"])
        ),
        one_and_two_drone_decisions=bool(d["max_bases"] < d["fleet"] < 2 * d["max_bases"]),
        single_base_cannot_claim_all_eligible_demand=bool(full_load.max() > 1.0),
        strict_active_load_grid=bool(
            d["epsilon"] == 0.0
            and np.allclose(a["service"] * 100, np.rint(a["service"] * 100))
            and np.allclose(a["rate"] * (d["rate_denominator"] + 1.0 / 3.0), a["weight"])
        ),
    )


PROBLEM = "P0018"
EXTENSION = False
SCOPE = "归档 R-MILP 原式内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "500002"}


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
