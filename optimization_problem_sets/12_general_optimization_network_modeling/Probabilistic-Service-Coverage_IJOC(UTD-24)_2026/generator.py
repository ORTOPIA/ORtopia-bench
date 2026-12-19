#!/usr/bin/env python3
"""P0432 · 面对有限需求场景选择覆盖措施

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
from scipy.sparse.csgraph import connected_components
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 13 if smoke else 5003 if medium else 350_003
    # Independent permutations give every service several providers and ensure
    # every provider and event actually occurs. Duplicate incidences collapse.
    def network():
        z=np.column_stack([rng.permutation(n) for _ in range(4)]+[rng.integers(n,size=n) for _ in range(6)]).astype('i4')
        hub=int(rng.integers(n))
        z[:max(7,n//40),4]=hub
        z[rng.random(n)<.35,6:]=hub
        return z
    service,requirements=network(),network()
    mass = rng.uniform(0.35, 1.65, n)
    return (
        dict(
            model_scope="原模型内变参",
            epsilon=0.14,
            paper_difference="保留原有限支撑机会约束，改变采购覆盖关系、事件的联合服务需求与概率。",
        ),
        dict(
            service=service,
            requirements=requirements,
            mass=mass / mass.sum(),
            price=rng.uniform(0.6, 2.3, n),
        ),
    )


def incidence(columns, n):
    ri = np.repeat(np.arange(n, dtype="i4"), columns.shape[1])
    mat = sparse.csr_matrix((np.ones(len(ri)), (ri, columns.ravel())), shape=(n, n))
    mat.data[:] = 1
    return mat


def structure(d, a):
    n = len(a["mass"])
    cover = incidence(a["service"], n)
    events = incidence(a["requirements"], n)

    # Each sampled column is a permutation. Two providers are linked if
    # they can cover a common service. The same check for service pairs
    # verifies that joint events are not disjoint copies of small tasks.
    def coupled(matrix):
        links = sparse.csr_matrix(
            (
                np.ones(n * (matrix.shape[1] - 1), dtype="int8"),
                (np.repeat(matrix[:, 0], matrix.shape[1] - 1), matrix[:, 1:].ravel()),
            ),
            shape=(n, n),
        )
        return connected_components(links, directed=False, return_labels=False) == 1

    return dict(
        overlap_across_services=bool(coupled(a["service"]) and coupled(a["requirements"])),
        heterogeneous_positive_prices=bool(np.min(a["price"]) > 0 and np.ptp(a["price"]) > 0.1),
        multiple_routes_to_service=bool(np.mean(np.diff(cover.indptr)) >= 3),
        joint_events=bool(np.mean(np.diff(events.indptr)) >= 3),
        probability_tradeoff=bool(
            a["mass"].min() < d["epsilon"]
            and a["mass"].max() < 1 - d["epsilon"]
            and np.isclose(a["mass"].sum(), 1)
        ),
    )


PROBLEM = "P0432"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "340004", "--paired-service-districts": None, "--exact-out": None}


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
