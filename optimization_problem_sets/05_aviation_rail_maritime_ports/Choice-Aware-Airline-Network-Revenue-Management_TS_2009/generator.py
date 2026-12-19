#!/usr/bin/env python3
"""P0450 · 航空公司座位估值与订票收益估计问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import product
import numpy as np


def catalog(rng, small, medium=False):
    c = np.array([2, 2, 3] if small else [3, 2, 3] if medium else [3, 2, 3, 3, 4])
    m = len(c)
    routes = [np.eye(m, dtype=int)[i] * k for i in range(m) for k in range(1, c[i] + 1)]
    for i in range(m):
        for j in range(i + 1, m):
            edge = np.zeros(m, dtype=int)
            edge[[i, j]] = 1
            routes.append(edge)
    # Multi-seat and nonlocal resource bundles.
    cvec=c
    routes.extend([np.full(len(cvec),2,dtype=int)])
    for _ in range(len(cvec)*2):
        use=rng.integers(0,cvec+1)
        if np.count_nonzero(use)>=2 and not any(np.array_equal(use,x) for x in routes):
            routes.append(use)
    A = np.array(routes)
    fare = rng.uniform(54, 185, len(A)) * np.sqrt(A.sum(axis=1))
    weight = rng.uniform(0.25, 2.2, len(A))
    return (
        dict(
            periods=9 if small else 101,
            arrival=float(rng.uniform(0.33, 0.55)),
            outside=float(rng.uniform(2.0, 3.5)),
            model_scope="Zhang and Adelman (2009), affine D1 (6)-(7), solved via its LP dual.",
            paper_difference="Fixed MNL input probabilities are one admissible choice model. Outside attraction normalizes the no-purchase event. Product and party routes use the stated integer resource matrix. The dual optimal value is the paper affine approximation; it is not a certified optimal revenue for the exact policy problem.",
        ),
        dict(capacity=c, incidence=A, fare=fare, attraction=weight),
    )


def _draw(rng, small, medium=False):
    d, a = catalog(rng, small, medium)
    d["arrival_model"]="choice"
    # Finite mixture of MNL customer classes, same outside option.
    a["class_attraction"]=np.vstack((a["attraction"],rng.uniform(.25,2.2,(2,len(a["fare"])))))
    a["class_weight"]=rng.dirichlet(np.ones(3))
    d["paper_difference"]="Affine D1 using the class-weighted sum of three MNL class choice probabilities."
    return d, a


def check_catalog(d, a):
    A = a["incidence"]
    c = a["capacity"]
    w = a["attraction"]
    outside = d["outside"]
    return dict(
        shared_through_itineraries=bool(len(c) >= 2 and np.any((A > 0).sum(axis=1) >= 2)),
        scarce_multiple_seats=bool(np.min(c) > 1),
        each_inventory_increment_changes_available_menu=all(
            (
                np.any(np.all(A == np.eye(len(c), dtype=int)[i] * k, axis=1))
                for i in range(len(c))
                for k in range(1, c[i] + 1)
            )
        ),
        choice_substitution=bool(
            np.all(w > 0) and w[0] / (outside + w[0] + w[1]) < w[0] / (outside + w[0])
        ),
        distinct_attractions_and_fares=bool(
            len(np.unique(w)) == len(w) and len(np.unique(a["fare"])) == len(w)
        ),
        stationary_arrivals_with_no_purchase=bool(0 < d["arrival"] < 1 and outside > 0),
    )


def graph(a):
    c = a["capacity"]
    A = a["incidence"]
    states = np.array(list(product(*(range(i + 1) for i in c))), dtype="i4")
    owner, ticket = np.nonzero(np.all(states[:, None, :] >= A[None, :, :], axis=2))
    child = np.ravel_multi_index((states[owner] - A[ticket]).T, c + 1)
    first = np.searchsorted(owner, np.arange(len(states) + 1))
    depth = np.full(len(states), np.iinfo("i4").max, dtype="i4")
    depth[-1] = 0
    # A purchased ticket strictly reduces the mixed-radix inventory index.
    for s in range(len(states) - 1, -1, -1):
        if depth[s] < len(states):
            np.minimum.at(depth, child[first[s] : first[s + 1]], depth[s] + 1)
    return states, owner, ticket, child, depth


def structure(d, a):
    checks = check_catalog(d, a)
    depth = graph(a)[-1]
    checks["multiple_inventory_transitions"] = bool(1 < depth.max() < d["periods"])
    return checks


PROBLEM = "P0450"
EXTENSION = False
SCOPE = "Exact finite-horizon booking control under full physical inventory-state probability flow"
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
