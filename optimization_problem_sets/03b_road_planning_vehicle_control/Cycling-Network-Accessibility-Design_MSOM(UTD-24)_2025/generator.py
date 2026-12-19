#!/usr/bin/env python3
"""P0429 · 选择交通路段与节点改善以提高可达性

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
from scipy.sparse.csgraph import dijkstra
import numpy as np


def _draw(rng, smoke, medium=False):
    side = 3 if smoke else 8 if medium else 16
    n = side**2
    grid = np.arange(n).reshape(side, side)
    h = np.column_stack((grid[:, :-1].ravel(), grid[:, 1:].ravel()))
    v = np.column_stack((grid[:-1, :].ravel(), grid[1:, :].ravel()))
    base = np.vstack((h, h[:, ::-1], v, v[:, ::-1]))
    diagonal = np.column_stack((grid[:-1, :-1].ravel(), grid[1:, 1:].ravel()))
    flip = rng.random(len(diagonal)) < 0.5
    diagonal[flip] = np.column_stack((grid[1:, :-1].ravel(), grid[:-1, 1:].ravel()))[flip]
    candidate = np.vstack((diagonal, diagonal[:, ::-1]))
    # Preserve a bidirectional spanning tree and vary the remaining
    # directed streets. Candidate additions may span several blocks.
    backbone=np.vstack((h,v[::side]))
    tree={tuple(x) for x in backbone}
    base=np.array([x for x in base if tuple(x) in tree or tuple(x[::-1]) in tree or rng.random()<.48])
    long=np.array([(i,j) for i in range(n) for j in range(n)
                   if max(abs(i//side-j//side),abs(i%side-j%side))>1])
    candidate=np.vstack((candidate,long[rng.choice(len(long),side,replace=False)]))
    q = 8 if smoke else 120 if medium else 923
    packed = rng.choice(n * (n - 1), q, replace=False)
    o = packed // (n - 1)
    de = packed % (n - 1)
    de += de >= o
    active = np.unique(candidate)
    link_cost = rng.uniform(4, 12, len(candidate))
    node_cost = rng.uniform(2, 6, len(active))
    return dict(
        model_scope="原模型内变参",
        nodes=n,
        base_edges=len(base),
        side=side,
        paper_difference="原双预算骑行网络设计使用双向骨干与单向街段混合的街网和跨街区候选边，保留候选路口的逐边通行限制。不同起讫点共用同一份边与节点投资决策。",
        edge_budget=0.34 * float(link_cost.sum()),
        node_budget=0.38 * float(node_cost.sum()),
        beta=[0.007, 0.016],
        breakpoint=3.0 if smoke else 7.0 if medium else 14.0,
    ), dict(
        edges=np.vstack((base, candidate)).astype("i4"),
        time=np.r_[rng.uniform(1.35, 1.9, len(base)), rng.uniform(0.65, 1.25, len(candidate))],
        zones=active.astype("i4"),
        od=np.column_stack((o, de)).astype("i4"),
        weight=rng.uniform(0.6, 2.5, q),
        edge_cost=link_cost,
        node_cost=node_cost,
    )


def crossing(d, a):
    cand = a["edges"][d["base_edges"] :]
    incoming = []
    other = []
    zone = []
    for z, node in enumerate(a["zones"]):
        entered = np.flatnonzero(cand[:, 1] == node)
        incident = np.flatnonzero(np.any(cand == node, axis=1))
        for e in entered:
            # The e==f case follows already from y_e<=x_e and z>=0.
            neighbors = incident[incident != e]
            incoming.extend([e] * len(neighbors))
            other.extend(neighbors)
            zone.extend([z] * len(neighbors))
    return tuple(np.asarray(x, dtype="i4") for x in (incoming, other, zone))


def structure(d, a):
    n = d["nodes"]
    base = d["base_edges"]
    o, de = a["od"].T

    def travel(k):
        e = a["edges"][:k]
        graph = sparse.csr_matrix((a["time"][:k], (e[:, 0], e[:, 1])), shape=(n, n))
        return dijkstra(graph, directed=True)[o, de]

    original = travel(base)
    built = travel(len(a["time"]))
    return dict(
        all_od_distinct=bool(len(np.unique(a["od"], axis=0)) == len(o)),
        multiple_routes=bool(np.all(np.isfinite(original)) and np.mean(built < original - 1e-6) > 0.25),
        breakpoint_relevant=bool(np.any(original > d["breakpoint"]) and np.any(built < d["breakpoint"])),
        shared_investment=bool(
            len(crossing(d, a)[0]) > len(a["edge_cost"])
            and 0 < d["edge_budget"] < a["edge_cost"].sum()
            and 0 < d["node_budget"] < a["node_cost"].sum()
        ),
    )


PROBLEM = "P0429"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "722"}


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
