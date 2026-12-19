#!/usr/bin/env python3
"""P0049 · 考虑噪声与串扰的量子位逐层布局

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
from scipy.sparse.csgraph import shortest_path
import numpy as np


def _draw(rng, smoke, medium=False):
    H,q,T = (10,8,9) if smoke else (16,12,18) if medium else (36,30,80)
    ring=rng.permutation(H)
    edges=np.column_stack([ring,np.roll(ring,1)])
    # Disjoint random shortcuts keep maximum degree at most three.
    chords=rng.permutation(H)[:2*(H//3)].reshape(-1,2)
    edges=np.unique(np.sort(np.vstack([edges,chords]),axis=1),axis=0)
    arcs=np.vstack((edges,edges[:,::-1])).astype("i4")
    gates=np.stack([rng.permutation(q).reshape(-1,2) for _ in range(T)])
    gate_count=rng.integers(q//4,q//2+1,T)
    gate_count[:2]=[q//2,q//2-1]
    gates[np.arange(q//2)>=gate_count[:,None]]=-1
    # Each concurrent gate and each occupied neighboring site contributes
    # once. Ratios are seeded synthetic hardware calibrations.
    cross = []
    for e, (i, j) in enumerate(arcs):
        adjacent = np.unique(arcs[(arcs[:, 0] == i) | (arcs[:, 0] == j), 1])
        cross.extend((e, k) for k in adjacent if k != i and k != j)
    return (
        dict(
            model_scope="原模型内变参",
            logical=q,
            hardware=H,
            layers=T,
            tradeoff=0.63,
            paper_difference="逻辑位随规模增长，自由选择固定硬件子图。各层前 gate_count 个条目为不相交双位门，负号为填充，保留全图移动距离、各向门误差和邻位串扰。硬件校准比取自合成输入。",
            equivalent_rows="For each gate, arc and adjacent site, sum_q w[q,k]*z equals occupied[k]*z. Occupied is the chosen common hardware support. Movement variables have one-hot marginals, hence are automatically binary.",
        ),
        dict(
            arcs=arcs,
            gates=gates,
            gate_count=gate_count,
            site_noise=rng.uniform(0.12, 1.3, H),
            arc_noise=rng.uniform(0.3, 2.8, len(arcs)),
            cross=np.array(cross, dtype="i4"),
            ratio=rng.uniform(1.04, 2.4, len(cross)),
        ),
    )


def distances(d, a):
    e = a["arcs"]
    graph = sparse.csr_matrix((np.ones(len(e)), e.T), shape=(d["hardware"], d["hardware"]))
    return shortest_path(graph, directed=True, unweighted=True)


def structure(d, a):
    counts = np.zeros((d["logical"], d["logical"]), bool)
    g = a["gates"].reshape(-1, 2)
    g=g[(g>=0).all(axis=1)]
    counts[g[:, 0], g[:, 1]] = True
    # If one logical is paired with more distinct partners than the maximum
    # hardware degree, a single immutable placement cannot execute every gate.
    hardware_degree = np.bincount(a["arcs"][:, 0])
    movable = (counts | counts.T).sum(axis=1)
    return dict(
        layerwise_disjoint=bool(all(np.unique(layer[layer>=0]).size==np.sum(layer>=0) for layer in a["gates"])),
        coupling_changes=bool(np.unique(np.sort(g, axis=1), axis=0).shape[0] > d["logical"] // 2),
        movable_hardware_support=bool(
            d["hardware"] > d["logical"] and np.isfinite(distances(d, a)).all()
        ),
        positive_heterogeneous_crosstalk=bool(a["ratio"].min() > 1 and np.ptp(a["ratio"]) > 0.3),
        nonstatic_large_layout=bool(movable.max() > hardware_degree.max()),
    )


PROBLEM = "P0049"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "62501"}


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
