#!/usr/bin/env python3
"""P0198 · 按内部短路径划分网络群组

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n = 17 if small else 4093 if medium else 1_000_019
    # Connected random recursive tree, random chords and one shared neighborhood.
    # Shuffle the rows so that no prefix is reserved for a spanning subgraph.
    nodes=np.arange(1,n,dtype="i4")
    parent=rng.integers(0,nodes,dtype="i4")
    parent[:11]=0
    chords=rng.integers(0,n,size=(n,2),dtype="i4")
    chords=chords[chords[:,0]!=chords[:,1]]
    edges=np.vstack((np.c_[parent,nodes],chords))
    relabel=rng.permutation(n).astype("i4")
    edges=np.unique(np.sort(relabel[edges],axis=1),axis=0)
    rng.shuffle(edges)
    return dict(
        model_scope="完整 s-club 集合划分",
        vertices=n,
        s=int(rng.choice([2,3])),
        paper_difference="使用一个连通的无向合成图，递归生成树、共享邻域和随机附加边共同决定直径。保留全部可行诱导子图和每个顶点的覆盖等式。",
    ), dict(edges=edges)


def neighbors(d, a):
    n = d["vertices"]
    e = a["edges"]
    node = e.T.ravel()
    other = e[:, ::-1].T.ravel()
    degree = np.bincount(node, minlength=n)
    ix = np.argsort(node, kind="stable")
    row = node[ix]
    slot = np.arange(len(row)) - np.repeat(np.cumsum(degree) - degree, degree)
    table = np.full((n + 1, int(degree.max())), n, dtype="i4")
    table[row, slot] = other[ix]
    return table


def structure(d, a):
    n = d["vertices"]
    e = a["edges"]
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    graph=coo_matrix((np.ones(len(e),dtype='u1'),e.T),shape=(n,n))
    deg=np.bincount(e.ravel(),minlength=n)
    return dict(connected=connected_components(graph,directed=False,return_labels=False)==1,
                high_degree_hub=deg.max()>=11, varied_degree=np.ptp(deg)>0, cycles=len(e)>n)


PROBLEM = "P0198"
EXTENSION = False
SCOPE = "完整 s-club 集合划分"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1000001"}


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
