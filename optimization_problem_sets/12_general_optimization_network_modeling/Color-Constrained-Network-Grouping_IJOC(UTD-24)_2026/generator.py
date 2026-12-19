#!/usr/bin/env python3
"""P0435 · 选择颜色不重复的连通群组及其边界

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy import sparse
from scipy.sparse.csgraph import connected_components
from scipy.sparse.csgraph import minimum_spanning_tree
import numpy as np


def geometry(rng, small, medium=False):
    if small:
        blocks, regions, colors, side = [], [], [], []
        left, right = [], []
        N = 0
        # Random backbone on several communities, with optional chords.
        # Two randomly attached peripheral sets certify different viable
        # cut values. Other communities can have larger cuts and repeated
        # colors; the hidden partition is not needed for verification.
        groups=int(rng.integers(4,7))
        palette=int(rng.integers(17,29))
        for i in range(groups):
            p,q = rng.integers(5,9,2)
            x,y = N+np.arange(p), N+p+np.arange(q)
            left.append(x); right.append(y)
            mask=rng.random((p,q))<rng.uniform(.62,.93)
            for mat in (mask,mask.T):
                for row in mat:
                    if row.sum()<4:
                        row[rng.choice(np.flatnonzero(~row),4-int(row.sum()),replace=False)]=True
            j,k=np.where(mask)
            blocks.append(np.column_stack((x[j],y[k])))
            N += p+q
            regions.extend([i]*(p+q))
            colors.extend(rng.choice(palette,size=p+q,replace=i>=2 and rng.random()<.32))
            side.extend([0]*p + [1]*q)
        pairs={(i,int(rng.integers(2,i))):int(rng.integers(1,6)) for i in range(3,groups)}
        for i in range(3,groups):
            for j in range(2,i):
                if rng.random()<.24:
                    pairs[i,j]=int(rng.integers(1,6))
        for leaf,b in enumerate(rng.choice([1,2,3],2,replace=False)):
            pairs[leaf,int(rng.integers(2,groups))]=int(b)
        for (i,j),width in pairs.items():
            candidates=[(u,v) for u in left[i] for v in right[j]]
            candidates.extend((u,v) for u in left[j] for v in right[i])
            blocks.append(np.array(candidates)[rng.choice(len(candidates),width,replace=False)])
    else:
        # Generate a simple two-mode geographic association graph. Sampling regions,
        # fringe flags and coordinates are discarded after generating the graph.
        G = 10 if medium else 28
        sizes = rng.integers(118, 130, G) if medium else rng.integers(484, 525, G)
        palette = int(sizes.max() + 4)
        starts = np.r_[0, np.cumsum(sizes)]
        center = rng.uniform(0, 1, (G, 2))
        blocks = []
        regions = []
        colors = []
        side = []
        gateways = []
        for b, size in enumerate(sizes):
            half = size // 2
            begin = starts[b]
            u = begin + np.arange(half)
            v = begin + np.arange(half, size)
            loc = rng.uniform(-1, 1, (size, 2))
            aff = rng.uniform(0.88, 1, size)
            shoulder = rng.random(size) < 0.09
            aff[shoulder] = rng.uniform(0.56 if medium else 0.32, 0.81, int(shoulder.sum()))
            fringe = rng.choice(size, size=int(rng.integers(1, 4)), replace=False)
            aff[fringe] = rng.uniform(0.013, 0.032, len(fringe))
            gateways.extend((b, begin + k, k < half) for k in fringe)
            dist = ((loc[:half, None, :] - loc[None, half:, :]) ** 2).sum(axis=2)
            p = (0.68 + 0.29 / (1 + dist)) * aff[:half, None] * aff[None, half:]
            x, y = np.nonzero(rng.random(p.shape) < p)
            blocks.append(np.column_stack((u[x], v[y])))
            chosen = rng.choice(palette, size=size, replace=False)
            for k in fringe:
                chosen[k] = chosen[int(rng.choice(np.setdiff1d(np.arange(size), fringe)))]
            for k in fringe:
                if k < half:
                    blocks.append(np.array([[begin + k, rng.choice(v)]]))
                else:
                    blocks.append(np.array([[rng.choice(u), begin + k]]))
            colors.extend(chosen)
            regions.extend([b] * size)
            side.extend([0] * half + [1] * (size - half))
        distance = ((center[:, None] - center[None, :]) ** 2).sum(axis=2)
        np.fill_diagonal(distance, np.inf)
        # Roads in the geographic neighbor graph plus cross-region links: no ring,
        # no uniform cut sizes, and no complete districts.
        tree = minimum_spanning_tree(np.where(np.isfinite(distance), distance, 0)).tocoo()
        pairs = {tuple(sorted((int(i), int(j)))) for i, j in zip(tree.row, tree.col)}
        for b in range(G):
            for j in np.argsort(distance[b])[:3]:
                pairs.add(tuple(sorted((b, int(j)))))
        for i, j in sorted(pairs):
            level = rng.random()
            if medium:
                # Scale inter-region links with local degree to keep cuts competitive.
                count = (
                    int(rng.integers(1, 4))
                    if level < 0.82
                    else int(rng.integers(5, 11) if level < 0.95 else rng.integers(16, 32))
                )
            else:
                count = (
                    int(rng.integers(2, 9))
                    if level < 0.82
                    else int(rng.integers(16, 43) if level < 0.95 else rng.integers(65, 130))
                )
            for _ in range(count):
                a, b = (i, j) if rng.random() < 0.5 else (j, i)
                blocks.append(
                    np.array(
                        [
                            [
                                rng.integers(starts[a], starts[a] + sizes[a] // 2),
                                rng.integers(starts[b] + sizes[b] // 2, starts[b + 1]),
                            ]
                        ]
                    )
                )
        for b, k, left in gateways:
            neighbor = int(rng.choice(np.argsort(distance[b])[:3]))
            mid = starts[neighbor] + sizes[neighbor] // 2
            other = (
                rng.integers(mid, starts[neighbor + 1]) if left else rng.integers(starts[neighbor], mid)
            )
            blocks.append(np.array([[k, other]]))
        N = int(starts[-1])
    ids = rng.permutation(N).astype("int32")
    edges = np.sort(ids[np.vstack(blocks)], axis=1)
    edges = np.unique(edges, axis=0)
    labels = np.empty(N, dtype="int32")
    labels[ids] = colors
    parts = np.empty(N, dtype="int8")
    parts[ids] = side
    zones = np.empty(N, dtype="int32")
    zones[ids] = regions
    return (
        dict(
            vertices=N,
            objective="maximize number of edges crossing the selected colorful component boundary",
            edge_connectivity="undirected unit capacities; empty, singleton or disconnected sets have connectivity zero",
            paper_difference="Synthetic irregular bipartite geographic association network. The two original forest witnesses are recovered from the two connected sides. Formula (18h) uses strict induced edge connectivity greater than the selected cut.",
        ),
        dict(edge=edges, color=labels, mode=parts),
        zones,
    )


def _draw(rng, small, medium=False):
    d, a, _ = geometry(rng, small, medium)
    return d, a


def adjacency(d, a):
    e = a["edge"]
    n = d["vertices"]
    return sparse.csr_matrix(
        (np.ones(len(e) * 2, dtype="int32"), (e.T.ravel(), e[:, ::-1].T.ravel())), shape=(n, n)
    )


def structure(d, a):
    graph = adjacency(d, a)
    degree = np.diff(graph.indptr)
    return dict(
        # Each edge contributes a cut variable and multiple incidence rows.
        cut_scale=d["vertices"] < 10_000 or 2 * d["vertices"] + len(a["edge"]) + 1 > 1_000_000,
        simple_connected_graph=bool(
            np.all(a["edge"][:, 0] < a["edge"][:, 1])
            and graph.nnz == 2 * len(a["edge"])
            and connected_components(graph, directed=False, return_labels=False) == 1
        ),
        triangle_free_no_six_cliques=bool(
            np.all(a["mode"][a["edge"][:, 0]] != a["mode"][a["edge"][:, 1]])
        ),
        variable_degrees=bool(np.ptp(degree) > 0),
        repeated_colors=bool(np.bincount(a["color"]).max() > 1),
        no_supplied_partition_or_forest=set(a) == {"edge", "color", "mode"},
    )


PROBLEM = "P0435"
EXTENSION = False
SCOPE = "彩色连通分量子问题式 (18a–h)"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "1000000", "--color-district-ring": None}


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
