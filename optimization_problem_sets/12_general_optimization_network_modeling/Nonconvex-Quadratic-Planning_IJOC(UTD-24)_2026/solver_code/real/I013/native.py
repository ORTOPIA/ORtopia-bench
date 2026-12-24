"""Solve the two-group collaboration model heuristically and serialize PMR corners."""
from __future__ import annotations

import gzip
import hashlib
import json
from fractions import Fraction
from pathlib import Path


import numpy as np
from scipy.sparse import coo_matrix


PROBLEM = Path(__file__).resolve().parents[3]
DATA = PROBLEM / "数据实例" / "I013"
RESULT = PROBLEM / "求解结果" / "I013"
SEED = 19713


def sha256(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


class Level:
    """Loop contributions count toward weighted degree but never toward cut changes."""

    def __init__(self, label, degree, edges, m):
        self.label = label
        self.m = m
        self.degree = np.zeros(int(label.max()) + 1, dtype=np.int64)
        np.add.at(self.degree, label, degree)
        left, right = label[edges[:, 0]], label[edges[:, 1]]
        external = left != right
        left, right = left[external], right[external]
        row, col = np.r_[left, right], np.r_[right, left]
        self.csr = coo_matrix((np.ones(len(row), dtype=np.int64), (row, col)),
                              shape=(len(self.degree), len(self.degree))).tocsr()
        self.neighbor_weight = np.asarray(self.csr.sum(axis=1)).ravel()

    def optimize(self, x, rng):
        x = x.copy()
        m = self.m
        v = int(self.degree @ x)
        neighbor_on = self.csr @ x
        indptr, indices, weights = self.csr.indptr, self.csr.indices, self.csr.data
        cut = int(neighbor_on[x == 0].sum())
        value = v * (v - 2 * m) + 2 * m * cut
        moves = 0
        while True:
            previous_moves = moves
            for i in rng.permutation(len(x)):
                sign = 1 - 2 * int(x[i])
                dv = sign * int(self.degree[i])
                dc = sign * (int(self.neighbor_weight[i]) - 2 * int(neighbor_on[i]))
                delta = dv * (2 * v - 2 * m + dv) + 2 * m * dc
                if delta < 0:
                    v += dv
                    value += delta
                    cut += dc
                    x[i] ^= 1
                    where = slice(indptr[i], indptr[i + 1])
                    neighbor_on[indices[where]] += sign * weights[where]
                    moves += 1
            if moves == previous_moves:
                return value, x, moves


def balance_components(x, degree, components, m):
    # Complementing a connected component preserves every cut edge. Exact
    # subset sum selects component orientations with minimum volume imbalance.
    base = 0
    options = []
    history = [1]
    for nodes in components:
        on_volume = int(degree[nodes] @ x[nodes])
        off_volume = int(degree[nodes].sum()) - on_volume
        base += min(on_volume, off_volume)
        difference = abs(on_volume - off_volume)
        options.append((nodes, difference, on_volume <= off_volume))
        history.append(history[-1] | (history[-1] << difference))
    target = m - base
    # Complement symmetry guarantees a closest achievable sum at or below target.
    best = (history[-1] & ((1 << (target + 1)) - 1)).bit_length() - 1
    if target - best >= abs(int(degree @ x) - m):
        return x, False
    balanced = x.copy()
    for (nodes, difference, currently_lower), prior in zip(reversed(options), reversed(history[:-1])):
        choose_lower = bool((prior >> best) & 1)
        if currently_lower != choose_lower:
            balanced[nodes] ^= 1
        if not choose_lower:
            best -= difference
    if best != 0:
        raise ValueError("Component orientation reconstruction failed")
    return balanced, True


