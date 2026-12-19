#!/usr/bin/env python3
"""P0542 · Robust-Initial-Configuration-Under-Switching

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from itertools import product
from math import prod

import numpy as np


def _last_depth(scales, budgets):
    """Bound all longer products on the unit box using unit resource row sums."""
    rho = max(scales)
    if not (0 < min(scales) <= rho < 1 and budgets.min() > 0):
        raise ValueError("Strict contractions and positive budgets required")
    floor = float(budgets.min())
    depth = 0
    while rho ** (depth + 1) >= floor:
        depth += 1
    return depth


def _draw(rng, smoke, medium=False):
    n = 96 if smoke else 4099 if medium else 1_000_003
    ring = rng.permutation(n).astype("i4")
    groups = ring[(np.arange(0, n, 2)[:, None] + np.arange(4)) % n]
    # Dyadic weights make every row sum exactly one, including its stored form.
    raw = rng.uniform(0.83, 1.17, groups.shape)
    weights = np.rint(raw * (16384 / raw.sum(axis=1, keepdims=True)))
    weights[:, -1] = 16384 - weights[:, :-1].sum(axis=1)
    weights /= 16384
    # Draw the dynamics and budgets independently of the eventual cutoff.
    # No word length is imposed on the underlying arbitrary-switching problem.
    scales = [float(rng.uniform(0.810, 0.893)), float(rng.uniform(0.736, 0.804))]
    rng.shuffle(scales)
    floor = float(rng.uniform(0.477, 0.505))
    budget = rng.uniform(floor, floor + rng.uniform(0.184, 0.210), len(groups))
    return dict(
        model_scope="原模型内变参",
        dimension=n,
        scales=scales,
        max_checked_length=_last_depth(scales, budget),
        paper_difference="按原式选择初始状态，对任意次序及长度的模式切换满足安全域。输入采用两个非交换的收缩置换与交叠资源行。依每份输入推导安全尾部，并检验最后一个必查深度确实会排除较短轨迹允许的点。",
        safety_polytope="0 <= x_i <= 1, sum_j weight[r,j]*x[group[r,j]] <= budget[r].",
        infinite_horizon_certificate="Let rho=max(scales) and H=max_checked_length. Each mode is a nonnegative scaled permutation. Every row has unit weight sum. For every k>H the row value is at most rho^k <= rho^(H+1) < min(budget).",
    ), dict(
        group=groups,
        weights=weights,
        budget=budget,
        benefit=rng.uniform(0.4, 2.3, n),
        permutation=np.stack([rng.permutation(n), rng.permutation(n)]).astype("i4"),
    )


def mapped(groups, permutation, word):
    """Pull a resource row back through a word listed in chronological order."""
    for mode in reversed(word):
        groups = permutation[mode][groups]
    return groups


def _exclusion(d, a, inverse, incident, depth, mixed=False):
    """Find a state passing all shorter words and violating a length-depth word.

    The state has only four nonzero coordinates. For each shorter word we
    propagate this support through inverse permutations and check every
    incident resource row. Other rows have zero load. No point is published.
    """
    g, w, b, perm = (a[k] for k in ("group", "weights", "budget", "permutation"))
    scales = d["scales"]
    cheapest = np.argpartition(b, 11)[:12]
    words = product(range(len(scales)), repeat=depth)
    for word in words:
        if mixed and len(set(word)) == 1:
            continue
        factor = prod(scales[k] for k in word)
        for row in cheapest:
            if factor <= b[row] + 1e-7:
                continue
            selected = mapped(g[row], perm, word)
            support = selected[None, :]
            scale = np.ones(1)
            for level in range(depth):
                rows = incident[:, support].transpose(1, 0, 2).reshape(len(support), -1)
                # Missing incidences use -1. Checking that extra real row is safe.
                occupied = (g[rows, :, None] == support[:, None, None, :]).any(axis=-1)
                loads = (w[rows] * occupied).sum(axis=-1) * scale[:, None]
                if np.any(loads > b[rows] - 1e-9):
                    break
                if level + 1 < depth:
                    support = inverse[:, support].reshape(-1, 4)
                    scale = (np.asarray(scales)[:, None] * scale).ravel()
            else:
                return word, int(row), selected
    return None


def structure(d, a):
    g, w, b, perm = (a[k] for k in ("group", "weights", "budget", "permutation"))
    scales, n = d["scales"], d["dimension"]
    indices = np.arange(n, dtype="i4")
    inverse = np.full_like(perm, -1)
    for p, inv in zip(perm, inverse):
        inv[p] = indices
    if np.any(inverse < 0):
        raise ValueError("Each mode must be a permutation")
    # Ring construction has at most one incident row per column and site.
    incident = np.full((4, n), -1, dtype="i4")
    row_ids = np.arange(len(g), dtype="i4")
    for col, ids in enumerate(g.T):
        incident[col, ids] = row_ids
        if not np.array_equal(incident[col, ids], row_ids):
            raise ValueError("Duplicate resource incidence in a ring column")
    depth = _last_depth(scales, b)
    if depth < 3 or d["max_checked_length"] != depth:
        raise ValueError("Need at least three effective switches and a valid tail bound")
    return dict(
        two_switches_add_new_constraints=_exclusion(d, a, inverse, incident, 2, mixed=True) is not None,
        mixed_sequence_beyond_two=_exclusion(d, a, inverse, incident, 3, mixed=True) is not None,
        last_depth_is_essential=_exclusion(d, a, inverse, incident, depth) is not None,
        modes_do_not_commute=bool(np.any(perm[0][perm[1]] != perm[1][perm[0]])),
        every_coordinate_affects_safety_and_objective=bool(
            np.all(np.any(incident >= 0, axis=0)) and a["benefit"].min() > 0
        ),
        infinite_tail_safe=bool(
            max(scales) ** (depth + 1) < b.min() - 1e-9
            and np.all(w > 0)
            and np.all(w.sum(axis=1) == 1)
            and b.max() < min(scales)
        ),
    )


PROBLEM = "P0542"
EXTENSION = False
SCOPE = "原模型内变参"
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
