#!/usr/bin/env python3
"""P0044 · 费用不确定时的事先行动与信息获取安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, K, pool_size = (8, 2, 2) if small else (512, 3, 4) if medium else (32768, 3, 4)
    m = n // 4
    sizes = 3+np.bincount(rng.integers(0,m,m),minlength=m)
    group = rng.permutation(np.repeat(np.arange(m),sizes))
    # Every uncertainty dimension has a neighbour, plus irregular cross-links.
    match = rng.permutation(n).reshape(-1,2)
    edges = rng.integers(0,n,(3*n,2))
    edges = np.vstack((match,edges[edges[:,0]!=edges[:,1]]))
    edges = np.unique(np.sort(edges,axis=1),axis=0)
    upper = rng.uniform(0.78, 1.22, n)
    pair_cap = upper[edges].max(axis=1) + rng.uniform(0.22, 0.57, len(edges)) * upper[edges].min(axis=1)
    cost_row = np.empty((3, 3, n), dtype="i4")
    cost_value = np.empty((3, 3, n))
    for t, (lo, hi) in enumerate(((0.2, 1.3), (0.012, 0.10), (0.78, 2.9))):
        cost_row[t, 0] = rng.permutation(n)
        cost_row[t, 1] = (cost_row[t, 0] + rng.integers(1, n, n)) % n
        shift=(cost_row[t,1]-cost_row[t,0])%n
        extra=rng.integers(1,n-1,n)
        cost_row[t,2]=(cost_row[t,0]+extra+(extra>=shift))%n
        cost_value[t] = rng.uniform(lo, hi, (3, n))
    pools = m // pool_size
    membership = np.array([[rng.permutation(m) // pool_size for _ in range(2)] for family in range(3)])
    high = rng.integers(0, 2, (3, m))
    offset = rng.uniform(0.01, 0.12, (3, 2, m))
    capacity = np.full((2, pools), float(2 * 3 * pool_size))
    for t in range(3):
        for h in range(2):
            np.add.at(capacity[h], membership[t, h], offset[t, h])
    capacity += rng.uniform(0.3, 2.9, (2, pools))
    # Alternating the two choices on Euler circuits of the even-degree
    # bipartite pool graph balances every pool at its midpoint, establishing
    # feasibility. No such decision vector is supplied to the native solver.
    d = dict(
        model_scope="原模型 EC.12 目标不确定、二元两阶段、内生信息的有限维精确重构",
        K=K,
        pool_size=pool_size,
        paper_difference="合成共享成本暴露、可购观测和后续项目选择。非对角不确定集包含相交的两两上限，两组交叉资源池限制三个决策族。每组恰选一项，choice_group 为组号。每个决策族内，选项的 pool_tier 等于 high 时资源消耗为 3+offset，否则为 1+offset。",
    )
    tier=rng.integers(0,2,n)
    order=np.argsort(group)
    left=np.r_[0,np.cumsum(sizes)[:-1]]
    tier[order[left]]=0
    tier[order[left+1]]=1
    return d, dict(
        choice_group=group,
        pool_tier=tier,
        edges=edges,
        upper=upper,
        pair_cap=pair_cap,
        cost_row=cost_row,
        cost_value=cost_value,
        membership=membership,
        high=high,
        offset=offset,
        capacity=capacity,
    )


def structure(d, a):
    n = len(a["upper"])
    e = a["edges"]
    limits = a["upper"][e]
    checks = dict(
        coupled_uncertainty=bool(
            len(e) > n
            and np.all(a["pair_cap"] < limits.sum(axis=1))
            and np.all(a["pair_cap"] > limits.max(axis=1))
        ),
        choices_affect_multiple_costs=bool(np.all(a["cost_row"][:, 0] != a["cost_row"][:, 1])),
        sensing_and_recourse=bool(d["K"] >= 2 and np.min(a["cost_value"][1]) > 0),
        conflicting_pool_demands=bool(
            np.all(a["capacity"] < 3.0 * 3 * d["pool_size"])
            and np.all(a["capacity"] > 2.0 * 3 * d["pool_size"])
        ),
        independent_two_stage_options=bool(n >= 4 and np.unique(a["cost_value"][2]).size == 3 * n),
    )
    if n == 32768:
        # Count unique uncertainty rows
        # before allocating the global and policy-specific dual variables.
        K = d["K"]
        dual = 2 * n + len(e)
        variables = (2 + 5 * K) * n + K + (1 + K) * dual
        # Nine product inequalities and two observation bounds per policy.
        checks["large_model_size"] = min(variables, 11 * K * n) > 1_000_000
    return checks


PROBLEM = "P0044"
EXTENSION = False
SCOPE = "原模型 EC.12 目标不确定、二元两阶段、内生信息的有限维精确重构"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--project-information": None, "--size": "500002"}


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
