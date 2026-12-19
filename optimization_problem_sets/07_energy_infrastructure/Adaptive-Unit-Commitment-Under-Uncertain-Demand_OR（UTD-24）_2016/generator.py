#!/usr/bin/env python3
"""P0168 · 根据已知需求历史调节出力的机组安排

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    B, T = (4, 6) if small else (6, 24) if medium else (8, 104)
    m = 3 * B
    bus = np.repeat(np.arange(B), 3)
    kind = np.tile(np.arange(3), B)
    # Initially offline units are sited separately from the two online
    # technologies. The initial output covers local load on the online pair.
    peakers = np.flatnonzero(kind == 2)
    bus[peakers] = rng.integers(0,B,len(peakers))
    bus[peakers[0]]=bus[peakers[1]]
    t = np.arange(T)[:, None]
    phase = rng.uniform(-0.7, 0.7, B)
    load = (
        rng.uniform(74, 81, B)
        + 18 * np.sin(2 * np.pi * t / max(T, 5) + phase)
        + 5 * np.cos(4 * np.pi * t / max(T, 5) - phase)
    )
    peak = np.tile([71.0, 64.0, 52.0], B) + rng.uniform(-4, 4, m)
    floor = np.tile([11.0, 7.0, 2.0], B) + rng.uniform(-1, 1, m)
    fixed = np.tile([72.0, 138.0, 12.0], B) + rng.uniform(-6, 6, m)
    startup = np.tile([160.0, 115.0, 40.0], B) + rng.uniform(-12, 12, m)
    energy = np.tile([19.0, 38.0, 56.0], B) + np.repeat(rng.uniform(-9, 9, B), 3) + rng.uniform(-2, 2, m)
    up = np.tile([22.0, 32.0, 42.0], B) + rng.uniform(-2, 2, m)
    down = np.tile([23.0, 34.0, 44.0], B) + rng.uniform(-2, 2, m)
    minup = rng.integers(1, min(5, T) + 1, m)
    mindown = rng.integers(1, min(4, T) + 1, m)
    initial = (kind != 2).astype("i4")
    participation = (peak * initial).reshape(B, 3)
    participation /= participation.sum(axis=1)[:, None]
    p0 = (participation * load[0, :, None]).ravel()
    # An invertible, causal shock basis: an innovation affects its own bus,
    # other buses and demand over up to six periods. Every vertex and
    # its opposite are included, not just a single adverse weather trace.
    impact = np.zeros((T * B, T, B))
    for s in range(T):
        for b in range(B):
            r = s * B + b
            other = (b + int(rng.integers(1,B))) % B
            mag = rng.uniform(6, 10)
            impact[r, s, b] = mag
            impact[r, s, other] += rng.uniform(-0.28, 0.28) * mag
            if s + 1 < T:
                impact[r, s + 1, b] = rng.uniform(0.25, 0.65) * mag
                impact[r, s + 1, other] = rng.uniform(-0.20, 0.23) * mag
            if s + 2 < T:
                impact[r, s + 2, b] = rng.uniform(-0.32, 0.26) * mag
            for lag in range(1,min(6,T-s)):
                impact[r,s+lag,(other+1)%B] += rng.uniform(.10,.29)*mag*(.82**lag)
    parent = np.array([-1]+[int(rng.integers(i)) for i in range(1,B)],dtype="i4")
    tree = [(int(parent[j]),j) for j in range(1,B)]
    chords = [(i,j) for i in range(B) for j in range(i+1,B) if i!=parent[j]]
    edges = np.asarray(tree+[chords[q] for q in rng.permutation(len(chords))[:max(2,B//2)]])
    susceptance = rng.uniform(1.5,6.,len(edges))
    incidence = np.eye(B)[edges[:,0]]-np.eye(B)[edges[:,1]]
    weighted = susceptance[:,None]*incidence
    # Symmetric slack convention. For any balanced nodal injection y,
    # incidence.T @ line_shift_factors @ y == y.
    alpha = weighted @ np.linalg.pinv(incidence.T @ weighted, hermitian=True)
    line = rng.uniform(5.5,13.,len(edges))
    desc = dict(
        periods=T,
        buses=B,
        units=m,
        model_scope="Minimize common commitment and startup plus worst-vertex generation cost, over every causal affine dispatch policy and every vertex of the supplied full-dimensional demand polytope.",
        paper_difference="The demand coordinates are centered and expressed in an invertible causal innovation basis. The two signed endpoints for every direction define all extreme points. Compute meshed lossless DC flows using line_shift_factors. The parent array describes only a spanning tree. Absolute-response margins exactly combine inequalities at symmetric vertices; all recourse coefficients, intertemporal ramps and network limits remain. Input costs and demands are synthetic.",
    )
    return desc, dict(
        bus=bus,
        kind=kind,
        load=load,
        impact=impact,
        parent=parent,
        edges=edges,
        susceptance=susceptance,
        line_shift_factors=alpha,
        generator_incidence=(np.arange(B)[:,None]==bus).astype("i1"),
        demand_incidence=np.eye(B,dtype="i1"),
        line=line,
        pmax=peak,
        pmin=floor,
        fixed=fixed,
        startup=startup,
        energy=energy,
        rampup=up,
        rampdown=down,
        startup_ramp=0.78 * peak,
        shutdown_ramp=0.78 * peak,
        minup=minup,
        mindown=mindown,
        initial=initial,
        p0=p0,
    )


def structure(d, a):
    B, T = d["buses"], d["periods"]
    blocks = np.array([a["impact"][t * B : (t + 1) * B, t] for t in range(T)])
    rank = all(np.linalg.matrix_rank(x) == B for x in blocks)
    local = np.bincount(a["bus"],weights=a["pmax"]*a["initial"],minlength=B)
    worst = a["load"] + np.max(np.abs(a["impact"]), axis=0)
    return dict(
        uncertainty_full_dimensional=bool(rank),
        shock_affects_multiple_buses=bool(np.any(np.count_nonzero(a["impact"], axis=2) > 1)),
        shock_persists_across_periods=bool(np.any(np.count_nonzero(a["impact"], axis=1) > 1)),
        meaningful_off_choices=bool(
            np.all(worst < local) and np.all(a["initial"][a["kind"]==2]==0)
        ),
        finite_transfer_limits=bool(np.all((a["line"] > 0) & (a["line"] < a["load"].min()))),
        heterogeneous_commitment_costs=bool(np.ptp(a["fixed"]) > 10 and np.ptp(a["energy"]) > 10),
    )


PROBLEM = "P0168"
EXTENSION = False
SCOPE = "Minimize common commitment and startup plus worst-vertex generation cost, over every causal affine dispatch policy and every vertex of the supplied full-dimensional demand polytope."
DIFFERENCE = ""
RETIRED_OPTIONS = {"--simplex-demand": None, "--size": "86"}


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
