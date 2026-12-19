#!/usr/bin/env python3
"""P0075 · 多资源协同作业排程

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    n, per_kind, flexible = (12, 3, 2) if small else (157, 6, 2) if medium else (1830, 8, 3)
    # Two machine alternatives, two staff alternatives and a cross-trained
    # resource able to fill either role, but not both roles of one operation.
    machine = np.argsort(rng.random((n, per_kind)), axis=1)[:, :2]
    staff = per_kind + np.argsort(rng.random((n, per_kind)), axis=1)[:, :2]
    shared = (2 * per_kind + rng.integers(flexible, size=n))[:, None]
    options = np.column_stack((machine, staff, shared))
    duration = rng.integers(2, 17, (n, 5))
    duration[:, 4] = rng.integers(1, 9, n)
    lengths=rng.integers(4,9,n)
    job=np.repeat(np.arange(n),lengths)[:n]
    dag=[]
    for j in np.unique(job):
        ops=np.flatnonzero(job==j)
        if len(ops)<4:
            dag.extend(zip(ops,ops[1:]))
            continue
        dag.extend([(ops[0],ops[1]),(ops[0],ops[2]),(ops[1],ops[3]),(ops[2],ops[3])])
        for i in range(4,len(ops)):
            dag.extend((p,ops[i]) for p in rng.choice(ops[:i],rng.integers(1,3),replace=False))
    # role_options[i,j,k] allows option column k for role j of operation i.
    roles=np.zeros((n,3,5),bool)
    roles[:,0,[0,4]]=True
    roles[:,1,[2,4]]=True
    roles[:,0,1]=rng.random(n)<.74
    roles[:,1,3]=rng.random(n)<.7
    teach=rng.random(n)<.48
    teach[:2]=[True,False]
    roles[teach,2,1]=True
    roles[teach,2,3]=True
    roles[teach,2,4]=rng.random(teach.sum())<.35
    return dict(
        model_scope="原模型内变参",
        resource_count=2 * per_kind + flexible,
        paper_difference="每道工序同时要求两到三种岗位，有效岗位由 role_options 中非空行给出，precedence 为直接前序边。通用资源只能填补其中一种，候选资源工时随工序变化。跨作业工序仅在候选资源有交集时建立先后选择，同一对工序共用先后方向。",
    ), dict(options=options, processing=duration, job=job,role_options=roles,precedence=np.array(dag,dtype="i4"))


def pairs(a):
    opts = a["options"]
    mask = np.bitwise_or.reduce(np.where(a["role_options"].any(axis=1),np.left_shift(1, opts),0), axis=1)
    i, j = np.triu_indices(len(opts), 1)
    shared = (mask[i] & mask[j]) != 0
    # Pairs inside a job can also be unordered in a branching DAG.
    keep = shared
    return i[keep].astype("i4"), j[keep].astype("i4"), mask


def structure(d, a):
    opts = a["options"]
    p = a["processing"]
    conflicts = len(pairs(a)[0])
    checks = dict(
        simultaneous_roles=bool(np.all(np.diff(np.sort(opts, axis=1), axis=1) > 0)),
        overlapping_roles=bool(np.any(p[:, 4] < p[:, :4].min(axis=1))),
        processing_depends_on_assignment=bool(np.all(np.ptp(p, axis=1) > 0)),
        nontrivial_precedence=bool(np.unique(a["job"], return_counts=True)[1].max() > 1),
        cross_job_competition=conflicts > 0,
        diverse_resource_menus=bool(len(np.unique(np.sort(opts, axis=1), axis=0)) > 1),
    )
    if len(p) == 1830:
        # A cross-job pair sharing a resource requires an order binary
        # and both directional non-overlap rows.
        checks["large_model_size"] = conflicts > 1_000_000
    return checks


PROBLEM = "P0075"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--free-orders": None, "--size": "712"}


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
