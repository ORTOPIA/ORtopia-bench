#!/usr/bin/env python3
"""P0079 · 加工时间不确定时的机器指派与作业排程

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    scen, m, n, horizon = (4, 2, 5, 18) if small else (106, 4, 12, 42) if medium else (6000, 4, 12, 42)
    release = rng.integers(0, 6 if small else 17, n)
    release[0] = 0
    release[-1] = 5 if small else 16
    capacity = rng.integers(2, 5, m)
    use = np.vstack([rng.integers(1, k + 1, n) for k in capacity])
    use[:, :2] = 1
    use[:, -1] = capacity
    # Job-specific and scenario-specific processing times are not scaled copies.
    normal = rng.integers(1, 4 if small else 6, (m, n))
    shock = rng.integers(0, 4 if small else 8, (scen, m, n))
    time = normal[None, :, :] + shock
    probability = rng.uniform(0.7, 1.4, scen)
    probability /= probability.sum()
    return dict(
        model_scope="原模型内变参",
        last_start=horizon,
        paper_difference="保留跨情景机器指派、非抢占作业、释放时刻、异质资源用量与机器容量，最小化各情景完工时间的加权和。按实际加工区间记录占用；最后允许的开始时刻以后仅有作业离开。",
    ), dict(
        release=release,
        capacity=capacity,
        use=use,
        processing=time.astype("i2"),
        probability=probability,
    )


def structure(d, a):
    t = a["processing"]
    s, m, n = t.shape
    cap = a["capacity"]
    use = a["use"]
    proportional = (t[1:].astype("i4") * t[0, 0, 0] == t[0].astype("i4") * t[1:, 0, 0, None, None]).all(
        axis=(1, 2)
    )
    return dict(
        heterogeneous_releases=bool(np.ptp(a["release"]) > 0),
        independent_processing_histories=bool(
            not np.any(proportional) and len(np.unique(t.reshape(s, -1), axis=0)) == s
        ),
        simultaneous_and_exclusive_jobs=bool(
            np.all(use[:, :2].sum(axis=1) <= cap) and np.all(use[:, -1] == cap)
        ),
        binding_resource_if_all_released_jobs_start=bool(np.all(use.sum(axis=1) > cap)),
        changing_fastest_machine=bool(np.any(np.ptp(np.argmin(t, axis=1), axis=0) > 0)),
        serial_balanced_assignment_feasible=bool(
            a["release"].max() + ((n + m - 1) // m - 1) * t.max() <= d["last_start"]
        ),
    )


PROBLEM = "P0079"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--scenarios": "10001"}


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
