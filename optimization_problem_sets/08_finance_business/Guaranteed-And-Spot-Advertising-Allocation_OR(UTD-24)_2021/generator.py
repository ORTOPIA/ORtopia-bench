#!/usr/bin/env python3
"""P0454 · 用户分群广告资源分配与广告活动投放规划问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.stats import binom
import numpy as np


def calibration(n, g):
    # Stable evaluation of the paper's binomial interpolation g(n,Gamma).
    z = (n + g) / 2
    k = np.floor(z)
    return binom.sf(k, n, 0.5) + (1 - z + k) * binom.pmf(k, n, 0.5)


def _draw(rng, small, medium=False):
    viewers, per_g, per_w, ng, nw = (
        (12, 2, 2, 2, 2) if small else (1633, 7, 5, 24, 28) if medium else (35001, 7, 5, 700, 650)
    )

    def targets(degree, per):
        # First cover every contract, then place randomized additional
        # edges. Each row has distinct contracts and may revisit a layer.
        count=degree*per
        z=rng.integers(count,size=(viewers,degree))
        z[:,0]=rng.permutation(viewers)%count
        for j in range(1,degree):
            bad=(z[:,j,None]==z[:,:j]).any(axis=1)
            while bad.any():
                z[bad,j]=rng.integers(count,size=bad.sum())
                bad=(z[:,j,None]==z[:,:j]).any(axis=1)
        z[0,1]=(z[0,0]//per)*per+(z[0,0]+1)%per
        if degree>2:
            z[0,2:]=rng.choice(np.setdiff1d(np.arange(count),z[0,:2]),degree-2,replace=False)
        return z.astype('i4')

    g = targets(per_g, ng)
    w = targets(per_w, nw)
    dg = np.bincount(g.ravel())
    dw = np.bincount(w.ravel())
    mu = rng.uniform(64, 120, viewers)
    unc = mu * rng.uniform(0.10, 0.29, viewers)
    people = rng.integers(100, 580, viewers)
    ed = rng.uniform(0.55, 2.5, w.shape)
    gd = np.clip(rng.uniform(1.05, 1.81, len(dg)) * np.sqrt(dg), 1, dg)
    gr = np.clip(rng.uniform(0.78, 1.53, len(dg)) * np.sqrt(dg), 1, dg)
    glob = float(np.clip(1.44 * np.sqrt(viewers), 1, viewers))
    ceilings = rng.uniform(255, 465, len(dw))
    ceilings[::3] = rng.uniform(20, 55, len(ceilings[::3]))
    return dict(
        model_scope="原论文 ADP-2 线性近似内变参",
        phi=3,
        contracts_per_layer=[ng,nw],
        global_budget=glob,
        global_epsilon=float(calibration(viewers, glob)),
        paper_difference="保留按观众细分市场的交付、稳健覆盖与现货预算约束。逐合同独立确定受众、保量、覆盖要求和不确定预算，逐市场生成受众规模、供应半宽和单价。目标沿用论文 ADP-2 收入近似。",
    ), dict(
        g=g,
        w=w,
        mu=mu,
        unc=unc,
        people=people,
        rate=ed,
        gd=gd,
        gr=gr,
        eps_d=calibration(dg, gd),
        eps_r=calibration(dg, gr),
        demand=rng.uniform(8.5, 14.5, len(dg)) * dg,
        reach=rng.uniform(6.5, 12.5, len(dg)) * dg,
        budget=ceilings * dw * (5 / per_w),
        knots=np.array([0.0, 0.04, 0.12, 0.34, 0.65, 1.0]),
    )


def bands(d, a):
    x = a["knots"]
    mean = a["mu"][:, None]
    width = a["unc"][:, None]
    pop = a["people"][:, None]
    log = np.log1p(np.expm1(d["phi"] * np.log(np.maximum(1.0 - x, 1e-300))) / pop)
    low = -pop * np.expm1((mean - width) * log)
    high = -pop * np.expm1((mean + width) * log)
    midpoint = (low + high) / 2

    def lines(table):
        slope = np.diff(table, axis=1) / np.diff(x)
        return slope, table[:, :-1] - slope * x[:-1]

    return lines(low), lines(midpoint)


def structure(d, a):
    g = a["g"]
    w = a["w"]
    V, deg = g.shape
    ids = np.repeat(np.arange(V), deg)
    j = g.ravel()
    (ml, bl), _ = bands(d, a)
    # A diagnostic uniform share gives a conservative feasible starting level
    # for guarantees. Its values are never passed to the optimizer.
    p = 0.82 / deg
    low_reach = (ml * p + bl).min(axis=1)
    guaranteed = np.bincount(j, weights=(d["phi"] * (a["mu"] - a["unc"]) * p)[ids])
    reach = np.bincount(j, weights=low_reach[ids])

    def overlaps(assignments, per_layer):
        return bool(
            np.any(assignments[:, 0] // per_layer == assignments[:, 1] // per_layer)
            and np.all(np.diff(np.sort(assignments, axis=1), axis=1) > 0)
            and np.ptp(np.bincount(assignments.ravel())) > 0
        )

    return dict(
        overlapping_guaranteed=overlaps(g, d["contracts_per_layer"][0]),
        overlapping_spot=overlaps(w, d["contracts_per_layer"][1]),
        distinct_contract_demands=bool(len(np.unique(a["demand"])) == len(a["demand"])),
        distinct_reach_and_risk=bool(
            len(np.unique(a["reach"])) == len(a["reach"]) and np.ptp(a["gr"]) > 0
        ),
        shared_viewer_supply=bool(deg >= 2 and w.shape[1] >= 2),
        all_spot_budgets_unattainable=bool(
            a["budget"].sum() > d["phi"] * a["mu"] @ a["rate"].max(axis=1)
        ),
        variable_spot_prices=bool(np.all(np.ptp(a["rate"], axis=1) > 0)),
        piecewise_reach_saturates=bool(np.all(np.diff(ml, axis=1) < 0)),
        conservative_feasible_guarantees=bool(
            np.all(guaranteed > a["demand"]) and np.all(reach > a["reach"])
        ),
        calibrated_risk=bool(np.allclose(calibration(np.bincount(j), a["gd"]), a["eps_d"])),
    )


PROBLEM = "P0454"
EXTENSION = False
SCOPE = "原论文 ADP-2 线性近似内变参"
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
