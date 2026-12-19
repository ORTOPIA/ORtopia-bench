#!/usr/bin/env python3
"""P0508 · 按不良事件调整流量分配与激励支付

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

B = 2**20


def _draw(r, smoke, medium=False):
    n, z = (12, 3) if smoke else (4096, 64) if medium else (1048576, 1024)
    width = n // z
    total = 512 * n
    beta = B + (r.permutation(n) * (B // n)).astype("i4")
    # Regional ceilings, expressed as service ticks for a unit flow, can bind
    # at different public histories. Their total exceeds one by construction.
    gap = r.integers(-140, 141, z, dtype="i4")
    base = total // z
    zone = (base * (1080 + gap - (int(gap.sum()) // z)) // 1024).astype("i8")
    d = dict(
        agents=n,
        zones=z,
        agents_per_zone=width,
        flow_ticks=total,
        rho=1,
        lambda_effort=0.25,
        agent_revenue=0.25,
        principal_revenue=6,
        event_cost=1,
        scope="Full infinite-horizon, public Poisson history EIC contract under operational capacity limits.",
        paper_difference="把论文的对称代理人扩展为预防激励系数和承诺上限各异的服务点，增加各点及各服务区每时刻的接纳上限。仍以同一可分资源实施全努力，保留可预测支付、承诺保持、事件后逐人激励、有限责任和上下界。对称边界定理不用于这一扩展，优化允许跨区和跨历史重新分配。",
    )
    a = dict(
        beta_numerator=beta,
        effort_reduction8=r.integers(1, 7, n, dtype="i2"),
        point_capacity_ticks=r.integers(1060, 1951, n, dtype="i2"),
        promise_ceiling_ticks=r.integers(2000, 3701, n, dtype="i2"),
        zone_capacity_ticks=zone,
    )
    return d, a


def zone(d):
    return np.arange(d["agents"], dtype="i4") // d["agents_per_zone"]


def structure(d, a):
    n = d["agents"]
    b = a["beta_numerator"]
    qq = d["flow_ticks"]
    z = zone(d)
    zero_floor = float(b.min() / B - d["agent_revenue"] / d["rho"])
    return dict(
        positive_mandatory_payment_lower=zero_floor > 0,
        heterogeneous_effort_tradeoffs=len(np.unique(b)) == n,
        positive_effort_and_shirking_rates=bool(np.all(a["effort_reduction8"] > 0))
        and d["lambda_effort"] > 0,
        active_points_needed=int(np.ceil(qq / a["point_capacity_ticks"].max())) > 1,
        regional_caps_nonredundant=bool(
            np.any(np.bincount(z, weights=a["point_capacity_ticks"]) > a["zone_capacity_ticks"])
        ),
        single_shared_unit=bool(a["zone_capacity_ticks"].sum() > qq),
        bounded_promises=bool(np.all(a["promise_ceiling_ticks"] > 0)),
    )


PROBLEM = "P0508"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "把论文的对称代理人扩展为预防激励系数和承诺上限各异的服务点，增加各点及各服务区每时刻的接纳上限。仍以同一可分资源实施全努力，保留可预测支付、承诺保持、事件后逐人激励、有限责任和上下界。对称边界定理不用于这一扩展，优化允许跨区和跨历史重新分配。\nFull infinite-horizon, public Poisson history EIC contract under operational capacity limits.\n把原对称代理人扩为异质服务点，增加各点和服务区逐时接纳上限；全努力激励、承诺和共享可分资源仍共同约束合同。"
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
