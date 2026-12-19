#!/usr/bin/env python3
"""P0496 · 两家企业的时效性产品两期定价问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    n = 17 if smoke else 4099 if medium else 1_000_003
    rate = (max(1, n // 6) + rng.permutation(n)).astype("<i4")
    mass = rng.integers(3, 49, n, dtype="<i4")
    d = dict(
        signals=n,
        capacity_prior="7/16",
        consumer_valuation="1",
        signal_laws="Conditional on a period-one sale, the public mark s describes the selling firm. Given unconstrained capacity its probability is mass[s]/sum(mass). Given constrained capacity it is mass[s]*likelihood_tick[s]/sum(mass*likelihood_tick). It is observed before second-period pricing. If nobody sells, both firms retain one usable unit in period two.",
        scope="Source two-firm, two-type, two-period Bayesian pricing game with one explicitly labeled extension: a common midgame capacity signal. First and second prices and arbitrary unilateral deviations remain continuous. Each buyer buys a single lowest-priced available unit at any gross price up to one. Symmetric ties randomize all demand equally.",
        paper_difference="Adds an informative public capacity certificate generated only after the shared first sale and before the second auction. Its positive, distinct likelihood ratios enter all shared first-period incentives. The baseline paper has no such disclosure. No equilibrium branch or price-support endpoint is given in the primitives.",
        scalar_reporting="Bounds on the supremum of average ex-ante firm profit among all PBE; individual sequential-best-response proofs are reported separately. The source game itself has vector payoffs.",
    )
    return d, dict(likelihood_tick=rate, mass=mass)


def structure(d, a):
    n = d["signals"]
    return dict(
        informative_signals=bool(
            np.unique(a["likelihood_tick"]).size == n > 1 and np.all(a["likelihood_tick"] > 0)
        ),
        positive_signal_mass=bool(np.all(a["mass"] > 0) and np.ptp(a["mass"]) > 0),
        uncertain_capacity=d["capacity_prior"] not in ("0", "1"),
        free_prices=not any(k in d for k in ("equilibrium_branch", "price_support", "forced_price")),
    )


PROBLEM = "P0496"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Adds an informative public capacity certificate generated only after the shared first sale and before the second auction. Its positive, distinct likelihood ratios enter all shared first-period incentives. The baseline paper has no such disclosure. No equilibrium branch or price-support endpoint is given in the primitives.\nSource two-firm, two-type, two-period Bayesian pricing game with one explicitly labeled extension: a common midgame capacity signal. First and second prices and arbitrary unilateral deviations remain continuous. Each buyer buys a single lowest-priced available unit at any gross price up to one. Symmetric ties randomize all demand equally.\n在两期双寡头定价中，首期成交后、次期出价前新增公开产能信号。其似然比改变共同后验和首期激励。标量界针对所有完美贝叶斯均衡中的事前平均利润上确界。"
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
