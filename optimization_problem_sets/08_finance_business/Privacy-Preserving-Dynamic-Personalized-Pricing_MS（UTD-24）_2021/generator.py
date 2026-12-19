#!/usr/bin/env python3
"""P0498 · 需求模型、定价决策与收入

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    T = 63 if smoke else 8192 if medium else 1_012_041

    def draw(a, b):
        return rng.integers(a, b + 1, T, dtype="<i4")

    h = dict(
        shift=draw(-10, 10),
        switch=draw(2, 5),
        bias=draw(-6, 6),
        x1=draw(-13, 13),
        x2=draw(-12, 12),
        x3=draw(-11, 11),
        sensitivity=draw(14, 24),
    )
    d = dict(
        periods=T,
        exploration_periods=8 if smoke else 128 if medium else 4096,
        dimension=4,
        diagnostic_seed=int(rng.integers(0, 1 << 32)),
        unknown_theta_ticks=[53, 17, -15, 13],
        feature_scale=64,
        theta_scale=64,
        epsilon_cov=4,
        epsilon_mle=3,
        delta_cov="1/100000",
        delta_mle="1/100000",
        ridge=4 if smoke else 48 if medium else 400,
        gamma="1/2",
        mle_cap=4 if smoke else 8 if medium else 15,
        source_scope="The original printed fixed-feature argmax with largest-tie convention, Gaussian unconditional residual independence claim and possible indefinite accepted covariance are documented separately.",
        scope="Corrected Algorithm 1 with candidate-dependent prices, logistic Bernoulli demand with conditionally centered noise, PSD postprocessing, the exact history tree and triggered noisy constrained likelihood fits. Full all-policy expected revenue and the algorithm-specific expected range are separate.",
        paper_difference="Named substantive extension replaces the self-referential fixed feature by phi(x,p), conditional martingale noise by its operational logistic interpretation, and projects every noisy covariance to the PSD cone before adding the same ridge. Symmetric Gaussian matrices use independent upper-triangle entries. The per-release standard deviation is doubled for replacement adjacency. A customer has seven actual price-response bands, the six internal price cutoffs and demand indices vary with public custom attributes.",
        disclosure="The private synthetic parameter and replay seed are reserved for the simulator and archived diagnostic audit. Revealing customers or fitted-noise seeds publicly is outside the claimed anticipating-private operating interface.",
    )
    return d, h


ENDS = (88, 130, 160, 185, 212, 235, 256)

KEYS = ("shift", "switch", "bias", "x1", "x2", "x3", "sensitivity")


def bands(h, sl):
    s, k, b, x, y, z, w = [h[v][sl].astype("i4") for v in KEYS]
    N = len(s)
    fr = np.empty((N, len(ENDS), 4), "i2")
    e = np.empty((N, len(ENDS)), "i2")
    for j, v in enumerate(ENDS):
        e[:, j] = v + (s if j < len(ENDS) - 1 else 0)
        fr[:, j, 0] = np.clip(38 + b - 3 * j - w * np.maximum(0, j - k + 1), -49, 49)
        fr[:, j, 1] = x + (j - 3) * 2
        fr[:, j, 2] = y + ((j * j + 1) % 7) - 3
        fr[:, j, 3] = z + ((2 * j + 1) % 5) - 2
    return e, fr


def structure(d, a):
    # Full rank on a subset is sufficient for full rank over all periods.
    ends, features = bands(a, slice(0, min(4000, d["periods"])))
    return dict(
        adaptive_pricing=0 < d["exploration_periods"] < d["periods"],
        nontrivial_cutoffs=bool(np.ptp(a["shift"]) and np.all(np.diff(ends, axis=1) > 0)),
        dense_features=bool(
            all(np.linalg.matrix_rank(features[:, j, :]) == d["dimension"] for j in range(7))
        ),
        customer_heterogeneity=bool(
            np.ptp(a["sensitivity"]) and np.ptp(a["switch"]) and np.ptp(a["bias"])
        ),
    )


PROBLEM = "P0498"
EXTENSION = True
SCOPE = "实质扩展"
DIFFERENCE = "Named substantive extension replaces the self-referential fixed feature by phi(x,p), conditional martingale noise by its operational logistic interpretation, and projects every noisy covariance to the PSD cone before adding the same ridge. Symmetric Gaussian matrices use independent upper-triangle entries. The per-release standard deviation is doubled for replacement adjacency. A customer has seven actual price-response bands, the six internal price cutoffs and demand indices vary with public custom attributes.\nCorrected Algorithm 1 with candidate-dependent prices, logistic Bernoulli demand with conditionally centered noise, PSD postprocessing, the exact history tree and triggered noisy constrained likelihood fits. Full all-policy expected revenue and the algorithm-specific expected range are separate.\n改用显含价格的特征和可执行的 Logistic 解释，对加噪协方差作半正定投影，并按替换相邻数据调整噪声。结果对应修订后的定价算法。"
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
