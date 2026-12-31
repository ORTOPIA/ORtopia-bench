"""Pairwise service prices and unavoidable detours in a continuous rectangle."""

import numpy as np


def prices(p, s, lam):
    # Each extra iteration is still dual feasible.
    w = np.ones_like(p)
    for _ in range(80):
        z = np.minimum(w[:, None] * s, w * s[:, None]) @ p
        w = 1 + lam * z
    assert np.max(w - lam * np.minimum(w[:, None] * s, w * s[:, None]) @ p) < 1.0 + 1.0e-12
    return w * (1 - 1.0e-10)


def mean_box(a, b):
    # Exact first radial moment times area for [0,a] x [0,b].
    return (
        a * b * np.hypot(a, b) + 0.5 * a**3 * np.arcsinh(b / a) + 0.5 * b**3 * np.arcsinh(a / b)
    ) / 3
