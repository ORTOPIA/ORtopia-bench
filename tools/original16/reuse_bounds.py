"""Invert positive-mean tests once per scale, without replaying trajectories."""

from common import np


def lower(x, alpha=1.0e-9):
    # Simultaneous tests, including the scales used in exploratory diagnostics.
    grid = sorted(
        {1.0, 2.0, 5.0, 8.0, 12.0, 16.0, 24.0, 32.0}
        | {a * 2.0**k for k in range(-2, 12) for a in (1.0, 1.5)}
    )
    assert x.min() >= 0.0
    penalty = np.log(alpha / len(grid)) / len(x)
    return max(0.0, max(s * np.expm1(np.log1p(x / s).mean() + penalty) for s in grid) - 1.0e-7)
