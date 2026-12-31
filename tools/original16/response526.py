"""Waiting-aware and discount-aware per-call bounds for the coupled workload process."""

from common import np
from math import log


def present(a, far, caps, bins=96, n=28):
    """Bound discounted failure even when distance and failure are dependent."""
    p, _, _, cells, cum = a[:5]
    _, deadline, speed, disc, lag = p[:5]
    mx, my = cells[:, 2:].max(axis=0)
    assert np.all(cells[:, :2] >= 0.0) and np.all(cells[:, 2:] > cells[:, :2])
    u = (np.indices((n, n)).reshape(2, -1).T + 0.5) / n
    y = cells[:, None, :2] + u * (cells[:, None, 2:] - cells[:, None, :2])
    err = np.linalg.norm(cells[:, 2:] - cells[:, :2], axis=1)[:, None] / (2 * n)
    w = np.diff(cum, axis=1, prepend=0.0)
    thresholds = np.linspace(0.0, far, 97)
    costs = np.zeros((len(cum), len(thresholds)))
    for corner in [[0.0, 0.0], [0.0, my], [mx, 0.0], [mx, my]]:
        dist = (np.linalg.norm(y - corner, axis=-1) + err) / speed + lag + 1.0e-9
        for h, r in enumerate(thresholds[:-1]):
            costs[:, h] = np.maximum(costs[:, h], w @ np.maximum(0.0, dist - r).mean(1))
    assert far > np.hypot(mx, my) / speed + lag
    area = np.prod(cells[:, 2:] - cells[:, :2], axis=1)
    result = np.empty((len(caps), len(cum), 3 + bins, caps.shape[-1]))
    for b in range(len(cum)):
        Q = np.argsort(-w[b] / area)
        # Rearranging the density bounds any disk with the given area.
        available = deadline * np.arange(bins, 0, -1) / bins
        covered = np.interp(
            np.pi * (speed * available) ** 2,
            np.r_[0.0, area[Q].cumsum()],
            np.r_[0.0, w[b, Q].cumsum()],
        )
        raw = np.maximum(1.0 - covered[None, :, None] - 1.0e-7, caps[:, b, 2:3])
        scores = np.concatenate([caps[:, b, :2], raw, caps[:, b, 3:]], axis=1)
        result[:, b] = np.maximum(
            0.0,
            np.max((scores[..., None] + log(disc) * costs[b]) * disc**thresholds, axis=-1) - 2.0e-8,
        )
    return result
