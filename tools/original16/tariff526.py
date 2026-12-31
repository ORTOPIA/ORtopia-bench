"""Occupation dual with a separate price along each hospital return segment."""

from common import np
from fleet526 import block


def coeff(a, cut, n=34):
    p, starts, rates, cells, cum, B, H, hprob, X, state = a[:10]
    t0, deadline, speed, disc, lag, scene, hospital, transport, hot = p[:9]
    decay = -np.log(disc)
    arrivals = np.zeros(len(rates))
    t = t0
    while t < cut - 1.0e-10:
        k = block(starts, t)
        end = min(cut, 24 * (t // 24) + starts[k + 1])
        arrivals[k] += rates[k] * (disc**t - disc**end) / decay
        t = end
    r = (np.arange(n) + 0.5) / n
    i, j = np.meshgrid(r, r)
    y = cells[:, None, :2] + np.column_stack([i.ravel(), j.ravel()]) * (
        cells[:, None, 2:] - cells[:, None, :2]
    )
    e = np.repeat(np.linalg.norm(cells[:, 2:] - cells[:, :2], axis=1) / (2 * n), n * n)
    loc = np.vstack([y.reshape(-1, 2), X[state == 3], p[10:12]])
    err = np.r_[e, np.zeros(len(loc) - len(e))]
    mass = np.r_[
        np.repeat(arrivals @ np.diff(cum, axis=1, prepend=0.0) / (n * n), n * n),
        np.full(len(loc) - len(e), disc**t0),
    ]
    home = (np.linalg.norm(loc[:, None] - B, axis=-1).min(axis=1) + err) / speed
    dh = np.maximum(0.0, np.linalg.norm(loc[:, None] - H, axis=-1) - err[:, None]) / speed
    base = (
        hot
        * (1.0 - transport)
        * (mass @ (-np.expm1(-decay * home)))
        / decay
        / (1.0 + decay * scene)
    )
    depart = (
        hot
        * transport
        * (mass @ (disc**dh))
        * np.diff(hprob, prepend=0.0)
        / ((1 + decay * scene) * (1 + decay * hospital))
    )
    return base + 1.0e-7, depart + 1.0e-7
