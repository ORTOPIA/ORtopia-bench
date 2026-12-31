"""Evaluate marginal response along each return, with a state-dependent time scale."""

import numpy as np
from numba import njit


def extend(a, n=4, steps=9):
    p, _, rates, cells, cum, B, H = a[:7]
    speed, lag, deadline = p[2], p[4], p[1]
    size = len(B)
    pts = (np.indices((n, n)).reshape(2, -1).T + 0.5) / n
    Y = (cells[:, None, :2] + pts * (cells[:, None, 2:] - cells[:, None, :2])).reshape(-1, 2)
    mass = np.diff(cum, axis=1, prepend=0.0).repeat(n * n, axis=1) / n**2
    idle = np.linalg.norm(B[:, None, :] - Y[None, :, :], axis=-1) / speed + lag
    rival = (idle <= deadline).astype(float)
    soft = np.exp(-idle / deadline)
    # Each channel contains the candidate's direct contribution followed
    # by pairwise overlaps with every other target. Vary the approximate
    # hazard for the next assignment with the number of free vehicles.
    C = len(a[8])
    table = np.zeros((len(rates), len(H), C, 2, size, size + 1))
    for h, hosp in enumerate(H):
        D = np.linalg.norm(B - hosp, axis=1) / speed
        for j in range(steps + 1):
            if j == steps:
                d = idle
            else:
                pos = hosp + (B - hosp) * (j + 0.5) / steps
                d = np.linalg.norm(pos[:, None, :] - Y[None, :, :], axis=-1) / speed
            timely = (d <= deadline).astype(float)
            value = np.exp(-d / deadline)
            # Per-point gain on top of the single best rival is a
            # difference of a direct value and the shared minimum.
            co = np.minimum(value[:, None, :], soft[None, :, :]).reshape(size * size, -1)
            for k, rate in enumerate(rates):
                r = rate / (np.arange(C) + 1.25)
                chance = np.exp(-D[None, :] * r[:, None] * j / steps)
                if j < steps:
                    chance *= -np.expm1(-D[None, :] * r[:, None] / steps)
                w = mass[k]
                table[k, h, :, 0, :, 0] += chance * (timely @ w)
                table[k, h, :, 1, :, 0] += chance * (value @ w)
                table[k, h, :, 0, :, 1:] += chance[:, :, None] * ((timely * w) @ rival.T)
                table[k, h, :, 1, :, 1:] += chance[:, :, None] * (co @ w).reshape(size, size)
    return a[:-1] + (np.concatenate((a[-1], table.reshape(len(rates), len(H), -1)), axis=2),)


@njit
def destination(w, k, h, i, state, dest, kernel, home, cover, center, cross, transit):
    m = len(kernel)
    c = len(state)
    live = 0
    targets = np.empty(c, np.int64)
    for j in range(c):
        if i != j and (state[j] == 0 or state[j] == 6):
            targets[live] = dest[j]
            live += 1
    # Blend the direct trajectory value and the exact correction for
    # the most overlapping single competitor with a charge for others.
    plane = m * (m + 1)
    f = min(c - 1, max(0, int((live + 1) * w[14]) - 1))
    best = 1.0e100
    idx = 0
    for b in range(m):
        at = m + 2 * plane * f + b * (m + 1)
        direct = transit[k, h, at] + w[0] * transit[k, h, at + plane]
        total = largest = col = worst = rep = same = 0.0
        for j in range(live):
            q = targets[j]
            shared = transit[k, h, at + 1 + q] + w[0] * transit[k, h, at + plane + 1 + q]
            total += shared
            largest = max(largest, shared)
            col += cross[k, b, q]
            worst = max(worst, cross[k, b, q])
            rep += kernel[b, q]
            same += int(q == b)
        z = live / (live + 2.0)
        score = (
            -(1 + w[1] * z) * direct + w[2] * largest + w[3] * (total - largest) / (1 + w[4] * live)
        )
        score += (
            w[5] * home[h, b] - w[6] * cover[k, b] - w[7] * transit[k, h, b] + w[8] * center[k, b]
        )
        score += w[9] * col + w[10] * worst + w[11] * rep + w[12] * same + w[13] * z * home[h, b]
        if score < best:
            best = score
            idx = b
    return idx
