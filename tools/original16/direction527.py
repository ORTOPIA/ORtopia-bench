"""A directional lower correction to the two-request Bellman minimum."""

from common import np
from paired527 import ramp
from numba import njit, prange
from math import exp, sqrt


@njit
def correction(d, e, D, R, h, lam, si, sj, wi, wj):
    x = max(0.0, d + D - e)
    y = max(0.0, e + D - d)
    stop = min(d, h - R)
    cap = wi * (sj + y) - wj * si
    if min(x, e, stop, cap) < 1.0e-12:
        return 0.0
    # The second arrival sees a displacement of norm <= u. Tangents to
    # norm and sqrt give a lower minorant x-r*u-u*u/(2*e).
    r = sqrt(max(0.0, (D * D - (d - e) ** 2) / (d * e))) + 1.0e-7
    c = 0.5 * (r + sqrt(r * r + 2 * x / e))
    if c >= 2.0:
        return 0.0
    gain = ramp(lam, stop, wj * x, wj * c, cap) - ramp(lam, stop, wj * x, 2 * wj, cap)
    return exp(-lam * R) * max(0.0, gain)


@njit(parallel=True)
def cells(rows, h, lam, s, w, a, b, g):
    out = np.zeros((g * g + 1, 2))
    for k in prange(len(out)):
        x = (k % g + 0.5) * a / (2 * g)
        y = (k // g + 0.5) * b / (2 * g)
        total = sq = 0.0
        for j in range(len(rows)):
            u, v, r, t, D, X, Y, R, i0, j0 = rows[j]
            if k < g * g:
                # Translate both requests by any offset in this cell.
                # Drop the boundary strip to stay inside the original law.
                if max(abs(u), abs(r)) > a * (0.5 - 0.25 / g) or max(abs(v), abs(t)) > b * (
                    0.5 - 0.25 / g
                ):
                    continue
                X, Y, R = x, y, 0.0
            i = int(i0)
            q = int(j0)
            z = 100 * correction(
                sqrt((u - X) ** 2 + (v - Y) ** 2),
                sqrt((r - X) ** 2 + (t - Y) ** 2),
                D,
                R,
                h,
                lam,
                s[i],
                s[q],
                w[i],
                w[q],
            )
            total += z
            sq += z * z
        out[k, 0] = total / len(rows)
        out[k, 1] = sq / len(rows)
    return out
