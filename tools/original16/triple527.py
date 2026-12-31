"""Additional travel forced by three consecutive calls in the continuous plane."""

from common import sha, np
from paired527 import prices, ramp, endpoints, mean_box, moment
from numba import njit, prange
from math import sqrt, expm1


@njit
def extra(d, e, f, ab, ac, bc, h, lam, wa, wb, wc, sa, sb, sc):
    # A is unpaired. B,C are matched. Charge a new A,B service premium
    # and only travel not used by the old comparison on B,C.
    ba = max(0.0, wa * sb - wb * sa)
    first = max(0.0, wb * sa - wa * sb)
    ca = max(0.0, wa * sc - wc * sa)
    # B before A, or C before A before B.
    cap = min(
        ba + wa * max(0.0, e + ab - d),
        first + ca + wa * max(0.0, f + ac - d) + wb * max(0.0, ac + ab - bc),
    )
    # A before B before C, or A before C before B.
    x = max(0.0, min(d + ab - e, d + ac - f))
    stop = min(h, d)
    floor = min(cap, first)
    return max(0.0, -floor * expm1(-lam * stop) + ramp(lam, stop, wb * x, 2 * wb, cap - floor))


@njit(parallel=True)
def triple_stats(x, y, rows, lam, h, w, s):
    stats = np.zeros((len(x), 2))
    for k in prange(len(x)):
        one = two = 0.0
        for j in range(len(rows)):
            a, b, c, r, t, v, ab, ac, bc, ia, ib, ic = rows[j]
            u = x[k]
            q = y[k]
            d = sqrt((a - u) ** 2 + (b - q) ** 2)
            e = sqrt((c - u) ** 2 + (r - q) ** 2)
            f = sqrt((t - u) ** 2 + (v - q) ** 2)
            i = int(ia)
            l = int(ib)
            m = int(ic)
            z = extra(d, e, f, ab, ac, bc, h, lam, w[i], w[l], w[m], s[i], s[l], s[m])
            one += z
            two += z * z
        stats[k, 0] = one / len(rows)
        stats[k, 1] = two / len(rows)
    return stats


def triples(d, n, seed):
    a, b = d["sides"]
    u = np.random.default_rng(seed).random((n, 9))
    x, y, z, t, h, k = (u[:, :6] - 0.5).T * np.array([a, b, a, b, a, b])[:, None]
    p = np.array(d["service_probabilities"])
    marks = np.searchsorted(p.cumsum(), u[:, 6:])
    return np.ascontiguousarray(
        np.column_stack(
            (
                x,
                y,
                z,
                t,
                h,
                k,
                np.hypot(x - z, y - t),
                np.hypot(x - h, y - k),
                np.hypot(z - h, t - k),
                marks,
            )
        )
    )


def mesh(d, g):
    a, b = d["sides"]
    x, y = np.meshgrid(np.linspace(0.0, a / 2, g + 1), np.linspace(0.0, b / 2, g + 1))
    x = x.ravel()
    y = y.ravel()
    center = 4 * mean_box(a / 2, b / 2) / (a * b)
    premium = (
        sum(moment(a / 2 + i * x, b / 2 + j * y) for i in [-1, 1] for j in [-1, 1]) / (a * b)
        - center
    )
    return x, y, premium


def upgrade(d, h, g, n, seed, path, alpha):
    lam = d["arrival_rate"]
    a, b = d["sides"]
    s = np.array(d["service_times"])
    p = np.array(d["service_probabilities"])
    w = prices(p, s, lam)
    q = -expm1(-lam * h)
    x, y, _ = mesh(d, g)
    arr = triple_stats(x, y, triples(d, n, seed), lam, h, w, s)
    np.save(path, arr, allow_pickle=False)
    ep = endpoints(arr, n, alpha)
    diff = np.abs(w[:, None] * s - w * s[:, None])
    lip = 2 * (p @ np.maximum(w[:, None], w) @ p) * q + lam * 0.5 * (p @ diff @ p)
    pad = 6 * lip * (a + b) / (32 * g * g)
    factor = (1.0 - q) * q / (1.0 + q)
    return dict(
        h=h,
        n=n,
        grid=g,
        seed=seed,
        alpha=alpha,
        minimum=ep.min(),
        pad=pad,
        improvement=factor * max(0.0, ep.min() - pad),
        factor=factor,
        sha=sha(path.read_bytes()),
    )


def combine(d, trial, stats, premium, retain):
    s = np.array(d["service_times"])
    p = np.array(d["service_probabilities"])
    lam = d["arrival_rate"]
    w = prices(p, s, lam)
    rho = lam * (p @ s)
    g = trial["grid"]
    ep = endpoints(stats, trial["n"], trial["alpha"])
    _, _, radial = mesh(d, g)
    pad = trial["interpolation_pad"] + 2 * (retain - trial["retain"]) * (w @ p) * sum(
        d["sides"]
    ) / (32 * g * g)
    busy = trial["selection"] * ep[0]
    free = max(0.0, min(retain * (w @ p) * radial + trial["selection"] * ep[1:]) - pad)
    return (
        trial["base"] + (1 - retain) * (w @ p) * premium + rho * busy + (1.0 - rho) * free - 2.0e-6
    )
