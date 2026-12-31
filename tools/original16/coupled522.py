"""Couple benchmark and demand bounds, and integrate a robust interval of sales bins."""

from common import np
from contact522 import model, probe_floor, shrink, sale, gammaincc
from numba import njit
from concurrent.futures import ThreadPoolExecutor


def scale_interval(p, Q, l, u):
    """Possible benchmark, in units of initial inventory."""
    x, a, b, M, m = model(p)
    y, v = l[:, 3:].T
    Y, V = u[:, 3:].T
    low = np.maximum(m, np.maximum(y * v, (np.minimum(1.0, l[:, :3]) * Q).max(axis=1)))
    high = Y * V

    # Bound y*d(y) on each side of each quote including where d(y)>1.
    # Taking maxima before intersecting loses the correlation between
    # the slope lines, so include all adjacent intersections as well.
    def peak(r, d, s, lo, hi):
        vertex = np.maximum(0.5 * (r + d / s), r + (d - 1.0) / s)
        z = np.minimum(hi, np.maximum(lo, vertex))
        return np.where(hi >= lo, z * np.clip(d + s * (r - z), 0.0, 1.0), 0.0)

    cells = peak(Q[0], u[:, 0], a, np.maximum(y, Q[0]), Y)
    for j in (0, 1):
        h, q = Q[j], Q[j + 1]
        U, W = u[:, j], u[:, j + 1]
        pivot = np.clip(q + (U + b * (h - q) - W) / (b - a), q, h)
        left = peak(q, W, a, np.maximum(y, q), np.minimum(Y, pivot))
        right = peak(h, U, b, np.maximum(y, pivot), np.minimum(Y, h))
        cells = np.maximum(cells, np.maximum(left, right))
    cells = np.maximum(cells, peak(Q[2], u[:, 2], b, y, np.minimum(Y, Q[2])))
    high = np.minimum(high, cells + 1.0e-8)
    return low - 1.0e-8, high + 1.0e-8


def floors(p, Q, menu, l, u, low, high):
    x, a, b, _, _ = model(p)
    y = l[:, 3, None]
    Y = u[:, 3, None]
    B = high[:, None]
    P = np.asarray(menu)[None, :]
    # Every admissible D(P)*B/(y*v) dominates the lower bound.
    # On either linear piece 1/y + s*(y-P)/benchmark is convex in y.
    left = np.clip(np.sqrt(low[:, None] / b), y, Y)
    right = np.clip(np.sqrt(B / a), y, Y)
    slopea = B / right + a * (right - P)
    slopeb = B / left + (B / low[:, None]) * b * (left - P)
    rate = np.maximum(0.0, np.minimum(slopea, slopeb))
    for i, q in enumerate(Q):
        z = l[:, i, None]
        rate = np.maximum(rate, z + np.minimum(a * (q - P), b * (q - P)))
        for j in range(i):
            h = Q[j]
            r = l[:, j, None]
            t = np.clip((P - q) / (h - q), 0.0, 1.0)
            chord = z * r / np.maximum(1.0e-15, t * z + (1 - t) * r)
            rate = np.maximum(rate, np.where((P >= q) & (P <= h), chord, 0.0))
        # If P remains between q and the peak, the reciprocal chord
        # after multiplication by the benchmark is at most
        # (1-t)*B/z+t*Y. Use both extreme t values.
        inside = ((P >= q) & (P < y)) | ((P <= q) & (P > Y))

        def through(g):
            t = np.clip((P - q) / np.where(np.abs(g - q) > 1.0e-10, g - q, 1.0e-10), 0.0, 1.0)
            return B * z / np.maximum(1.0e-15, t * Y * z + (1.0 - t) * B)

        rate = np.maximum(
            rate,
            np.where(
                inside & (np.minimum(abs(y - q), abs(Y - q)) > 1.0e-10),
                np.minimum(through(y), through(Y)),
                0.0,
            ),
        )
    return np.maximum(0.0, rate - 2.0e-9)


def outcomes(p, rule, l, u, low, high):
    x = model(p)[0]
    Q = np.asarray(rule["probes"])
    menu = np.asarray(rule["menu"])
    n = np.asarray(rule["exposure"])
    rate = floors(p, Q, menu, l, u, low, high)
    mu = u[:, :3] @ n
    reserve = np.clip(np.rint(mu + 0.48 * np.sqrt(mu)), 1, x - 1)
    first = u[:, 0] * n[0]
    keep = np.minimum(reserve, np.rint(first + 1.25 * np.sqrt(first) + 1.0))
    penalty = 10.0 * (
        mu - sale(mu, reserve) + np.where(keep < reserve, first - sale(first, keep), 0.0)
    )

    def branch(base, hold, remaining):
        base = base - penalty
        z = base / (x * np.where(base >= 0.0, high, low))
        return z[:, None] + menu * sale(rate * remaining, (x - hold)[:, None]) / (x * high[:, None])

    pay = branch(l[:, :3] @ (n * Q), reserve, x - n.sum())
    skip = branch(l[:, 0] * Q[0] * n[0], keep, x - n[0])
    cdf = [
        (gammaincc(edge, nn * l[:, k, None]), gammaincc(edge, nn * u[:, k, None]))
        for k, (nn, edge) in enumerate(zip(n, rule["edges"]))
    ]
    return pay, skip, cdf


@njit
def segments(x, y):
    # Common Poisson quantile. Discard intervals no larger than 1e-14
    # in the final dot product, with a separate absolute error allowance.
    m = len(x)
    runs = np.empty((2 * m + 1, 3))
    i = j = cnt = 0
    p = 0.0
    while p < 1.0:
        a = x[i] if i < m else 1.0
        b = y[j] if j < m else 1.0
        q = min(a, b)
        if q > p + 1.0e-14:
            runs[cnt, 0] = min(i, j)
            runs[cnt, 1] = max(i, j)
            runs[cnt, 2] = q - p
            cnt += 1
        if a <= q:
            i += 1
        if b <= q:
            j += 1
        p = max(p, q)
    return runs[:cnt]


@njit
def least(values, parts):
    z = 0.0
    for h in range(len(parts)):
        a = int(parts[h, 0])
        v = values[a]
        for k in range(a + 1, int(parts[h, 1]) + 1):
            v = min(v, values[k])
        z += v * parts[h, 2]
    return z


@njit(nogil=True)
def coupled(pay, skip, ix, mix, A, a, B, b, C, c):
    out = np.empty(len(pay))
    g = len(B[0]) + 1
    h = len(C[0]) + 1
    va = np.empty(len(A[0]) + 1)
    vb = np.empty(g)
    vc = np.empty(h)
    for r in range(len(pay)):
        pa = segments(A[r], a[r])
        pb = segments(B[r], b[r])
        pc = segments(C[r], c[r])
        for i in range(int(pa[0, 0]), int(pa[-1, 1]) + 1):
            if i == len(A[0]):
                v = 0.0
                for j in range(len(ix[-1])):
                    v += mix[-1, j] * skip[r, ix[-1, j]]
                va[i] = v
                continue
            for j in range(int(pb[0, 0]), int(pb[-1, 1]) + 1):
                start = (i * g + j) * h
                for k in range(int(pc[0, 0]), int(pc[-1, 1]) + 1):
                    v = 0.0
                    for m in range(len(ix[0])):
                        v += mix[start + k, m] * pay[r, ix[start + k, m]]
                    vc[k] = v
                vb[j] = least(vc, pc)
            va[i] = least(vb, pb)
        out[r] = 1.0 - least(va, pa)
    return out


def sparse(rule):
    ticks = np.asarray(rule["ticks"])
    m = (ticks > 0).sum(1).max()
    ix = np.ascontiguousarray(np.argsort(-ticks, axis=1)[:, :m])
    return ix, np.take_along_axis(ticks, ix, axis=1) / 1.0e9


def risk(p, rule, l, u, tree):
    low, high = scale_interval(p, np.asarray(rule["probes"]), l, u)
    keep = high >= low
    out = np.zeros(len(l))
    if np.any(keep):
        pay, skip, cdf = outcomes(p, rule, l[keep], u[keep], low[keep], high[keep])
        assert max(abs(pay).max(), abs(skip).max()) <= 100.0 and all(
            np.isfinite(v).all() for z in cdf for v in z
        )
        out[keep] = coupled(pay, skip, *tree, *cdf[0], *cdf[1], *cdf[2]) + 1.0e-8
    return out


def cover(p, rule, target, budget, threads=6, verbose=False):
    x, a, b, M, m = model(p)
    Q = rule["probes"]
    E = rule["edges"]
    assert len(Q) == len(E) == len(rule["exposure"]) == 3 and 10 >= Q[0] > Q[1] > Q[2] >= 5
    assert min(rule["exposure"]) > 0 and sum(rule["exposure"]) < x
    assert all(
        len(e) > 0 and e[0] > 0 and np.all(np.diff(e) > 0) and np.all(np.asarray(e) == np.rint(e))
        for e in E
    )
    ticks = np.asarray(rule["ticks"])
    menu = np.array(rule["menu"])
    assert ticks.shape == (len(E[0]) * (1 + len(E[1])) * (1 + len(E[2])) + 1, len(menu))
    assert ticks.dtype.kind == "i" and ticks.min() >= 0 and (ticks.sum(1) == 10**9).all()
    assert np.all(np.diff(menu) < 0) and 10 >= menu[0] and menu[-1] >= 5
    l = np.array([[probe_floor(p, v) for v in Q] + [5.0, m / 10]])
    u = np.array([[M - a * (v - 5.0) for v in Q] + [10.0, 1.0]])
    span = np.array([1.0, 1.0, 1.0, 7.0, 1.0])
    n = 0
    tree = sparse(rule)
    assert max(map(len, E)) <= 40
    with ThreadPoolExecutor(max_workers=threads) as pool:
        for step in range(90):
            if not len(l):
                break

            def batch(j):
                return risk(p, rule, l[j : j + 3500], u[j : j + 3500], tree)

            sc = np.concatenate(list(pool.map(batch, range(0, len(l), 3500))))
            assert np.isfinite(sc).all()
            n += len(l)
            if verbose and (step % 6 == 0 or n >= budget):
                j = sc.argmax()
                print(step, n, len(l), sc[j], l[j], u[j], flush=True)
            if n >= budget or step == 89:
                target = max(target, float(sc.max()))
                break
            good = sc > target
            l, u = l[good], u[good]
            k = np.argmax((u - l) / span, axis=1)
            j = np.arange(len(l))
            mid = 0.5 * (l[j, k] + u[j, k])
            l = np.vstack([l, l])
            u = np.vstack([u, u])
            l[j, k] = mid
            u[j + len(j), k] = mid
            l, u = shrink(p, Q, l, u)
    return target + 5.0e-6, n
