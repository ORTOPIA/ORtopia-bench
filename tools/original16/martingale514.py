"""Adaptive allocation and an independently informed martingale relaxation."""

import numpy as np
from numba import njit, prange

L = 0.75

H = 7.75

U = L + H


@njit
def inv(t, g):
    return 2 * t / (1 - g + np.sqrt((1 - g) ** 2 + 4 * g * t))


@njit
def order(b, h, c, g, final):
    if c >= b:
        return 0.0
    return L + H * inv((b - c) / (b + h if final else b + h - c), g)


@njit
def sales(y, g):
    t = max((y - L) / H, 0.0)
    return y - H * t * t * ((1 - g) * 0.5 + g * t / 3)


@njit
def cost(y, b, h, c, g, final):
    s = sales(y, g)
    return h * y - (b + h) * s + c * (y if final else s)


@njit
def lower(b, h, c, g, final, opening):
    y = max(opening, order(b, h, c, g, final))
    return cost(y, b, h, c, g, final)


@njit
def update(p, nodes, q):
    val = 0.0
    mass = 0.0
    for j in range(len(nodes)):
        p[j] *= 1 + nodes[j] * q
        val += nodes[j] * p[j]
        mass += p[j]
    return val / mass


@njit
def options(b, h, c, g, I, W, left, reserve):
    # Plan with remaining sales plus last-period target.
    y = np.empty_like(b)
    m = len(b)
    low = 0.0
    high = 6.5
    for iteration in range(24):
        mid = (low + high) * 0.5
        used = 0.0
        for j in range(m):
            z = order(b[j], h[j], c[j] + mid, g[j], True)
            a = order(b[j], h[j], c[j] + mid, g[j], False) if left else z
            y[j] = max(a, I[j])
            used += y[j] - I[j]
            if left:
                used += left * sales(a, g[j]) + z - a
        if used > W - reserve:
            low = mid
        else:
            high = mid
    # At a discontinuity supply a fractional quantity to the marginal store.
    unused = W - reserve - used
    for j in range(m):
        if abs(b[j] - c[j] - mid) < 1.0e-6:
            y[j] = max(I[j], y[j] + unused / (left + 1))
            y[j] = min(U, y[j])
    rem = W
    for j in range(m):
        add = max(0.0, min(rem, y[j] - I[j]))
        rem -= add
        y[j] = I[j] + add
    return y, rem, mid


@njit
def single(b, h, c, I0, W0, T, fee, p0, nodes, quad, mult, res, trial):
    m = len(b)
    I = I0.copy()
    W = W0
    pc = np.zeros((m, len(nodes)))
    for j in range(m):
        pc[j] = quad
    pf = pc.copy()
    G = np.zeros(m)
    F = np.zeros(m)
    hidden = 0.74 * (2 * trial[0] - 1)
    anchor = fee * W + np.sum(b * (L + H * 0.5)) * T - np.sum(c * I)
    dual = anchor - p0 * (W0 + np.sum(I))
    dynamic = dual
    upper = anchor
    v = p0
    for t in range(T):
        left = T - 1 - t
        final = left == 0
        y, W, price = options(b, h, c, G, I, W, left, res * np.sqrt(left * m))
        for j in range(m):
            b1, h1, c1, g = b[j], h[j], c[j], F[j]
            A = y[j]
            x = inv(trial[t + 1, j], hidden[j])
            demand = L + H * x
            I[j] = max(0.0, A - demand)
            op = I0[j] if t == 0 else 0.0
            # Zero-mean conditional forecast control shared by both comparisons.
            y0 = max(op, order(b1, h1, c1 + p0, 0.0, final))
            cv = cost(y0, b1, h1, c1 + p0, g, final) - cost(y0, b1, h1, c1 + p0, 0.0, final)
            dual += lower(b1, h1, c1 + p0, g, final, op) - cv
            upper += cost(A, b1, h1, c1, g, final) - cv
            if left:
                upper -= price * (min(A, demand) - sales(A, g))
            z = order(b1, h1, c1 + v, g, final)
            a = max(L, z)
            sa = sales(a, g)
            coeff = 0.0
            if left:
                coeff = min(
                    v / (sa - L + 1.0e-9),
                    (6.5 - v) / (a - sa + 1.0e-9),
                    mult * min(v, 1.0) / (left**0.45),
                )
            delta = coeff * (min(a, demand) - sa)
            value = lower(b1, h1, c1 + v, g, final, op)
            if a > L + 1.0e-9 and coeff > 0.0:
                u = (a - L) / H
                var = H**2 * (u * u - (1 - g) * 2 * u**3 / 3 - g * u**4 / 2) - (sa - L) ** 2
                # For X=min(a,D), Y=min(y,D), (X-a)*(Y-X) is nonnegative
                # pathwise. This gives a supporting affine lower bound in E[Y].
                slope = coeff * (a - sa)
                tangent = lower(b1, h1, c1 + v + slope, g, final, op) + coeff * var - slope * sa
                value = max(value, tangent)
            dynamic += value - cv - delta * (m * left + m - j - 1) * W0 / (m * T)
            v += delta
            if not (0 <= v <= 6.5 and W >= 0 and 0 <= A <= U + 1.0e-10):
                return np.nan, np.nan, np.nan, np.nan
            if left:
                G[j] = update(pc[j], nodes, (2 * x - 1 if I[j] > 0 else max(0.0, (A - L) / H)))
                F[j] = update(pf[j], nodes, 2 * x - 1)
    return dual, upper, dynamic, W


@njit(parallel=True)
def simulate(trials, b, h, c, I, W, T, fee, p0, nodes, weights, mult, res):
    out = np.zeros((len(trials), 4))
    for i in prange(len(trials)):
        out[i, :] = single(b, h, c, I, W, T, fee, p0, nodes, weights, mult, res, trials[i])
    return out


def endpoint(x, scale, risk=1.0e-9):
    """Lower confidence endpoint from an affine test of E[X] <= r."""
    # Fix the factor slope in advance, independent of the samples.
    limit = 150.0 * scale
    assert np.max(abs(x)) < limit / 2
    eta = 0.97 / limit
    lo = -limit / 2
    hi = 10.0 * scale
    for _ in range(46):
        r = (lo + hi) * 0.5
        if np.log1p(eta * (x - r)).sum() > -np.log(risk) + 1.0e-6:
            lo = r
        else:
            hi = r
    assert np.log1p(eta * (x - lo)).sum() > -np.log(risk)
    return lo


def run(d, i, folder):
    from common import blob, sha

    T = d["periods"]
    fee = d["disposal"]
    b, h, c, I = [np.asarray(d[k]) for k in ("shortage", "holding", "shipping", "opening_stock")]
    n = len(I)
    W = d["warehouse_units"]
    assert max(b) < 6 and max(h) < 1.25 and 0 < min(c - fee) <= max(c - fee) < 0.5
    assert d["support"] == [L, U] and max(I) < 2 and W / (n * T) < 5 and fee == 0.12
    nodes, quad = np.polynomial.legendre.leggauss(T // 2 + 2)
    p0, mult, res, blocks = [
        (3.32, 0.12, 0.15, 96),
        (0.40, 0.15, 0.15, 126),
        (3.0, 0.0, 0.15, 48),
    ][i]
    seed = 380127342 + i
    rng = np.random.Generator(np.random.PCG64DXSM(seed))
    results = []
    for j in range(blocks):
        trials = rng.random((4096, T + 1, n))
        results.append(
            simulate(trials, b, h, c - fee, I, W, T, fee, p0, nodes * 0.74, quad * 0.5, mult, res)
        )
        if j % 16 == 0:
            print(i, j, results[-1].mean(0), flush=True)
    a = np.vstack(results)
    assert np.all(np.isfinite(a))
    path = folder / "comparison.npy"
    with path.open("xb") as f:
        np.save(f, a, allow_pickle=False)
    vals = [endpoint(a[:, 2], n * T) - 0.001, -endpoint(-a[:, 1], n * T) + 0.001]
    return dict(
        kind="martingale_inventory_high_confidence",
        score=vals,
        tail_risk_each=1.0e-9,
        absolute_pad=0.001,
        assumptions="Independent continuous draws, exact arithmetic in the probability argument",
        seed=seed,
        samples=len(a),
        mean=a.mean(0),
        std=a.std(0, ddof=1),
        columns=["constant_price_lb", "feasible_cost", "martingale_lb", "remaining_stock"],
        sample_sha256=sha(path.read_bytes()),
        policy=dict(reserve=res, pricing_steps=24),
        dual=dict(initial=p0, sensitivity=mult),
    )
