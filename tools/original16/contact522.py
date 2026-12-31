"""Observation game with a benchmark contact point, and adaptive early commitment."""

from common import np
from ladder522 import model, probe_floor
from policy522 import sale
from scipy.special import gammaincc
from scipy.sparse import csr_matrix


def shrink(p, Q, l, u):
    """Contract intervals containing the 3 rates, the peak price and capped peak rate."""
    x, a, b, _, m = model(p)
    y, v = l[:, 3:].T
    Y, V = u[:, 3:].T
    z, t, w = l[:, :3].T
    Z, T, W = u[:, :3].T
    H, M, L = Q
    for i, j in ((0, 1), (1, 2), (0, 2)):
        d = Q[i] - Q[j]
        l[:, i] = np.maximum(l[:, i], l[:, j] - b * d - 1.0e-9)
        u[:, i] = np.minimum(u[:, i], u[:, j] - a * d + 1.0e-9)
        l[:, j] = np.maximum(l[:, j], l[:, i] + a * d - 1.0e-9)
        u[:, j] = np.minimum(u[:, j], u[:, i] + b * d + 1.0e-9)
    r = (M - L) / (H - L)
    t[:] = np.maximum(t, z * w / np.maximum(1.0e-12, z * (1 - r) + w * r) - 1.0e-9)
    for k, q in enumerate(Q):
        lo, hi = l[:, k], u[:, k]
        lo[:] = np.maximum(lo, v + np.minimum(a * (y - q), b * (y - q)) - 1.0e-9)
        hi[:] = np.minimum(
            hi,
            np.where(
                (V < 1.0 - 1.0e-9) | (Y < 10.0 - 1.0e-9),
                V + np.maximum(a * (Y - q), b * (Y - q)) + 1.0e-9,
                hi,
            ),
        )
        V[:] = np.minimum(V, hi + np.maximum(a * (q - y), b * (q - y)) + 1.0e-9)
        v[:] = np.maximum(v, q * np.minimum(lo, 1.0) / Y - 1.0e-9)
        v[:] = np.maximum(v, np.minimum(1.0, lo + np.minimum(a * (q - Y), b * (q - Y))) - 1.0e-9)
    # Extrapolate secants of reciprocal demand. For distant points
    # the lower bound on the reciprocal can be nonpositive.
    for i, j in ((0, 1), (1, 0), (1, 2), (2, 1)):
        h = Q[i]
        d = Q[j] - h
        s = np.maximum(0.0, np.minimum((h - y) / d, (h - Y) / d))
        S = np.maximum(0.0, np.maximum((h - y) / d, (h - Y) / d))
        A = u[:, i]
        B = l[:, j]
        den = B + np.minimum(s * (B - A), S * (B - A))
        V[:] = np.minimum(
            V, np.where((den > 1.0e-9) & (s > 1.0e-10), A * B / np.maximum(1.0e-9, den) + 2.0e-8, V)
        )
    m0 = p["minimum_peak_revenue_rate"] / x
    v[:] = np.maximum(v, np.minimum(1.0, m0 / Y) - 1.0e-9)
    # A capped peak below price 10 has actual rate at most one.
    # For y<10 the right derivative of the uncapped objective is at
    # least v-b*y, hence the following necessary peak condition.
    V[:] = np.minimum(V, np.where(Y < 10.0 - 1.0e-9, b * Y + 2.0e-9, V))
    safe = np.maximum(V, 1.0e-12)
    y[:] = np.maximum(y, m / safe - 1.0e-9)
    for k, q in enumerate(Q):
        y[:] = np.maximum(y, q * np.minimum(1.0, l[:, k]) / safe - 1.0e-9)
    good = ((l <= u).all(1)) & (Y * V >= m - 1.0e-8)
    return l[good], u[good]


def outcomes(p, rule, l, u):
    x, a, b, _, _ = model(p)
    Q = np.asarray(rule["probes"])
    menu = np.asarray(rule["menu"])[None, :]
    n = np.asarray(rule["exposure"])
    y, v = l[:, 3:].T
    Y, V = u[:, 3:].T
    # Normalize each exploitation rate by V/v_actual. Since the capped
    # Poisson mean is concave, this is safe even across the inventory kink.
    ratio = (V / v)[:, None]
    rate = np.maximum(
        0.0, V[:, None] + np.minimum(a * (y[:, None] - menu), b * ratio * (y[:, None] - menu))
    )
    for i, q in enumerate(Q):
        z = l[:, i, None]
        rate = np.maximum(rate, z + np.minimum(a * (q - menu), b * (q - menu)))
        for j in range(i):
            h = Q[j]
            r = l[:, j, None]
            frac = np.clip((menu - q) / (h - q), 0.0, 1.0)
            low = z * r / np.maximum(1.0e-15, frac * z + (1 - frac) * r)
            rate = np.maximum(rate, np.where((menu >= q) & (menu <= h), low, 0.0))
        inside = ((menu >= q) & (menu < y[:, None])) | ((menu <= q) & (menu > Y[:, None]))

        def chord(g):
            f = np.clip(
                (menu - q) / np.where(np.abs(g - q) > 1.0e-10, g - q, 1.0e-10)[:, None], 0.0, 1.0
            )
            return V[:, None] * z / np.maximum(1.0e-15, f * z + (1.0 - f) * V[:, None])

        rate = np.maximum(
            rate,
            np.where(
                inside & (np.minimum(np.abs(y - q), np.abs(Y - q))[:, None] > 1.0e-10),
                np.minimum(chord(y), chord(Y)),
                0.0,
            ),
        )
    mu = u[:, :3] @ n
    reserve = np.clip(np.rint(mu + 0.48 * np.sqrt(mu)), 1, x - 1)
    penalty = 10.0 * (mu - sale(mu, reserve))
    # If first sales are high, both later probes are omitted. A second
    # reserve for this branch can be charged on the full first count law.
    first = u[:, 0] * n[0]
    keep = np.minimum(reserve, np.rint(first + 1.25 * np.sqrt(first) + 1.0))
    penalty += np.where(keep < reserve, 10.0 * (first - sale(first, keep)), 0.0)
    scale = x * Y * V
    base = l[:, :3] @ (n * Q) - penalty
    pay = (base[:, None] + menu * sale(rate * (x - n.sum()), (x - reserve)[:, None])) / scale[
        :, None
    ]
    # Only the first quote is used in the high-count branch. The
    # first probe's revenue and total overflow are charged unconditionally.
    high = l[:, 0] * (n[0] * Q[0]) - penalty
    # A negative base term must use the smaller denominator.
    tax = (Y * V) / (y * v)
    pay += np.minimum(base, 0.0)[:, None] * ((tax - 1.0) / scale)[:, None]
    high += np.minimum(high, 0.0) * (tax - 1.0)
    skip = (high[:, None] + menu * sale(rate * (x - n[0]), (x - keep)[:, None])) / scale[:, None]
    cdf = [
        (gammaincc(edge, nn * l[:, k, None]), gammaincc(edge, nn * u[:, k, None]))
        for k, (nn, edge) in enumerate(zip(n, rule["edges"]))
    ]
    return pay, skip, cdf


def candidates(p, Q, n, seed):
    x, a, b, M, m = model(p)
    H, P, L = Q
    rng = np.random.default_rng(seed)
    z = rng.uniform(0.01, 1.18, n)
    left = rng.uniform(a, b, n)
    right = rng.uniform(a, b, n)
    left[::7] = a
    right[::7] = a
    left[1::7] = b
    right[1::7] = b
    right[2::7] = a
    left[3::7] = b
    t = z + left * (H - P)
    w = t + right * (P - L)
    r = (P - L) / (H - L)
    t = np.maximum(t, z * w / (z * (1 - r) + w * r))
    t = np.minimum(t, np.minimum(z + b * (H - P), w - a * (P - L)))
    Z = np.stack([z, t, w], 1)
    sel = (Z >= np.array([probe_floor(p, q) for q in Q])).all(1)
    Z = Z[sel]
    z, t, w = Z.T
    cols = [np.full(len(z), j) for j in np.linspace(5.0, 10.0, 13)]
    cols.extend([np.full(len(z), j) for j in Q])
    for i, q in enumerate(Q):
        for s in [a, b]:
            cols.append(np.clip(q + (Z[:, i] - 1) / s, 5.0, 10.0))
        if i > 0:
            cols.append(
                np.clip(q + (Z[:, i - 1] + b * (Q[i - 1] - q) - Z[:, i]) / (b - a), q, Q[i - 1])
            )
    y = np.column_stack(cols)
    v = np.ones_like(y)
    for j, q in enumerate(Q):
        v = np.minimum(v, Z[:, j, None] + np.maximum(a * (q - y), b * (q - y)))
    for i, j in ((0, 1), (1, 0), (1, 2), (2, 1)):
        h = Q[i]
        d = Q[j] - h
        s = np.maximum(0.0, (h - y) / d)
        A = Z[:, i, None]
        B = Z[:, j, None]
        den = B + s * (B - A)
        v = np.minimum(
            v, np.where((den > 1.0e-9) & (s > 1.0e-10), A * B / np.maximum(1.0e-9, den), v)
        )
    k = np.arange(len(z))
    # Most exposed contacts plus a random point near the top
    ids = np.argsort(-y * v, axis=1)[:, :3]
    pts = np.concatenate([np.column_stack([Z, y[k, j], v[k, j]]) for j in ids.T])
    return shrink(p, Q, pts.copy(), pts.copy())[0]


def train(p, Q, n, bins=(7, 6, 5), seed=162730, many=22000):
    x = model(p)[0]
    highs = [1.05, 1.09, 1.20]
    lows = [0.245, 0.46, 0.62]
    E = [np.rint(np.linspace(l, h, k) * r) for r, l, h, k in zip(n, lows, highs, bins)]
    menu = np.unique(np.r_[np.arange(5.5, 10.01, 0.5), Q])[::-1]
    rule = dict(probes=Q, menu=menu, exposure=n, edges=E)
    pts = candidates(p, Q, many, seed)
    pay, skip, cdf = outcomes(p, rule, pts, pts)
    A, B, C = [np.diff(v[0], axis=1, prepend=0.0, append=1.0) for v in cdf]
    prob = np.einsum("ij,ik,il->ijkl", A[:, :-1], B, C).reshape(len(A), -1)
    rows, s = prob.shape[1] + 1, len(menu)
    eq = csr_matrix(np.column_stack([np.kron(np.eye(rows), np.ones((1, s))), np.zeros(rows)]))
    # Preserve the basis between separation rounds. Solver arithmetic
    # determines a policy only. The rounded policy needs a separate cover.
    from scipy.optimize._highspy._core import _Highs

    h = _Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("time_limit", 120.0)

    def add(mat, lo, hi):
        h.addRows(len(lo), lo, hi, mat.nnz, mat.indptr, mat.indices, mat.data)

    dim = rows * s + 1
    tie = np.vstack([prob.T @ pay, A[:, -1] @ skip]) / len(pts)
    h.addCols(dim, np.r_[-0.0004 * tie.ravel(), -1.0], np.zeros(dim), np.ones(dim), 0, [], [], [])
    add(eq, np.ones(rows), np.ones(rows))
    w = np.full((rows, s), 1.0 / s)
    used = np.zeros(len(pts), bool)
    for j in range(70):
        scores = np.einsum("ij,ij->i", prob @ w[:-1], pay) + A[:, -1] * (skip @ w[-1])
        if j and scores.min() >= bound - 1.0e-4:
            break
        ids = np.argsort(np.where(used, 2.0, scores))[:1000]
        _, loc = np.unique(np.floor(pts[ids, :3] * 35).astype(int), axis=0, return_index=True)
        active = ids[np.sort(loc)[:10]]
        used[active] = True
        G = np.column_stack(
            [
                np.einsum("ij,ik->ijk", prob[active], pay[active]).reshape(len(active), -1),
                A[active, -1, None] * skip[active],
            ]
        )
        G[np.abs(G) < 1.0e-7] = 0.0
        add(
            csr_matrix(np.column_stack([G, -np.ones(len(G))])),
            np.zeros(len(G)),
            np.full(len(G), np.inf),
        )
        h.run()
        if h.modelStatusToString(h.getModelStatus()) != "Optimal":
            print(h.modelStatusToString(h.getModelStatus()), flush=True)
            break
        sol = np.array(h.getSolution().col_value)
        w = sol[:-1].reshape(rows, s)
        bound = sol[-1]
        if j % 5 == 0:
            print(
                "iteration",
                j,
                "cuts",
                used.sum(),
                "game",
                1 - bound,
                "prev worst",
                1 - scores.min(),
                flush=True,
            )
    ticks = np.floor(np.maximum(0.0, w) * 1.0e9).astype(np.int64)
    ticks[np.arange(rows), np.argmax(w, axis=1)] += 10**9 - ticks.sum(axis=1)
    assert ticks.min() >= 0
    rule.update(ticks=ticks, training=float(1.0 - scores.min()), cuts=int(used.sum()))
    return rule
