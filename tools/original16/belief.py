"""Persistent hidden states. Discretization is used only to construct bound certificates."""

from fractions import Fraction as Q
import numpy as np

S = 10**8


def suffix_boxes(d, depth):
    # Bound possible next reward from *any* belief before a public suffix.
    # Arithmetic in units of 1/S is outward-rounded at every product.
    n = len(d["initial"])
    assert sum(map(Q, d["initial"])) == 1 and min(map(Q, d["initial"])) >= 0
    matrices = [[[Q(u) for u in row] for row in k] for k in d["transition"]]
    assert len(matrices) == 6 and all(len(mat) == n for mat in matrices)
    assert all(len(r) == n and sum(r) == 1 and min(r) > 0 for k in matrices for r in k)
    rewards = np.array(d["rewards"]).reshape(n, 6)
    assert all(0 <= Q(v) <= 1 for v in rewards.flat)

    def ticks(a, sign):
        vals = np.asarray(a)
        return np.array(
            [sign * int((sign * Q(v) * S).__floor__()) for v in vals.flat], dtype=np.int64
        ).reshape(vals.shape)

    limits = []
    for sign in (1, -1):
        tab = ticks(rewards, sign)
        P = ticks(matrices, sign)
        for _ in range(depth):
            # Prepend one action pair, so the oldest is the most significant digit.
            assert tab.min() >= 0 and tab.max() <= S + 1000
            tab = np.concatenate([sign * ((sign * (M @ tab)) // S) for M in P], axis=1)
        f = tab.min if sign == 1 else tab.max
        limits.append(f(axis=0).reshape(-1, 6))
    return limits


def minimax(g):
    # Value, min-player column weight, max-player row weights for 3 x 2 matrices.
    a = g[:, ::2]
    b = g[:, 1::2]
    slope = a - b
    vals = np.max(b, axis=1)
    col = np.zeros(len(g))
    rows = np.eye(3)[np.argmax(np.minimum(a, b), axis=1)]
    floor = np.max(np.minimum(a, b), axis=1)
    end = np.max(a, axis=1)
    col[end < vals] = 1
    vals = np.minimum(vals, end)
    for r, s in ((0, 1), (0, 2), (1, 2)):
        den = slope[:, r] - slope[:, s]
        safe = np.where(den == 0, 1, den)
        p = np.clip((b[:, s] - b[:, r]) / safe, 0, 1)
        v = np.max(b + p[:, None] * slope, axis=1)
        col[v < vals] = p[v < vals]
        vals = np.minimum(vals, v)
        q = np.clip(-slope[:, s] / safe, 0, 1)
        u = np.minimum(q * a[:, r] + (1 - q) * a[:, s], q * b[:, r] + (1 - q) * b[:, s])
        ok = u > floor
        rows[ok] = 0
        rows[ok, r] = q[ok]
        rows[ok, s] = 1 - q[ok]
        floor = np.maximum(floor, u)
    assert np.max(np.abs(vals - floor)) < 1e-9
    return vals, col, rows


def game_check(d, policy):
    depth = policy["memory"]
    assert 1 <= depth <= 6 and policy["denominator"] == S
    lo, hi = suffix_boxes(d, depth)
    bias = np.asarray(policy["bias_ticks"], dtype=np.int64)
    x = np.asarray(policy["row_units"], dtype=np.int64)
    y = np.asarray(policy["column0_units"], dtype=np.int64)
    assert x.shape == (6**depth, 3) and y.shape == bias.shape == (6**depth,)
    assert x.min() >= 0 and x.max() <= S and np.all(x.sum(axis=1) == S)
    assert y.min() >= 0 and y.max() <= S and bias.min() >= -50 * S and bias.max() <= 50 * S
    delta = np.tile(bias.reshape(-1, 6), (6, 1)) - bias[:, None]
    low = ((lo + delta).reshape(-1, 3, 2) * x[:, :, None]).sum(axis=1).min()
    upper = (
        ((hi + delta).reshape(-1, 3, 2) * np.stack([y, S - y], axis=1)[:, None, :])
        .sum(axis=2)
        .max()
    )
    assert low <= upper
    return Q(int(low), S * S), Q(int(upper), S * S)


def solve538(d, i):
    depth = (4, 5, 6)[i]
    lo, hi = suffix_boxes(d, depth)
    center = (lo + hi) / (2 * S)
    h = np.zeros(len(center))
    for step in range(300):
        v, y, x = minimax(center + np.tile(h.reshape(-1, 6), (6, 1)))
        if np.ptp(v - h) < 1e-11:
            break
        h = v - v[0]
    row = np.floor(S * x).astype(np.int64)
    row[np.arange(len(row)), np.argmax(x, axis=1)] += S - row.sum(axis=1)
    policy = dict(
        memory=depth,
        denominator=S,
        row_units=row,
        column0_units=np.rint(y * S).astype(np.int64),
        bias_ticks=np.rint(S * h).astype(np.int64),
        startup="play action zero until memory fills",
        index="last public pairs in base 6, oldest first; digit=2*i+j",
    )
    low, high = game_check(d, policy)
    return dict(
        kind="uniform_value_interval",
        score=[float(low), float(high)],
        exact=[str(low), str(high)],
        policy=policy,
        iterations=step + 1,
    )


def kernel(d, N):
    assert d["denominator"] == 16 and 0 < d["survival_units"] <= 12
    k = np.arange(N + 1, dtype=np.int64)[None, :]
    m = np.arange(d["modes"])
    terms = []
    for a in range(d["actions"]):

        def field(name):
            return np.asarray(d[name], dtype=np.int64)[:, a, None]

        start = field("prob_next_one_units")
        z = (N - k) * start[:, :, 0] + k * start[:, :, 1]
        c = field("cost_units")
        cost = (N - k) * c[:, :, 0] + k * c[:, :, 1]
        acc = field("observation_accuracy_units")
        posterior = []
        for s in (acc, 16 - acc):
            one = z * s
            mass = one + (N * 16 - z) * (16 - s)
            index, frac = np.divmod(one * N, mass)
            assert index.min() >= 0 and index.max() < N
            posterior.append((mass, index, frac))
        terms.append((field("public_next"), cost, posterior))
    return terms


def update(d, N, terms, V):
    # V is integer ticks at the knots, linearly interpolated at the exact Bayes posterior.
    out = None
    for nxt, c, signals in terms:
        u = c * (S // 16) * 16**3
        for mass, j, f in signals:
            u += d["survival_units"] * ((mass - f) * V[nxt, j] + f * V[nxt, j + 1])
        out = u if out is None else np.minimum(out, u)
    return out


def control_check(d, values):
    V = np.asarray(values, dtype=np.int64)
    N = V.shape[1] - 1
    assert N in (2048, 4096, 8192) and V.shape[0] == d["modes"]
    assert V.min() >= 0 and V.max() <= 16 * S
    denom = N * 16**3
    rem = update(d, N, kernel(d, N), V) - denom * V
    r = Q(int(np.max(np.abs(rem))), denom * S)
    L = Q(int(np.max(abs(np.diff(V, axis=1)))) * N, S)
    span = Q(int(V.max() - V.min()), S)
    beta = Q(d["survival_units"], 16)
    # On each linear piece, the posterior expectation is affine in predictive belief.
    # Its two extrapolated endpoints lie within [min(V)-L,max(V)+L].
    bellman_lip = 4 + beta * (span + 2 * L)
    width = (r + (L + bellman_lip) / (2 * N)) / (1 - beta)
    signal = d["initial_accuracy_units"] * N // 16
    z = Q(int(V[0, signal] + V[0, N - signal]), 2 * S)
    return z - width, z + width


def solve540(d, i):
    N = (2048, 4096, 8192)[i]
    t = kernel(d, N)
    denom = N * 16**3
    V = np.zeros((d["modes"], N + 1), dtype=np.int64)
    for step in range(200):
        v = (update(d, N, t, V) + denom // 2) // denom
        if np.max(abs(v - V)) <= 1:
            break
        V = v
    lo, hi = control_check(d, V)
    return dict(
        kind="infinite_optimum_bounds",
        score=[float(lo), float(hi)],
        exact=[str(lo), str(hi)],
        iterations=step + 1,
        policy=dict(
            rule="exact Bayes filter, greedy one-step lookahead with piecewise "
            "linear continuation; choose first minimizer",
            denominator=S,
            continuation_ticks=V,
        ),
    )
