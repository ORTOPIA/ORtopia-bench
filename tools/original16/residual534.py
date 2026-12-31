"""Discounted Bellman residuals using affine moments of the continuous market."""

import numpy as np
from scipy.fft import dctn, idctn, rfft, irfft
from math import pi, log


def tails(d, L, vmax, rmax):
    from scipy.stats import ncx2
    from scipy.integrate import solve_ivp

    tt = np.arange(1, d["T"] + 1) * d["delta"]

    def cir(p, y):
        k = p["kappa"]
        b = p["sigma"] ** 2
        w = np.exp(-k * tt)
        h = b * (1 - w) / (4 * k)
        return ncx2.sf(y / h, 4 * k * p["level"] / b, w * p["initial"] / h)

    v = d["variance"]
    r = d["rate"]
    x0 = log(
        d["initial_stock"] * (1 - d["dividend_fraction"]) ** len(d["dividend_dates"]) / d["strike"]
    )

    def chernoff(k):
        def rhs(t, y):
            a, b, c = y
            return [
                0.5 * k * (k - 1)
                + (k * d["rho_sv"] * v["sigma"] - v["kappa"]) * a
                + 0.5 * v["sigma"] ** 2 * a * a,
                k - r["kappa"] * b + 0.5 * r["sigma"] ** 2 * b * b,
                v["kappa"] * v["level"] * a + r["kappa"] * r["level"] * b,
            ]

        def end(t, y):
            return 250 - max(y[0], y[1])

        end.terminal = True
        sol = solve_ivp(
            rhs, (0, tt[-1]), np.zeros(3), events=end, t_eval=tt, rtol=1.0e-10, atol=1.0e-11
        )
        a, b, c = sol.y
        res = np.ones(len(tt))
        res[: len(a)] = np.exp(k * x0 - abs(k) * L + a * v["initial"] + b * r["initial"] + c)
        return res

    prob = cir(v, vmax) + cir(r, rmax)
    for side in (1, -1):
        prob += np.min([chernoff(side * k) for k in np.arange(9, 25.5, 0.5)], axis=0)
    return prob


def flow(p, u, volatility, rho=0):
    # Riccati transition for terminal coefficient b, with frequency u in log stock.
    k = p["kappa"]
    sigma = p["sigma"]
    s = sigma**2
    c = k - 1j * rho * sigma * u
    gamma = np.sqrt(c * c + s * (u * u + 1j * u if volatility else -2j * u))
    l = (c - gamma) / s
    h = (c + gamma) / s

    def advance(b, t):
        r = (b - l) / (b - h)
        w = np.exp(-gamma * t)
        C = k * p["level"] * (l * t - 2 / s * np.log((1 - r * w) / (1 - r)))
        D = (l - h * r * w) / (1 - r * w)
        return C, D

    return advance


def moments(p, u, horizon, n, dt, variance, rho=0.0):
    step = flow(p, u[:, None], variance, rho)
    freq = np.arange(-n + 1, n) * pi / horizon
    b = 1j * freq[None, :]
    C, D = step(b, dt)
    if not variance:
        D -= dt

    def transition(nodes):
        return 0.5 * (
            np.exp(C[:, :n][:, ::-1, None] + D[:, :n][:, ::-1, None] * nodes)
            + np.exp(C[:, n - 1 :, None] + D[:, n - 1 :, None] * nodes)
        )

    return transition


def forward(p, u, horizon, n, dt, T, variance, rho=0.0):
    step = flow(p, u[:, None], variance, rho)
    freq = np.arange(-n + 1, n) * pi / horizon
    b = 1j * freq[None, :]
    C = 0.0
    values = []
    for t in range(1, T + 1):
        if variance:
            C, D = step(b, t * dt)
        else:
            z, b = step(b, dt)
            b -= dt
            C = C + z
            D = b
        moment = np.exp(C + D * p["initial"])
        values.append(0.5 * (moment[:, :n][:, ::-1] + moment[:, n - 1 :]))
    return values


def fit(f, M, N, J):
    a = rfft(f, axis=0)[:M] / len(f)
    a = dctn(a, axes=(1, 2))[:, :N, :J] / (f.shape[1] * f.shape[2])
    a[:, 0, :] *= 0.5
    a[:, :, 0] *= 0.5
    return a.copy()


def grid(coeff, shape):
    k, n, m = shape
    a = coeff.copy()
    a[:, 0, :] *= 2
    a[:, :, 0] *= 2
    a = idctn(a, type=2, axes=(1, 2), s=(n, m)) * (n * m)
    return irfft(a, n=k, axis=0) * k


def evaluate(
    d,
    M=170,
    N=22,
    J=18,
    m=299,
    n=38,
    j=32,
    folder=None,
    replay=False,
    verbose=True,
    offset=0.0,
    early=None,
):
    T = d["T"]
    dt = d["delta"]
    p = d["variance"]
    q = d["rate"]
    rho = d["rho_sv"]
    K = d["strike"]
    S = d["initial_stock"]
    f = 1 - d["dividend_fraction"]
    dates = d["dividend_dates"]
    assert d["rho_sr"] == d["rho_vr"] == 0.0 and M < m and N < n and J < j
    L = 1.90
    vmax = 0.32
    rmax = 0.18
    x0 = log(S * f ** len(dates) / K)
    shape = (2 * m - 1, n, j)
    u = np.arange(m) * pi / L
    shift = offset * (2 * L / shape[0])
    assert 0 <= offset <= 0.5 and (offset == 0 or replay)
    phase = np.exp(1j * u * shift)
    logx = np.fft.fftfreq(shape[0]) * 2 * L + shift
    nodes = lambda length, count: length * (np.arange(count) + 0.5) / count
    v = nodes(vmax, n)
    r = nodes(rmax, j)
    trans_v = moments(p, u[:M], vmax, N, dt, True, rho)
    trans_r = moments(q, u[:M], rmax, J, dt, False)
    V = trans_v(v).transpose(0, 2, 1).copy()
    R = trans_r(r)
    sv = trans_v(np.array([p["initial"]]))[:, :, 0]
    sr = trans_r(np.array([q["initial"]]))[:, :, 0]
    fv = forward(p, u, vmax, n, dt, T, True, rho)
    fr = forward(q, u, rmax, j, dt, T, False)

    # Smooth periodic extension for integrating the European put.
    def taper(x):
        z = np.clip((np.abs(x) - 1.28) / (L - 1.28), 0.0, 1.0)
        return 1.0 - z**3 * (10.0 - 15 * z + 6 * z * z)

    points = 2**16
    nodes_x = np.fft.fftfreq(points) * 2 * L
    g = rfft(K * np.maximum(0.0, 1.0 - np.exp(nodes_x)) * taper(nodes_x))[:m] / points
    mv = flow(p, u, True, rho)
    mr = flow(q, u, False)
    C = D = 0.0
    assert m >= 299
    g[299:] = 0.0

    def size(c):
        return np.abs(c[0]).sum() + 2 * np.abs(c[1:]).sum()

    gm = size(g)
    tail = tails(d, L, vmax, rmax)
    # Exact affine moments of the chosen surrogate terminal payoff. Compare
    # this payoff with the real put using the folded one-dimensional marginal.
    moments_T = np.exp(1j * x0 * u) * fv[-1][:, 0] * fr[-1][:, 0]
    base = float((2 * (moments_T @ g) - moments_T[0] * g[0]).real)
    payoff = K * np.maximum(0.0, 1.0 - np.exp(nodes_x))
    diff = payoff - irfft(g, n=points) * points
    density = irfft(moments_T.conj(), n=points)
    terminal_loss = [np.maximum(density, 0.0) @ np.maximum(sign * diff, 0.0) for sign in (-1, 1)]
    tail_loss = (K + gm) * tail[-1]
    a = np.zeros((M, N, J), dtype=complex)
    losses = []
    if early is not None:
        assert replay and 0 < early < T - 1
        a = np.load(folder / f"t{early+1:03}.npy", allow_pickle=False)
    for t in range(T - 1, 0, -1):
        A, B = mv(0.0, (T - t) * dt)
        dc, D = mr(D, dt)
        C += dc
        D -= dt
        if early is not None and t > early:
            continue
        ec = (g * np.exp(A + C))[:, None, None] * np.exp(
            B[:, None, None] * v[:, None] + D[:, None, None] * r
        )
        european = irfft(ec * phase[:, None, None], n=shape[0], axis=0) * shape[0]
        intrinsic = K * np.maximum(0.0, 1.0 - np.exp(logx) / f ** sum(day > t for day in dates))
        future = irfft((V @ a @ R) * phase[:M, None, None], n=shape[0], axis=0) * shape[0]
        # Also allow locking in the European value by committing to maturity.
        target = np.maximum(np.maximum(0.0, future), intrinsic[:, None, None] - european)
        old_size = size(a)
        path = folder / f"t{t:03}.npy" if folder else None
        if replay:
            a = np.load(path, allow_pickle=False)
            assert a.shape == (M, N, J)
        else:
            a = fit(target * taper(logx)[:, None, None], M, N, J)
            if path:
                with path.open("xb") as file:
                    np.save(file, a, allow_pickle=False)
        tail_loss += (K + gm + old_size + size(a)) * tail[t - 1]
        err = target - grid(a * phase[:M, None, None], shape)
        weight = (
            np.exp(1j * (x0 - shift) * u)[:, None, None]
            * fv[t - 1][:, :, None]
            * fr[t - 1][:, None, :]
        )
        weight[:, 1:, :] *= 2
        weight[:, :, 1:] *= 2
        w = grid(weight.conj(), shape) / np.prod(shape)
        neg_mass = -np.minimum(w, 0.0).sum()
        w = np.maximum(w, 0.0)
        plus = (w * np.maximum(err, 0.0)).sum()
        minus = (w * np.maximum(-err, 0.0)).sum()
        losses.append([t, minus, plus, neg_mass])
        if verbose and (t % 20 == 0 or t < 3):
            print(t, np.sum(losses, 0)[1:], flush=True)
    if early is not None:
        return dict(grid=[M, N, J, m, n, j], offset=offset, losses=losses)
    s = np.exp(1j * u[:M] * x0) * np.einsum("ij,ijk,ik->i", sv, a, sr)
    start = max(0.0, float((2 * s.sum() - s[0]).real))
    l, h = np.sum(losses, 0)[1:3] + terminal_loss + tail_loss
    score = [max(0.0, K - S, base + start - l), max(0.0, K - S, base + start + h)]
    return dict(
        score=score,
        terminal=base,
        premium=start,
        losses=losses,
        grid=[M, N, J, m, n, j],
        terminal_loss=terminal_loss,
        tail_loss=tail_loss,
        offset=offset,
    )
