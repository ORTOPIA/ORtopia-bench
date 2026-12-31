"""P0531. Price delayed orders against a reflected diffusion after the last receipt."""

import numpy as np
from math import exp, log, sqrt, pi
from scipy.signal import fftconvolve
from scipy.special import ndtr


def delayed(d, step=512, nx=3200, shift=0.048):
    p = d["parameters"]

    r = p["discount_rate"]
    u = p["upward_unit_cost"]
    D = p["downward_unit_cost"]
    L = p["lead_time"]
    mu = p["brownian_drift"]
    v = p["brownian_variance_rate"]
    pr = p["initial_profile"]
    positive = p["holding_cost"]["positive_slope"]
    negative = p["holding_cost"]["negative_slope"]
    a = (sqrt(mu**2 + 2 * r * v) - mu) / v
    b = (sqrt(mu**2 + 2 * r * v) + mu) / v

    def barrier(h, D, upper=False):
        A = (D - positive / r) * b / (a + b) * exp(-a * h)
        B = (D - positive / r) * a / (a + b) * exp(b * h)
        C = A + (positive + negative) * b / ((a + b) * r)
        E = B + (positive + negative) * a / ((a + b) * r)
        if upper:
            E, l = 0.0, -np.inf
        else:
            l = log(b * E / (a * C)) / (a + b)

        def F(x):
            return np.where(
                x < 0,
                -negative / r + C * np.exp(a * x) + E * np.exp(-b * x),
                positive / r + A * np.exp(a * x) + B * np.exp(-b * x),
            )

        def V(x):
            z = np.clip(x, l, h)
            T = np.where(
                z < 0,
                -negative * z / r + C / a * (np.exp(a * z) - 1) - E / b * (np.exp(-b * z) - 1),
                positive * z / r + A / a * (np.exp(a * z) - 1) - B / b * (np.exp(-b * z) - 1),
            )
            base = T + (v / 2 * (a * A - b * B) + mu * F(0)) / r + np.maximum(x - h, 0.0) * D
            return base if upper else base + np.minimum(x - l, 0.0) * F(l)

        return l, F, V

    def dp(upper):

        D0 = p["downward_unit_cost"]
        dt = 1 / step
        D = D0 if upper else D0 - (positive / r - D0) * np.expm1(r * dt)
        h = log((positive + negative) / (positive - r * D)) / b - (0.0 if upper else shift)
        l, F, V = barrier(h, D, upper)
        # exact no-order formula on the negative half-line uses zero left e^(-b x) term
        x = np.arange(-nx * (6 if upper else 2), nx * 3 + 1) / nx
        g = V(x)
        S = round(pr["receipts"][-1]["due_time"] * step)
        jumps = np.zeros(S + 1)
        for q in pr["receipts"]:
            assert (q["due_time"] * step).is_integer()
            jumps[round(q["due_time"] * step)] += q["amount"]
        thresholds = [h]
        floord = []
        sd = sqrt(v * dt)
        m = int(np.ceil(nx * (10 * sd + abs(mu) * dt + max(jumps)))) + 2
        z = np.arange(-m, m + 1) / nx
        dz = 1 / nx

        def kernel(avg):
            w = np.exp(-0.5 * ((z + avg) / sd) ** 2)
            return w / w.sum()

        K = kernel(mu * dt)
        # Expected running cost on [0,dt], via resolvent
        A = -(positive + negative) * a / ((a + b) * r)
        C = (positive + negative) * b / ((a + b) * r)

        def R(y):
            return np.where(
                y < 0,
                -negative * (y + mu / r) / r + C / a * np.exp(a * y),
                positive * (y + mu / r) / r - A / b * np.exp(-b * y),
            )

        cost = R(x) - exp(-r * dt) * fftconvolve(
            R(np.arange(round(x[0] * nx) - m, round(x[-1] * nx) + m + 1) / nx), K, "valid"
        )
        for j in range(S - 1, -1, -1):
            K1 = kernel(mu * dt + jumps[j + 1]) if jumps[j + 1] else K
            pad = np.r_[
                g[0] + (-negative * dz / r if upper else g[1] - g[0]) * np.arange(-m, 0),
                g,
                g[-1] + D * dz * np.arange(1, m + 1),
            ]
            g = cost + exp(-r * dt) * fftconvolve(pad, K1, "valid")
            top = np.argmin(g - D * x)
            thresholds.append(x[top])
            g[top:] = g[top] + D * (x[top:] - x[top])
            if not upper:
                btm = np.searchsorted(x, l)
                slope = (g[btm + 1] - g[btm - 1]) / (2 * dz)
                g[:btm] = g[btm] + slope * (x[:btm] - x[btm])
                floord.append(slope)
        val = g[-1] + D * (pr["initial_content"] - x[-1])
        return val, l, h, min(thresholds), thresholds[::-1], floord

    def check(step, nx, shift, hi=0.44):
        D0 = p["downward_unit_cost"]
        dt = 1 / step
        D = D0 - (positive / r - D0) * np.expm1(r * dt)
        h = log((positive + negative) / (positive - r * D)) / b - shift
        l, F, V = barrier(h, D)
        S = round(pr["receipts"][-1]["due_time"] * step)
        x = l + np.arange(int((hi - l) * nx) + 1) / nx
        sd = sqrt(v * dt)
        m = round(nx * (max(9 * sd + mu * dt, (h - l) * 0.51))) + 1
        z = np.arange(-m, m + 2) / nx
        K = np.diff(ndtr((z - mu * dt) / sd))
        K[0] += ndtr((z[0] - mu * dt) / sd)
        assert z[-1] - z[0] > h - l + 2 / nx
        K[-1] += ndtr((mu * dt - z[-1]) / sd)
        weights = np.zeros(len(x))
        weights[0] = 1
        # Neumann expansion
        n = np.arange(1, 41) * np.pi / (h - l)
        z = x - l
        beta = mu / v
        nodes, ww = np.polynomial.legendre.leggauss(90)

        def integrate(lo, top):
            yy = (lo + top) / 2 + (top - lo) * nodes / 2
            q = yy - l
            y = F(yy) * ww * (top - lo) / 2 * np.exp(beta * q)
            return np.r_[
                np.exp(beta * q) @ y,
                (np.cos(n[:, None] * q) + beta / n[:, None] * np.sin(n[:, None] * q)) @ y,
            ]

        w = integrate(l, 0) + integrate(0, h)
        offset = w[0] * 2 * beta / np.expm1(2 * beta * (h - l))
        coeff = 2 * w[1:] / (h - l) / (1 + (beta / n) ** 2)
        mat = (np.cos(n[:, None] * z) + beta / n[:, None] * np.sin(n[:, None] * z)) * np.exp(
            -beta * z
        )
        # Bound the entire omitted spectral tail uniformly from L-S*dt onward.
        k = 41 * pi / (h - l)
        c = v / 2 * (L - S * dt)
        factor = 2 * max(negative / r, D) * exp(beta * (h - l)) * (1 + beta / k) ** 2
        err = factor * exp(-c * k * k) / (1 - exp(-2 * c * k * pi / (h - l)))
        assert err < 1e-9
        res = []
        for j in range(S):
            t = L - (j + 1) * dt
            a1 = coeff * (mat @ weights)
            # Uniform lower bound in this entire interval using endpoint exponentials.
            res.append(
                offset
                + np.minimum(
                    a1 * np.exp(-v / 2 * (beta**2 + n * n) * t),
                    a1 * np.exp(-v / 2 * (beta**2 + n * n) * (t + dt)),
                ).sum()
                + u * exp(r * L)
            )
            mass = fftconvolve(weights, K)
            weights = mass[m:-m]
            weights[0] += mass[:m].sum()
            weights[-1] += mass[-m:].sum()
        return float(min(res) - err)

    assert mu > 0 and step % 128 == 0 and L > pr["receipts"][-1]["due_time"]
    lo, l, h, minimum, caps, slopes = dp(False)
    hi, _, top, _, rule, _ = dp(True)
    shadow_margin = check(step, max(4000, step * 10), shift)
    assert shadow_margin > 0.01 and minimum > 0.44 and max(slopes) < D
    assert lo < hi
    return dict(
        kind="delayed_reflection_numeric",
        score=[lo - 0.0003, hi + 0.0003],
        policy=dict(step=step, discard_above=rule, tail_cap=top, orders=0),
        dual=dict(tail=[l, h], caps=caps, floor_prices=slopes, margin=shadow_margin),
        space_steps_per_unit=nx,
    )
