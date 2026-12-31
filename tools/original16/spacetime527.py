"""Bound spatial occupation by both ends of each non-service interval."""

from common import np
from overlap527 import mean_box
from occupation527 import moment
from scipy.signal import fftconvolve


def tangents(a, b, x, y):
    # Exact integral and first derivatives for a rectangle centered at 0.
    f = g = h = 0.0
    center = 4 * mean_box(a / 2, b / 2) / (a * b)
    for i in (-1, 1):
        for j in (-1, 1):
            u = a / 2 + i * x
            v = b / 2 + j * y
            r = np.hypot(u, v)
            f += moment(u, v)
            g += i * 0.5 * (v * r + u * u * np.arcsinh(v / np.maximum(u, 1.0e-50)))
            h += j * 0.5 * (u * r + v * v * np.arcsinh(u / np.maximum(v, 1.0e-50)))
    return f / (a * b) - center, g / (a * b), h / (a * b)


def recover(d, limit, n=112, steps=96):
    a, b = d["sides"]
    lam = d["arrival_rate"]
    s = np.array(d["service_times"])
    p = np.array(d["service_probabilities"])
    rho = lam * (p @ s)
    center = 4 * mean_box(a / 2, b / 2) / (a * b)
    # Lower absolute coordinate of each grid cell.
    x, y = np.meshgrid(
        np.abs(np.arange(n) - (n - 1) * 0.5) - 0.5, np.abs(np.arange(n) - (n - 1) * 0.5) - 0.5
    )
    x *= a / n
    y *= b / n
    radial = np.hypot(x, y)
    # For any even nonnegative cell weight, symmetry places the best
    # unknown free position at the center in the weighted integral.
    floor = p @ s + lam * (p @ (s * s)) / 2 + rho * center + (1.0 - rho) * radial
    assert limit > floor.mean()
    tx, ty = np.meshgrid(np.arange(1 - n, n), np.arange(1 - n, n))
    distance = np.hypot(np.maximum(0.0, abs(tx) - 1) * a / n, np.maximum(0.0, abs(ty) - 1) * b / n)
    step = np.hypot(a, b) / 2 / steps
    ans = 0.0
    for j in range(1, steps + 1):
        u = j * step
        h = 2 * u
        # Support at three possible points, using gradient signs and
        # Euclidean displacement. No policy is restricted to these points.
        premium = np.zeros_like(x)
        for fraction in (0.0, 0.72, 1.0):
            z = np.maximum(0.0, 1.0 - fraction * u / np.maximum(1.0e-50, radial))
            f, g, k = tangents(a, b, x * z, y * z)
            lb = f + (1.0 - z) * (x * g + y * k) - u * np.hypot(g, k)
            premium = np.maximum(premium, lb - 2.0e-10)
        if not premium.any():
            break
        pbad = min(1.0, lam * (limit + h) * min(1.0, np.pi * h * h / (a * b)))
        keep = int((1 - pbad) * n * n)
        best = 2 * np.sort(premium.ravel())[:keep].sum() / (n * n)
        kernel = (distance <= h + 1.0e-8).astype(float) / (n * n)
        mass = fftconvolve(np.ones_like(x), kernel, mode="valid")
        for cut in (1.0, 0.55, 0.26, 0.11):
            q = np.minimum(premium, premium.max() * cut)
            # Upper bound on lost end pressures on short gaps, assigned
            # to the earlier arrival regardless of which one is served first.
            G = q * mass + fftconvolve(q, kernel, mode="valid") + 1.0e-9
            G = (G + G[::-1, :] + G[:, ::-1] + G[::-1, ::-1]) / 4
            top = G.max()
            missed = lam * (top * limit - ((top - G) * floor).mean() + h * G.mean())
            best = max(best, 2 * q.mean() - missed)
        ans += lam * step * best
    return max(0.0, ans - 1.0e-7)
