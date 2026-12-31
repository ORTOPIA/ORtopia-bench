"""Optional deterministic pricing diagnostic. Requires numba. Never used as a gap."""

import numpy as np
from math import log, pi


def terminal(x, limit=320, n=320):
    # Fourier inversion with the discrete left-end rate discount and
    # continuously accumulated rate in the log price, on the same paths.
    K = x["strike"]
    p = x["variance"]
    q = x["rate"]
    dt = x["delta"]
    T = x["T"]
    t = dt * T
    B = x["initial_stock"] * (1 - x["dividend_fraction"]) ** len(x["dividend_dates"])
    k = p["kappa"]
    sig = p["sigma"]
    rho = x["rho_sv"]

    def transform(z):
        c = k - 1j * z * rho * sig
        d = np.sqrt(c * c + sig**2 * (z * z + 1j * z))
        g = (c - d) / (c + d)
        w = np.exp(-d * t)
        C = k * p["level"] / sig**2 * ((c - d) * t - 2 * np.log((1 - g * w) / (1 - g)))
        D = (c - d) / sig**2 * (1 - w) / (1 - g * w)
        a = q["kappa"]
        s = q["sigma"] ** 2
        gamma = np.sqrt(a * a - 2 * s * 1j * z)
        l = (a - gamma) / s
        h = (a + gamma) / s
        e = np.exp(-gamma * dt)
        y = np.zeros_like(z)
        for _ in range(T):
            r = (y - l) / (y - h)
            C += a * q["level"] * (l * dt - 2 / s * np.log((1 - r * e) / (1 - r)))
            y = (l - h * r * e) / (1 - r * e) - dt
        return np.exp(C + D * p["initial"] + q["initial"] * y)

    grid, w = np.polynomial.legendre.leggauss(n)
    z = (grid + 1) * limit / 2
    mass = transform(np.array([0j, -1j]))
    integral = (np.exp(-1j * z * log(K / B)) * (K * transform(z) - B * transform(z - 1j))).imag / z
    return float((K * mass[0].real - B * mass[1].real) / 2 - limit / 2 * (w @ integral) / pi)
