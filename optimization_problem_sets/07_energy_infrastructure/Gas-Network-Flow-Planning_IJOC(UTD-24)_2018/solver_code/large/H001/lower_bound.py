"""Compute the H001 hydraulic lower bound from the input, with outward rounding.

Run python lower_bound.py INSTANCE_JSON. Requires NumPy, SciPy and Numba.
"""

import json, math, sys
from pathlib import Path
import os

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from numba import njit
from scipy.optimize import minimize


@njit
def quad(a, b, l, h):
    if a <= 0:
        return h if (a * h + b) * h < (a * l + b) * l else l
    return max(l, min(h, -0.5 * b / a))


# Add a multiplier to each conservation equation and to the hydraulic
# balance on each arc. Split each flow into its two possible directions.
# On a resistor the pressure correction is bounded using both endpoint boxes.
@njit
def evaldual(z, f, t, ep, c, p, h, wp, tp, qmin, qmax, wq, tq, ip, cx, xp, xn, kp, kn, km, pp):
    n = len(p)
    g = np.zeros_like(z)
    coef = wp.copy()
    for i in range(len(f)):
        m = z[n + i] * pp
        coef[f[i]] += c[i] * m
        coef[t[i]] -= m
    pr = np.empty(n)
    total = 0.0
    for i in range(n):
        v = quad(coef[i], -2 * tp[i] * wp[i], p[i], h[i])
        total += wp[i] * (v - tp[i]) ** 2
        pr[i] = v * v
    for i in range(len(ep)):
        v = quad(wq[i], ip[i] - z[ep[i]] - 2 * wq[i] * tq[i], qmin[i], qmax[i])
        total += wq[i] * (v - tq[i]) ** 2 + (ip[i] - z[ep[i]]) * v
        g[ep[i]] = -v
    for i in range(len(f)):
        j = f[i]
        k = t[i]
        m = z[n + i] * pp
        b = z[j] - z[k]
        a = km[i] if m > 0 else kp[i]
        d = km[i] if m < 0 else kn[i]
        x = quad(cx[i] - a * m, b, 0.0, xp[i])
        y = quad(cx[i] + d * m, -b, 0.0, xn[i])
        if ((cx[i] + d * m) * y - b) * y < ((cx[i] - a * m) * x + b) * x:
            x = -y
            a = d
        g[j] += x
        g[k] -= x
        v = c[i] * pr[j] - pr[k] - a * x * abs(x)
        g[n + i] = pp * v
        total += x * x * cx[i] + b * x + m * v
    return -total, -g


def prices(a, steps=640, pp=1.75):
    f = a["f"]
    t = a["t"]
    p = a["pmin"]
    h = a["pmax"]
    R = a["is_res"].astype(bool)
    c = a["c1"].copy()
    c[R] = 1
    L = a["loss"]
    cap = a["capacity"]
    xp = np.minimum(cap, np.sqrt((c * h[f] ** 2 - p[t] ** 2) / L))
    xn = np.minimum(cap, np.sqrt((h[t] ** 2 - c * p[f] ** 2) / L))
    xp[R] = np.minimum(cap, np.sqrt(h[f] * (h[f] - p[t]) / L))[R]
    xn[R] = np.minimum(cap, np.sqrt(h[t] * (h[t] - p[f]) / L))[R]
    kp = L.copy()
    kn = L.copy()
    kp[R] *= (1 + p[t] / h[f])[R]
    kn[R] *= (1 + p[f] / h[t])[R]
    km = L * (1 + R)
    n = len(p)
    warm = np.zeros(n + len(f))
    args = (
        f,
        t,
        a["terminal"],
        c,
        p,
        h,
        a["wp"],
        a["target_p"],
        a["qmin"],
        a["qmax"],
        a["wq"],
        a["target_q"],
        a["injection_price"],
        a["flow_price"],
        xp,
        xn,
        kp,
        kn,
        km,
        pp,
    )
    best = -np.inf
    xx = None

    def fun(x):
        nonlocal best, xx
        obj, g = evaldual(x, *args)
        if -obj > best:
            best = -obj
            xx = x.copy()
        return obj, g

    minimize(
        fun,
        warm,
        jac=True,
        method="L-BFGS-B",
        options={"maxcor": 6, "ftol": 2.0e-14, "maxiter": steps, "maxls": 18},
    )
    return xx[:n], xx[n:] * pp


# All interval endpoints are scaled by S. Round each contribution down.
S = 1 << 42
Z = S * S


def interval(name):
    ar = a[name]
    assert ar.dtype == np.float64 and max(abs(ar)) < 64
    return np.floor(ar * S).astype(np.int64).tolist()


def poly(A, B, l, r):
    assert 0 <= l <= r
    if A > 0 and 2 * A * l <= -B * S <= 2 * A * r:
        return -(B * B) // (4 * A)
    return min(l * (l * A + S * B), r * (r * A + S * B)) // Z


# Convert prices to integer multiples of 1/S. For each term minimize the
# conservative quadratic on the enlarged interval, including its vertex.
def bound(u, m):
    U = np.rint(u * S).astype(np.int64).tolist()
    M = np.rint(m * S).astype(np.int64).tolist()
    assert len(U) == d["nodes"] and len(M) == d["arcs"] and max(map(abs, U + M)) < 2**55
    a0 = interval("pmin")
    a1 = interval("pmax")
    l = a0
    r = [v + 1 for v in a1]
    assert min(l) > 0 and min(r) > max(l)
    add = [0] * len(U)
    flow = [0, 0]
    for i, j, m, b, res, c, loss, price in zip(
        a["f"].tolist(),
        a["t"].tolist(),
        M,
        interval("capacity"),
        a["is_res"].tolist(),
        interval("c1"),
        interval("loss"),
        interval("flow_price"),
        strict=True,
    ):
        assert (
            0 <= i < len(l)
            and 0 <= j < len(l)
            and loss > 0
            and c > 0
            and price > 0
            and b > 0
            and res in (0, 1)
        )
        cap = b + 1
        add[j] -= m
        if res:
            add[i] += m
            kmin = S + min((l[i] * S) // r[j], (l[j] * S) // r[i])
            kmax = 2 * S
            top = (r[i] * (r[i] - l[j])) * S
            low = (r[j] * (r[j] - l[i])) * S
        else:
            add[i] += min(c * m, (c + 1) * m) // S
            kmin = kmax = S
            top = (c + 1) * r[i] ** 2 - l[j] ** 2 * S
            low = r[j] ** 2 * S - c * l[i] ** 2
        b = U[i] - U[j]
        xp = min(cap, math.isqrt(top // loss) + 1)
        xn = min(cap, math.isqrt(low // loss) + 1)
        pcoef = price + min(-m * (loss + 1) * kmax, -m * loss * kmin) // Z
        ncoef = price + min(m * (loss + 1) * kmax, m * loss * kmin) // Z
        flow[res] += min(poly(pcoef, b, 0, xp), poly(ncoef, -b, 0, xn))
    pval = 0
    for i, (v, t) in enumerate(zip(interval("wp"), interval("target_p"), strict=True)):
        assert v > 0 and t > 0
        pval += poly(v + add[i], (-2 * (v + 1) * (t + 1)) // S, l[i], r[i]) + v * t * t // Z
    qval = 0
    for node, v, t, b, L, H in zip(
        a["terminal"].tolist(),
        interval("wq"),
        interval("target_q"),
        interval("injection_price"),
        interval("qmin"),
        interval("qmax"),
        strict=True,
    ):
        assert v > 0 and L <= H and 0 <= node < len(U)
        if L > 0:
            x0 = L
            x1 = H + 1
            bill = b - U[node]
            goal = t
        else:
            x0 = -H - 1
            x1 = -L
            bill = U[node] - b - 1
            goal = -t - 1
        assert x0 > 0 and x1 >= x0 and goal > 0
        qval += poly(v, bill + (-2 * (v + 1) * (goal + 1)) // S, x0, x1) + v * goal * goal // Z
    return (pval + qval + sum(flow)) * 10**6 // S / 10**6


if __name__ == "__main__":
    p = Path(sys.argv[1])
    d = json.loads(p.read_bytes())
    with np.load(p.with_name(d["data_file"]), allow_pickle=False) as archive:
        a = dict(archive)
    assert len(set(map(int, a["terminal"]))) == len(a["terminal"])
    print(json.dumps(dict(lower_bound=bound(*prices(a)))))
