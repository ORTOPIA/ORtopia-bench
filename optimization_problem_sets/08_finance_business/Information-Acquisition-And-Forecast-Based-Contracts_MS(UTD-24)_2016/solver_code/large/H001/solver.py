import os
import time

START = time.monotonic()
BUDGET = int(os.environ["ORTOPIA_SECONDS_LEFT"])
DEADLINE = START + max(0, BUDGET - min(12, max(2, BUDGET * 0.015)))
os.environ["OPENBLAS_NUM_THREADS"] = "2"
os.environ["OMP_NUM_THREADS"] = "2"
os.environ["MKL_NUM_THREADS"] = "2"

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np


def main():
    instance_path = Path(sys.argv[1])
    output_path = Path(sys.argv[2])
    with instance_path.open() as f:
        cfg = json.load(f)
    with np.load(instance_path.parent / "data.npz", allow_pickle=False) as data:
        ticks = data["curvature_ticks"].astype(np.int64)

    def num(key):
        return float(Fraction(str(cfg[key])))

    n = int(cfg["technology_bands"])
    scale = num("technology_scale")
    base = num("effort_base_curvature")
    initial = num("effort_initial_marginal")
    theta = num("prior_sigma")
    theta2 = theta * theta
    noise2 = num("noise_sigma") ** 2
    k = math.sqrt(2 / math.pi)
    k2 = k * k
    rho = (num("emergency_cost") - num("unit_cost")) * k
    m = 65536
    lim = 2 * m
    stride = lim + 1
    dn = float(n)
    curvature = ticks.astype(np.float64) / scale
    cum = np.empty(n + 1)
    cum[0] = 0.0
    cum[1:] = np.cumsum(ticks, dtype=np.int64) / (scale * dn)
    moment = np.empty(n + 1)
    moment[0] = 0.0
    tmp = (np.arange(n, dtype=np.longdouble) + np.longdouble(0.5)) * ticks
    np.cumsum(tmp, out=tmp)
    moment[1:] = tmp / (np.longdouble(scale) * dn * dn)
    del tmp, ticks

    # Integrated curvature, including the partial band at the argument.
    def technology(e, cost=True):
        ne = dn * e
        j = np.minimum(ne.astype(np.int64), n - 1)
        u = ne - j
        c = curvature[j] / dn
        g = initial + base * e + cum[j] + c * (u * u * (3.0 - 2.0 * u))
        if not cost:
            return g
        G = e * (initial + 0.5 * base * e + cum[j]) - moment[j]
        G += (c / dn) * u ** 3 * (1.0 - 0.5 * u)
        return g, G

    def geometry(e):
        s = 1.0 - e
        t = theta * np.sqrt(e * (2.0 - e))
        mis = rho * np.sqrt(theta2 * s * s + noise2)
        return s, t, mis

    def effort_loss(B, L, W):
        return 0.5 * ((B - 1.0 + k * W) ** 2
                      + (L + k * W) ** 2
                      + (2.0 - 2.0 * k2) * W * W)

    best = math.inf
    best_ticks = (m, m // 4, 0)

    def export():
        result = {"decisions": {"contract_ticks": list(best_ticks),
                                "root_accuracy_bits": 48}}
        temp = output_path.with_name(output_path.name + ".tmp")
        with temp.open("w") as f:
            json.dump(result, f, separators=(",", ":"))
        os.replace(temp, output_path)

    def evaluate_codes(codes):
        nonlocal best, best_ticks
        if len(codes) == 0:
            return
        codes = np.unique(codes)
        for start in range(0, len(codes), 24000):
            if best < math.inf and time.monotonic() >= DEADLINE:
                return
            a = codes[start:start + 24000]
            li = a // stride
            vi = a % stride
            L = li / m
            V = vi / m
            lo = np.zeros(len(a))
            hi = np.ones(len(a))
            for _ in range(51):
                e = (lo + hi) * 0.5
                s = 1.0 - e
                p = np.sqrt(e * (2.0 - e))
                below = technology(e, False) * p < s * (k * L * theta + V * theta2 * p)
                lo = np.where(below, e, lo)
                hi = np.where(below, hi, e)
            e = (lo + hi) * 0.5
            _, t, mis = geometry(e)
            W = t * V
            bi = np.maximum(li, np.rint(m * (1.0 - k * W)).astype(np.int64))
            bi = np.minimum(bi, lim)
            _, G = technology(e)
            loss = G + mis + effort_loss(bi / m, L, W)
            j = int(np.argmin(loss))
            if loss[j] < best:
                best = float(loss[j])
                best_ticks = (int(bi[j]), int(li[j]), int(vi[j]))

    evaluate_codes(np.array([(m // 4) * stride, m * stride,
                             (m // 8) * stride + m // 8], dtype=np.int64))
    export()
    saved = best_ticks
    if time.monotonic() >= DEADLINE:
        return

    # With W=t*V, the acquisition equation is k*L+W=d.
    # This profiles the continuous effort loss exactly at fixed d and W cap.
    H = np.array([[1., 0., k], [0., 1., k], [k, k, 2.]])
    pi = np.array([k2, 1., -k])
    pa = np.array([1., 1., -k])
    i_slope = -(pi @ H @ np.array([-k, 0., 1.])) / (pi @ H @ pi)
    a_int = (pa @ H)[0] / (pa @ H @ pa)
    a_slope = -(pa @ H)[2] / (pa @ H @ pa)

    def profile(d, cap):
        lower = np.maximum(0., (d - cap) / k)
        upper = np.minimum(2., d / k)
        switch = (1. - k * d) / (1. - k2)
        r = i_slope * d
        L = np.maximum(lower, np.minimum(upper, np.where(
            r <= switch, r, np.maximum(switch, a_int + a_slope * d))))
        W = d - k * L
        B = np.maximum(L, 1. - k * W)
        return effort_loss(B, L, W), L, W

    def continuous(e):
        s, t, mis = geometry(e)
        g, G = technology(e)
        d = t * g / (theta2 * s)
        val, L, W = profile(d, 2. * t)
        return np.where(d <= 2. * (k + t), val + G + mis, np.inf), L, W / t

    # Obtain a tight incumbent before doing the global interval search.
    size = 32768
    grid = (np.arange(size) + 0.5) / size
    fg, _, _ = continuous(grid)
    mins = np.flatnonzero((fg <= np.r_[np.inf, fg[:-1]]) &
                          (fg <= np.r_[fg[1:], np.inf]) & np.isfinite(fg))
    if len(mins):
        mins = mins[np.argsort(fg[mins])[:64]]
        centers = grid[mins]
        step = 1. / size
        for _ in range(6):
            eg = np.clip(centers[:, None] + step * np.linspace(-1, 1, 33),
                         1.e-13, 1.-1.e-13)
            ff, _, _ = continuous(eg)
            centers = eg[np.arange(len(centers)), np.argmin(ff, axis=1)]
            step /= 16.
        _, L, V = continuous(centers)
        offs = np.arange(-4, 5)
        li = np.clip(np.rint(m * L).astype(np.int64)[:, None, None] +
                     offs[None, :, None], 1, lim)
        vi = np.clip(np.rint(m * V).astype(np.int64)[:, None, None] +
                     offs[None, None, :], 0, lim)
        evaluate_codes((li * stride + vi).ravel())
    if best_ticks != saved:
        export()
        saved = best_ticks

    # Uniformly valid lower bounds over intervals in e. The effort minimizer
    # used for the bound has k*L+W=d(a) and the relaxed cap W<=2*t(b).
    # Scaling (B-1,L,W) toward zero preserves its other constraints.
    schur = 1.0 - k2 / (2.0 - k2)

    def interval_bound(a, b):
        sa, ta, ma = geometry(a)
        _, tb, mb = geometry(b)
        ga, Ga = technology(a)
        da = ta * ga / (theta2 * sa)
        ok = da <= 2. * (k + tb) + 2.e-13
        q, L, _ = profile(np.minimum(da, 2. * (k + tb)), 2. * tb)
        mu = np.divide(2. * q, da, out=np.zeros_like(q), where=da > 0)
        # Lower bound on the derivative of h(e)=t/(theta^2*(1-e)).
        sp = np.clip(math.sqrt(2. / 3.), 1. - b, sa)
        hp = 1. / (theta * sp * sp * np.sqrt(1. - sp * sp))
        d_slope = ga * hp + base * ta / (theta2 * sa)
        slope = ga - rho * theta2 * sa / np.sqrt(theta2 * sa * sa + noise2)
        slope += mu * d_slope
        monotone_bound = q + Ga + mb
        tangent_bound = q + Ga + ma + np.minimum(0., slope * (b - a))
        lb = np.where(ok, np.maximum(monotone_bound, tangent_bound), np.inf)
        return lb, L, da

    def tolerance():
        return 3.e-12 * (1. + abs(best))

    def flattened_ranges(lo, count):
        seq = np.cumsum(count, dtype=np.int64)
        return (np.repeat(lo - (seq - count), count) +
                np.arange(int(seq[-1]), dtype=np.int64))

    # Enumerate only grid points that can have a response inside the interval
    # and enough effort efficiency to improve the incumbent.
    def search_leaves(a, b, lb, L0, da):
        nonlocal saved
        order = np.argsort(lb)
        a, b, lb, L0, da = [x[order] for x in (a, b, lb, L0, da)]
        last_write = time.monotonic()
        for start in range(0, len(a), 96):
            if time.monotonic() >= DEADLINE:
                break
            ix = slice(start, start + 96)
            aa, bb, ll, lp, dl = a[ix], b[ix], lb[ix], L0[ix], da[ix]
            eps = tolerance()
            alive = ll <= best + eps
            if not np.any(alive):
                continue
            aa, bb, ll, lp, dl = [x[alive] for x in (aa, bb, ll, lp, dl)]
            sa, ta, _ = geometry(aa)
            sb, tb, _ = geometry(bb)
            ga = technology(aa, False)
            gb = technology(bb, False)
            ca = ga / (theta2 * sa)
            cb = np.divide(gb, theta2 * sb, out=np.full_like(gb, np.inf), where=sb > 0)
            db = tb * cb
            radius = np.sqrt(2. * np.maximum(0., best + eps - ll) / schur)
            low = m * np.maximum(lp - radius, (dl - 2. * tb) / k)
            high = m * np.minimum(np.minimum(lp + radius, 2.), db / k)
            lmin = np.maximum(1, np.ceil(low - 1.e-6).astype(np.int64))
            lmax = np.minimum(lim, np.floor(high + 1.e-6).astype(np.int64))
            counts = np.maximum(0, lmax - lmin + 1)
            if not np.any(counts):
                continue
            ids = np.repeat(np.arange(len(counts)), counts)
            lx = flattened_ranges(lmin, counts)
            for pos in range(0, len(lx), 48000):
                if time.monotonic() >= DEADLINE:
                    break
                idx = ids[pos:pos+48000]
                li = lx[pos:pos+48000]
                va = m * ca[idx] - k * li / np.maximum(ta[idx], 1.e-100)
                vb = m * cb[idx] - k * li / tb[idx]
                vl = np.ceil(np.clip(va - 1.e-6, 0., lim + 1.)).astype(np.int64)
                vh = np.floor(np.clip(vb + 1.e-6, -1., lim)).astype(np.int64)
                nv = np.maximum(0, vh - vl + 1)
                if np.sum(nv) <= 350000:
                    vi = flattened_ranges(vl, nv)
                    evaluate_codes(np.repeat(li, nv) * stride + vi)
                else:
                    active = np.flatnonzero(nv)
                    for j in active:
                        if time.monotonic() >= DEADLINE:
                            break
                        evaluate_codes(li[j] * stride + np.arange(vl[j], vh[j]+1))
            now = time.monotonic()
            if best_ticks != saved and now - last_write >= 1.:
                export()
                saved = best_ticks
                last_write = now

    parents = np.array([0], dtype=np.int64)
    for depth in range(23):
        if not len(parents) or time.monotonic() >= DEADLINE:
            break
        width = math.ldexp(1., -depth)
        a = parents * width
        b = a + width
        lb, L, d = interval_bound(a, b)
        keep = lb <= best + tolerance()
        if depth == 22:
            search_leaves(a[keep], b[keep], lb[keep], L[keep], d[keep])
        else:
            p = 2 * parents[keep]
            parents = np.column_stack((p, p + 1)).ravel()
    export()


if __name__ == "__main__":
    main()
