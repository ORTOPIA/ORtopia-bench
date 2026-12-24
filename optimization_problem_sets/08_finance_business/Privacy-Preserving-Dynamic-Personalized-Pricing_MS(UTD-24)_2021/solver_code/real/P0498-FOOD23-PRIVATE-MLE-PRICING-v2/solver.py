import os
import time

START = time.monotonic()
SECONDS = int(os.environ["ORTOPIA_SECONDS_LEFT"])
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.ndimage import maximum_filter1d
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order, connected_components, maximum_flow
from scipy.special import expit, ndtr, ndtri


class Model:
    def __init__(self, data):
        a = data["algorithm"]
        self.c = np.array([int(k == "late") for k in data["contexts"]])
        self.sign = 2 * self.c - 1
        self.T = len(self.c)
        self.P = P = data["max_tick"]
        self.J = J = data["bins"]
        self.dt, self.dj = data["move_cents"], data["bin_cents"]
        self.rho, self.D = a["rho"], a["D_infty"]
        k = math.ceil(math.log2(self.T))
        dc = a["delta1"] / (2 * k)
        ec = a["eps1"] / (2 * k * math.log(1 / dc))
        self.csd = math.sqrt(2 * math.log(1.25 / dc)) / ec
        dp = a["delta2"] / (2 * self.D)
        e = a["eps2"] / (2 * math.sqrt(2 * self.D * math.log(1 / dp)))
        self.r = max(self.rho, 2 * a["K"] * a["G"] / e)
        self.nu = (a["BY"] + 1) * a["G"] * math.sqrt(8 * math.log(2 / dp) + 4 * e) / e
        self.scale = self.nu / self.r
        self.b = np.full((2, P + 1), -np.inf)
        mag = data["regime_magnitude"]
        for c, name in enumerate(("early", "late")):
            h = data["histograms"][name]
            counts = np.zeros(P + 1)
            for p, n in h.items():
                if p != "refuse":
                    counts[int(p)] += n
            g = np.cumsum(counts[::-1])[::-1] / sum(h.values())
            ok = (g > 0) & (g < 1)
            v = math.cosh(mag) * (1 - 2 * g[ok])
            s = np.sqrt(v * v + 4 * g[ok] * (1 - g[ok]))
            q = np.where(v >= 0, 2 * g[ok] / (s + v), (s - v) / (2 * (1 - g[ok])))
            self.b[c, ok] = np.log(q)
            self.b[c, g == 1] = np.inf
        signs = np.array([-1., 1.])[:, None, None]
        self.prob = expit(self.b[:, None, :] + signs * np.array([-mag, mag])[None, :, None])
        self.rev = self.prob * np.arange(P + 1)[None, None, :]
        # On this instance optimism adds the same, non-clipping term at every price.
        assert np.max(expit(self.b + 2) * np.arange(P + 1) / P) + a["gamma"] / math.sqrt(self.rho) < 1

        # Inverse estimated revenue is affine in exp(-phi * theta).
        # Its lower envelope gives the exact price regions of each corridor.
        self.lines = [[], []]
        for c in range(2):
            odds = np.exp(-self.b[c])
            for x in range(1, P + 1):
                ps, starts = [], []
                for p in range(max(1, x - data["width"]), x + 1):
                    if not np.isfinite(odds[p]):
                        continue
                    while ps:
                        h = ps[-1]
                        cross = (odds[p] / p - odds[h] / h) / (1 / h - 1 / p)
                        if cross > starts[-1]:
                            break
                        ps.pop()
                        starts.pop()
                    if not ps:
                        cross = -np.inf
                    ps.append(p)
                    starts.append(cross)
                if ps:
                    l = np.searchsorted(starts, math.exp(-2), side="right") - 1
                    u = np.searchsorted(starts, math.exp(2), side="right")
                    self.lines[c].append((np.log(starts[l + 1:u]), np.array(ps[l:u], np.int16)))
                else:
                    self.lines[c].append((np.empty(0), np.array([x], np.int16)))
        ns = max(len(p) for row in self.lines for _, p in row)
        self.cut = np.full((2, P, ns - 1), np.inf)
        self.price = np.zeros((2, P, ns), dtype=np.int16)
        self.zero = np.empty((2, P), dtype=np.int16)
        self.bins = ndtri(np.arange(1, J) / J) * self.scale
        self.ends = np.r_[-np.inf, self.bins, np.inf]
        self.z = np.linspace(-8., 8., 161)
        self.F = ndtr(self.z)
        self.spline_basis = CubicSpline(self.z, np.eye(len(self.z)), axis=0)
        self.records = []
        for c in range(2):
            rs = []
            sg = 2 * c - 1
            for x, (cut, p) in enumerate(self.lines[c]):
                self.cut[c, x, :len(cut)] = cut
                self.price[c, x, :len(p)] = p
                self.zero[c, x] = p[np.searchsorted(cut, 0., side="right")]
                ends = np.unique(np.r_[self.ends, sg * cut])
                lo, hi = ends[:-1], ends[1:]
                mid = (np.maximum(lo, -4.) + np.minimum(hi, 4.)) / 2
                j = np.searchsorted(self.bins, mid, side="right")
                pp = p[np.searchsorted(cut, sg * mid, side="right")]
                rs.append((lo / self.scale, hi / self.scale, j * P + x, pp))
            lo, hi, cell, pp = (np.concatenate(z) for z in zip(*rs))
            z = np.unique(np.r_[lo, hi])
            inside = np.abs(z) <= self.z[-1]
            self.records.append((z, np.searchsorted(z, lo), np.searchsorted(z, hi),
                                 cell, pp, self.rev[c][:, pp], ndtr(z), inside))

        # A Chebyshev representation makes the history a vector of sufficient
        # statistics for numerical integration and the one-dimensional fit.
        self.deg = degree = 18
        self.ni = 6
        cheb = np.polynomial.chebyshev.chebvander
        roots = np.cos(np.pi * (np.arange(degree + 1) + .5) / (degree + 1))
        values = signs * expit(self.b[:, :, None] + signs * (2 * roots))
        self.coef = np.ascontiguousarray(values @ np.linalg.inv(cheb(roots, degree)).T)
        self.vander = np.ascontiguousarray(cheb(self.z * self.scale / 2, degree).T)
        self.delta = np.repeat(self.coef[:, None, :, :self.ni], 2, axis=1)
        self.delta[:, :, :, 0] -= signs * self.prob
        transform = np.zeros((degree + 1, degree + 1))
        for i in range(degree + 1):
            transform[i, :i + 1] = np.polynomial.chebyshev.cheb2poly(np.eye(degree + 1)[i, :i+1])
        self.transform = transform

    def action(self, c, x, theta):
        s = theta[:, None] * (2 * c - 1)
        x = x - 1
        return self.price[c, x, np.count_nonzero(s >= self.cut[c, x], axis=1)]

    def reward_model(self, x, want_jump=False):
        baseline = np.empty((self.T - 1, 2))
        at_zero = np.empty_like(baseline)
        linear = np.zeros(baseline.shape + (len(self.z),))
        jumps = []
        for t, c in enumerate(self.c[1:]):
            borders = list(self.bins)
            for j, p in enumerate(x[t]):
                z = (2 * c - 1) * self.lines[c][p - 1][0]
                borders.extend(z[(z > self.ends[j]) & (z < self.ends[j + 1])])
            b = np.unique(borders)
            ends = np.r_[-3., b, 3.]
            mid = (ends[1:] + ends[:-1]) / 2
            pp = self.action(c, x[t, np.searchsorted(self.bins, mid, side="right")], mid)
            take = pp[:-1] != pp[1:]
            z = b[take] / self.scale
            diff = self.rev[c][:, pp[:-1][take]] - self.rev[c][:, pp[1:][take]]
            baseline[t] = self.rev[c][:, pp[-1]] + diff @ ndtr(z)
            at_zero[t] = self.rev[c, :, self.zero[c, x[t, self.J // 2] - 1]]
            inside = np.abs(z) <= self.z[-1]
            linear[t] = diff[:, inside] @ self.spline_basis(z[inside])
            jumps.append((z, diff))
        if not want_jump:
            return baseline, at_zero, linear
        z = np.unique(np.concatenate([j[0] for j in jumps]))
        acc = np.zeros((self.T + 1, 2, len(z)))
        for t, (b, d) in enumerate(jumps):
            acc[t + 2][:, np.searchsorted(z, b)] = d
        acc.cumsum(axis=0, out=acc)
        v = np.polynomial.chebyshev.chebvander(z * self.scale / 2, self.deg)
        return z, acc, np.ascontiguousarray(v.T), v[:, :self.ni].copy()

    def scores(self, corr, atom, influence=None, alpha=1.):
        out = np.empty((self.T - 1, self.J, self.P))
        for t, c in enumerate(self.c[1:]):
            z, lo, hi, cell, p, rev, f, inside = self.records[c]
            w = 1. - atom[t]
            integ = w[:, None] * f
            integ[:, inside] += CubicSpline(self.z, corr[t], axis=-1)(z[inside])
            np.clip(integ, 0., w[:, None], out=integ)
            mass = np.maximum(0., integ[:, hi] - integ[:, lo])
            p0 = self.zero[c]
            zero = self.rev[c][:, p0]
            vals = rev
            if influence is not None and alpha:
                num, den = influence
                adj = alpha * num[t] / np.maximum(den[t, :, :, None], 1.)
                jj = cell // self.P
                ex = np.zeros_like(rev)
                for i in range(self.ni):
                    ex += adj[:, jj, i] * self.delta[c, :, :, i][:, p]
                vals = rev + ex
                zero = zero + np.einsum("md,mpd->mp", adj[:, -1], self.delta[c][:, p0])
            q = np.bincount(cell, weights=.5 * np.sum(vals * mass, axis=0),
                            minlength=self.J * self.P).reshape(self.J, self.P)
            q[self.J // 2] += .5 * np.sum(zero * atom[t, :, None], axis=0)
            out[t] = q
        return out


def schedule(m, rng, n, only_atom=False):
    blocks = np.zeros(((m.T - 1).bit_length(), n))
    lam = np.full(n, float(m.rho))
    fits = np.zeros(n, dtype=np.int8)
    mat = np.empty((m.T - 1, n), dtype=bool) if not only_atom else None
    counts = np.empty(m.T - 1, dtype=np.int64) if only_atom else None
    for t in range(m.T - 1):
        j = t + 1
        u = (j & -j).bit_length() - 1
        blocks[:u] = 0.
        blocks[u] = m.csd * rng.standard_normal(n)
        a = (j + m.rho) + blocks.sum(axis=0)
        take = (a > 2 * lam) & (fits < m.D)
        lam[take] = a[take]
        fits[take] += 1
        if only_atom:
            counts[t] = np.count_nonzero(fits == 0)
        else:
            mat[t] = take
    return counts if only_atom else mat


def fit_polynomial(m, poly, ys, w):
    h = (poly @ m.transform).T
    v = np.clip(-w / m.r, -2., 2.)
    stable = 0
    for _ in range(14):
        u = v * .5
        slope = np.zeros_like(v)
        f = h[-1].copy()
        for i in range(len(h) - 2, -1, -1):
            slope *= u
            slope += f
            f *= u
            f += h[i]
        step = (m.r * v + f - ys + w) / (m.r + .5 * slope)
        new = np.clip(v - step, -2., 2.)
        stable = stable + 1 if np.max(np.abs(v - new)) < 1.e-12 else 0
        v = new
        if stable >= 2:
            break
    return v


BATCH = 8192


def simulate(m, x, ns, seed, deadline, learn=False, value=None):
    rng = np.random.default_rng(seed)
    T, J = m.T, m.J
    total = np.zeros((T - 1, 2, len(m.z)))
    if learn:
        zj, rj, vj, ij = m.reward_model(x, True)
        numer = np.zeros((T - 1, 2, J + 1, m.ni))
        denom = np.zeros((T - 1, 2, J + 1))
    obs = []
    done = 0
    size = BATCH
    half = size // 2
    market = (np.arange(size) >= half).astype(np.intp)
    for _ in range(ns // size):
        if time.monotonic() >= deadline:
            break
        u0 = rng.random(size)
        uy = rng.random((T, size))
        events = schedule(m, rng, half)
        w = rng.standard_normal((m.D, half // 2))
        w = m.nu * np.concatenate((w, -w, w, -w), axis=1)
        if learn:
            until = np.empty((T - 1, half), dtype=np.int16)
            nex = np.full(half, T, dtype=np.int16)
            for t in range(T - 2, -1, -1):
                until[t] = nex
                nex[events[t]] = t + 1
            updates = np.zeros((T - 1, size, m.ni))
            visits = np.empty((T - 1, size), dtype=np.int16)
        theta = np.zeros(size)
        fits = np.zeros(size, dtype=np.intp)
        ys = np.zeros(size)
        poly = np.zeros((size, m.deg + 1))
        prev = np.zeros((size, len(m.z)))
        acc = np.zeros((2, len(m.z)))
        corr = np.empty_like(total)
        for t, c in enumerate(m.c):
            if t == 0:
                # At a continuous price between successive ticks the tail is
                # the tail at its ceiling. The first reward is policy invariant.
                p = np.maximum(1, np.ceil(m.P * u0).astype(np.int16))
            else:
                corr[t - 1] = acc
                if not learn and not events[t:].any():
                    corr[t:] = acc
                    break
                bins = np.minimum(J - 1, (J * ndtr(theta / m.scale)).astype(np.intp))
                p = m.action(c, x[t - 1, bins], theta)
                if learn:
                    visits[t - 1] = np.where(fits == 0, J, bins)
                if t == T - 1:
                    break
            ys += m.sign[t] * (uy[t] < m.prob[c, market, p])
            poly += m.coef[c, p]
            active = np.flatnonzero(events[t])
            h = len(active)
            if not h:
                continue
            ids = np.r_[active, active + half]
            cf = poly[ids]
            response = ys[ids]
            f = cf @ m.vander
            f -= response[:, None]
            f /= m.nu
            f += m.z
            ndtr(f, out=f)
            # The known Gaussian component is removed as a control variate.
            f -= m.F
            diff = f - prev[ids]
            acc[0] += diff[:h].sum(axis=0)
            acc[1] += diff[h:].sum(axis=0)
            prev[ids] = f
            if learn and len(zj):
                q = (cf @ vj - response[:, None]) / m.nu + zj
                np.square(q, out=q)
                q *= -.5
                np.exp(q, out=q)
                q *= 1 / (math.sqrt(2 * math.pi) * m.nu)
                end = until[t, active]
                q[:h] *= rj[end, 0] - rj[t + 1, 0]
                q[h:] *= rj[end, 1] - rj[t + 1, 1]
                updates[t, ids] = q @ ij
            theta[ids] = fit_polynomial(m, cf, response, w[fits[ids], ids])
            fits[ids] += 1
        if learn:
            carry = np.zeros((size, m.ni))
            for t in range(T - 2, -1, -1):
                if t + 1 < T - 1:
                    carry += updates[t + 1]
                index = visits[t] + (J + 1) * market
                denom[t] += np.bincount(index, minlength=2 * (J + 1)).reshape(2, J + 1)
                for i in range(m.ni):
                    numer[t, :, :, i] += np.bincount(index, weights=carry[:, i],
                                                     minlength=2 * (J + 1)).reshape(2, J + 1)
        if value is None:
            total += corr
        else:
            obs.append(np.sum(corr * value) / size)
        done += size
    if value is not None:
        return np.array(obs)
    return total * (2. / max(1, done)), (numer, denom) if learn else None, done


def picked(s, x):
    return np.take_along_axis(s, x[..., None] - 1, axis=-1)[..., 0]


def forward(s, dt, lo=None, hi=None):
    w = np.empty_like(s)
    p = np.arange(1, s.shape[-1] + 1)
    for t in range(len(s)):
        w[t] = s[t] if not t else s[t] + maximum_filter1d(
            w[t - 1], 2 * dt + 1, axis=-1, mode="constant", cval=-np.inf)
        if lo is not None:
            w[t, (p < lo[t, :, None]) | (p > hi[t, :, None])] = -np.inf
    return w


def paths(s, dt):
    w = forward(s, dt)
    x = np.empty(s.shape[:2], dtype=np.int32)
    idx = np.arange(s.shape[1])
    p = w[-1].argmax(axis=-1)
    x[-1] = p + 1
    offset = np.arange(-dt, dt + 1)
    for t in range(len(s) - 2, -1, -1):
        q = np.clip(p[:, None] + offset, 0, s.shape[-1] - 1)
        p = q[idx, np.argmax(w[t, idx[:, None], q], axis=1)]
        x[t] = p + 1
    return x


def envelope(x, dt, dj, upper):
    x = x.copy()
    for axis, d in enumerate((dt, dj)):
        z = np.swapaxes(x, 0, axis)
        op, shift = (np.minimum, d) if upper else (np.maximum, -d)
        for t in range(1, len(z)):
            z[t] = op(z[t], z[t - 1] + shift)
        for t in range(len(z) - 2, -1, -1):
            z[t] = op(z[t], z[t + 1] + shift)
    return x


def arcs(shape, dt, dj):
    g = np.arange(np.prod(shape), dtype=np.int32).reshape(shape)
    a = np.r_[g[:-1].ravel(), g[:, :-1].ravel()]
    b = np.r_[g[1:].ravel(), g[:, 1:].ravel()]
    d = np.r_[np.full(g[:-1].size, dt, np.int32), np.full(g[:, :-1].size, dj, np.int32)]
    return np.r_[a, b], np.r_[b, a], np.r_[d, d]


def closed_set(w, a, b):
    n = len(w)
    mass = w[w > 0].sum()
    if mass < 1.e-13:
        return np.empty(0, dtype=np.int32)
    g = np.rint(w * min(1.e13, 700000000 / mass)).astype(np.int32)
    pos = np.flatnonzero(g > 0).astype(np.int32)
    neg = np.flatnonzero(g < 0).astype(np.int32)
    if not len(neg):
        return np.arange(n, dtype=np.int32)
    inf = int(g[pos].sum()) + 1
    row = np.r_[np.full(len(pos), n, dtype=np.int32), neg, a]
    col = np.r_[pos, np.full(len(neg), n + 1, dtype=np.int32), b]
    cap = np.r_[g[pos], -g[neg], np.full(len(a), inf, dtype=np.int32)]
    mat = csr_matrix((cap, (row, col)), shape=(n + 2, n + 2))
    del row, col, cap
    residual = mat - maximum_flow(mat, n, n + 1).flow
    residual.eliminate_zeros()
    reached = breadth_first_order(residual, n, return_predecessors=False)
    return reached[reached < n]


class Search:
    def __init__(self, m):
        self.m = m
        self.moves = (m.dt, m.dj)
        self.a, self.b, self.d = arcs((m.T - 1, m.J), *self.moves)
        self.labels = np.arange(1, m.P + 1)

    def feasible(self, x):
        return (x.min() >= 1 and x.max() <= self.m.P
                and all(np.max(np.abs(np.diff(x, axis=i)), initial=0) <= d
                        for i, d in enumerate(self.moves)))

    def better(self, s, x, y):
        if self.feasible(y) and picked(s, y).sum() > picked(s, x).sum() + 1.e-10:
            return y
        return x

    def fuse(self, s, x, y):
        gain = (picked(s, y) - picked(s, x)).ravel()
        if gain.max() <= 0:
            return x
        a, b, d = self.a, self.b, self.d
        bad = np.abs(y.ravel()[a] - x.ravel()[b]) > d
        use = closed_set(gain, a[bad], b[bad])
        z = x.copy()
        z.ravel()[use] = y.ravel()[use]
        return self.better(s, x, z)

    def tighten(self, s, x, lo, hi):
        dt, dj = self.moves
        w = forward(s, dt, lo, hi)
        top = w[-1].max(axis=1)
        gap = top.sum() - picked(s, x).sum()
        if gap < 5.e-10:
            return x, x
        bw = np.where((self.labels >= lo[-1, :, None]) &
                      (self.labels <= hi[-1, :, None]), s[-1], -np.inf)
        thresh = top[:, None] - gap - 1.e-9
        for t in range(len(s) - 1, -1, -1):
            if t < len(s) - 1:
                bw = s[t] + maximum_filter1d(bw, 2 * dt + 1, axis=-1, mode="constant", cval=-np.inf)
            ok = (w[t] + bw - s[t]) >= thresh
            lo[t] = np.maximum(lo[t], np.minimum(x[t], 1 + ok.argmax(axis=1)))
            hi[t] = np.minimum(hi[t], np.maximum(x[t], s.shape[-1] - ok[:, ::-1].argmax(axis=1)))
            bw[(self.labels < lo[t, :, None]) | (self.labels > hi[t, :, None])] = -np.inf
        return envelope(lo, dt, dj, False), envelope(hi, dt, dj, True)

    @staticmethod
    def cut_labels(s, l, u, a, b, d):
        start = np.r_[0, np.cumsum(u - l, dtype=np.int32)]
        n = int(start[-1])
        owners = np.repeat(np.arange(len(l), dtype=np.int32), u - l)
        node = np.arange(n, dtype=np.int32)
        lev = node - start[owners] + l[owners] + 1
        weight = s[owners, lev - 1] - s[owners, lev - 2]
        order = lev > l[owners] + 1
        first = np.maximum(l[a] + 1, l[b] + d + 1)
        count = np.maximum(0, u[a] - first + 1)
        edges = np.repeat(np.arange(len(a), dtype=np.int32), count)
        f = np.r_[0, np.cumsum(count, dtype=np.int32)]
        v = np.arange(len(edges), dtype=np.int32) - f[edges] + first[edges]
        aa, bb = a[edges], b[edges]
        keep = closed_set(weight, np.r_[node[order], start[aa] + v - l[aa] - 1],
                          np.r_[node[order] - 1, start[bb] + v - l[bb] - d[edges] - 1])
        result = l.copy()
        np.maximum.at(result, owners[keep], lev[keep])
        return result

    def graph(self, s, x, lo, hi, deadline, limit=530000):
        dt, dj = self.moves
        lo = envelope(lo, dt, dj, False)
        hi = envelope(hi, dt, dj, True)
        if np.any(lo > x) or np.any(hi < x):
            return x, False
        prior = int((hi - lo).sum())
        lo, hi = self.tighten(s, x, lo, hi)
        if int((hi - lo).sum()) < .55 * prior and int((hi - lo).sum()) > limit:
            lo, hi = self.tighten(s, x, lo, hi)
        l, u = lo.ravel(), hi.ravel()
        n = int((u - l).sum())
        if n == 0:
            return x, True
        if time.monotonic() >= deadline:
            return x, False
        a, b, d = arcs(x.shape, dt, dj)
        carry = u[a] > l[b] + d
        a, b, d = a[carry], b[carry], d[carry]
        ss = s.reshape(-1, self.m.P)
        if n <= limit:
            y = self.cut_labels(ss, l, u, a, b, d).reshape(x.shape)
            return self.better(s, x, y), True

        # The propagated label bounds often disconnect many small regions.
        g = csr_matrix((np.ones(len(a), np.int8), (a, b)), shape=(len(l), len(l)))
        nc, comp = connected_components(g, directed=False)
        sizes = np.bincount(comp, weights=u - l, minlength=nc)
        small = np.flatnonzero((sizes > 0) & (sizes <= limit))
        y = x.ravel().copy()
        complete = not np.any(sizes > limit)
        group = []
        sz = 0

        def process(group):
            chosen = np.zeros(nc, dtype=bool)
            chosen[group] = True
            keep = chosen[comp] & (u > l)
            edge = keep[a] & keep[b]
            loc = np.cumsum(keep, dtype=np.int32) - 1
            y[keep] = self.cut_labels(ss[keep], l[keep], u[keep],
                                      loc[a[edge]], loc[b[edge]], d[edge])

        for i in small:
            if sz + sizes[i] > limit:
                if time.monotonic() >= deadline:
                    return self.better(s, x, y.reshape(x.shape)), False
                process(group)
                group, sz = [], 0
            group.append(i)
            sz += sizes[i]
        if group and time.monotonic() < deadline:
            process(group)
        elif group:
            complete = False
        return self.better(s, x, y.reshape(x.shape)), complete

    def strips(self, s, x, width, offset, deadline):
        m = self.m
        ends = np.unique(np.r_[0, np.arange(offset, m.J, width), m.J])
        x = x.copy()
        for a, b in zip(ends[:-1], ends[1:]):
            if time.monotonic() >= deadline:
                break
            p = x[:, a:b].copy()
            lo, hi = np.ones_like(p), np.full_like(p, m.P)
            if a:
                lo[:, 0] = np.maximum(lo[:, 0], x[:, a - 1] - m.dj)
                hi[:, 0] = np.minimum(hi[:, 0], x[:, a - 1] + m.dj)
            if b < m.J:
                lo[:, -1] = np.maximum(lo[:, -1], x[:, b] - m.dj)
                hi[:, -1] = np.minimum(hi[:, -1], x[:, b] + m.dj)
            y, _ = self.graph(np.ascontiguousarray(s[:, a:b]), p, lo, hi, deadline)
            x[:, a:b] = y
        return x

    def optimize(self, s, base, deadline):
        m = self.m
        ref = np.repeat(paths(s.sum(axis=1, keepdims=True), m.dt), m.J, axis=1)
        s -= 1.e-12 * np.abs(ref[..., None] - self.labels)
        ind = paths(s, m.dt)
        if self.feasible(ind):
            return ind
        upper = picked(s, ind).sum()
        lo = envelope(ind, *self.moves, True)
        hi = envelope(ind, *self.moves, False)
        pool = [base, ref, lo, hi, (lo + hi) // 2, np.clip(ref, lo, hi)]
        for r in (3, 9, 19, 36):
            pool.append(np.clip(np.clip(ind, ref - r, ref + r), lo, hi))
        pool = sorted((p for p in pool if self.feasible(p)),
                      key=lambda p: picked(s, p).sum(), reverse=True)
        best = pool[0]
        for p in pool[1:]:
            if time.monotonic() >= deadline:
                return best
            best = self.fuse(s, best, p)
        if upper - picked(s, best).sum() < 1.e-8:
            return best
        low, high = np.ones_like(best), np.full_like(best, m.P)
        best, exact = self.graph(s, best, low, high, deadline)
        if exact:
            return best
        for widths in ((24, 0), (26, 12), (36, 19)):
            if time.monotonic() >= deadline:
                return best
            old = best
            best, ex1 = self.graph(s, best, low, best, deadline)
            best, ex2 = self.graph(s, best, best, high, deadline)
            if ex1 and ex2 and np.array_equal(old, best):
                return best
            best = self.strips(s, best, *widths, deadline)
        for r in (9, 20, 35):
            if time.monotonic() >= deadline:
                break
            best, _ = self.graph(s, best, np.maximum(low, best - r),
                                 np.minimum(high, best + r), deadline)
        return best


def main():
    path, dest = map(Path, sys.argv[1:3])
    raw = path.read_bytes()
    data = json.loads(raw)
    tf = path.with_name("solution_template.json")
    ids = ("problem_id", "instance_id", "instance_sha256")
    if tf.is_file():
        template = json.loads(tf.read_text())
        answer = {k: template[k] for k in ids}
    else:
        answer = {k: data[k] for k in ids[:2]}
        answer[ids[2]] = hashlib.sha256(raw).hexdigest()
    dest.parent.mkdir(parents=True, exist_ok=True)

    def export(x):
        answer["decisions"] = x.ravel().tolist()
        tmp = dest.with_name(dest.name + ".partial")
        tmp.write_text(json.dumps(answer, separators=(",", ":")) + "\n")
        tmp.replace(dest)

    m = Model(data)
    opt = Search(m)
    stop = START + SECONDS - min(48., max(3., SECONDS * .025))
    atom = np.repeat((.5 * np.exp(-np.arange(m.T - 1) / 5))[:, None], 2, axis=1)
    zeros = np.zeros((m.T - 1, 2, len(m.z)))
    s = m.scores(zeros, atom)
    incumbent = np.repeat(paths(s.sum(axis=1, keepdims=True), m.dt), m.J, axis=1)
    export(incumbent)
    del s
    if stop - time.monotonic() < 4:
        return

    # Estimate the schedule-only atom far more precisely than in each policy
    # simulation. It is independent of prices and the latent market.
    rng = np.random.default_rng(78912341)
    natom = 0
    counts = np.zeros(m.T - 1)
    atom_stop = min(stop - 3., time.monotonic() + max(1., min(24., SECONDS * .025)))
    while natom < 8388608 and time.monotonic() < atom_stop:
        counts += schedule(m, rng, 65536, True)
        natom += 65536
    if natom:
        atom = np.repeat((counts / natom)[:, None], 2, axis=1)
    s = m.scores(zeros, atom)
    incumbent = opt.optimize(s, incumbent, min(stop - 2., time.monotonic() + 16.))
    export(incumbent)
    del s

    train_rate = [.000036, .000055]
    validate_rate = .000031
    ns_plan = (65536, 131072, 196608, 262144, 393216, 524288, 655360, 786432,
               1048576, 1310720, 1572864, 1835008, 2097152)
    misses = 0
    for it in range(23):
        left = stop - time.monotonic()
        if left < 7:
            break
        learn = it != 0 and it % 6 != 5 and left > 22
        alpha = (1., .70, 1.15, .45, 1., 0.)[it % 6] if learn else 0.
        ns = min(ns_plan[min(it, len(ns_plan) - 1)],
                 int(max(0., left - 5.) / (train_rate[learn] + 2.8 * validate_rate)))
        ns = max(BATCH, (ns // BATCH) * BATCH)
        before = time.monotonic()
        corr, influence, done = simulate(m, incumbent, ns, 63961129 + 578231 * it,
                                         min(stop - 4., before + max(2., .64 * left)), learn)
        if not done:
            break
        train_rate[learn] = (time.monotonic() - before) / done
        oldval = None
        improved = False
        for attempt in range(2 if learn and (misses or it < 4) else 1):
            left = stop - time.monotonic()
            if left < 5.:
                break
            a = alpha if attempt == 0 else (0. if alpha >= .65 else 1.)
            s = m.scores(corr, atom, influence, a)
            proposal = opt.optimize(s, incumbent, min(stop - 3., time.monotonic() + min(39., left * .40)))
            del s
            if np.array_equal(proposal, incumbent) or not opt.feasible(proposal):
                continue
            if oldval is None:
                oldval = m.reward_model(incumbent)
            va, vz, vl = m.reward_model(proposal)
            oa, oz, ol = oldval
            const = .5 * np.sum((va - oa) * (1. - atom) + (vz - oz) * atom)
            maxcheck = min(1572864, max(65536, done * 2))
            accumulated = []
            count = 0
            for block in range(5):
                left = stop - time.monotonic()
                want = min(maxcheck - count, max(32768, min(393216, done // 2)) * (1 + block),
                           int((left - 1.5) / max(1.e-6, 2.5 * validate_rate)))
                want = (want // BATCH) * BATCH
                if want < BATCH:
                    break
                seed = 95434489 + 1010771 * it + 299993 * attempt + 51871 * block
                start = time.monotonic()
                old = simulate(m, incumbent, want, seed,
                               min(stop - 1., start + max(1., left * .50)), value=ol)
                if len(old) == 0:
                    break
                new = simulate(m, proposal, len(old) * BATCH, seed, stop - .5, value=vl)
                n = len(new)
                if not n:
                    break
                count += n * BATCH
                validate_rate = (time.monotonic() - start) / ((n + len(old)) * BATCH)
                accumulated.extend((const + new - old[:n]).tolist())
                mu = float(np.mean(accumulated))
                se = (float(np.std(accumulated, ddof=1)) / math.sqrt(len(accumulated))
                      if len(accumulated) > 1 else float("inf"))
                if abs(mu) > 1.9 * se + 3.e-8:
                    break
            if accumulated:
                avg = float(np.mean(accumulated))
                err = (float(np.std(accumulated, ddof=1)) / math.sqrt(len(accumulated))
                       if len(accumulated) > 1 else float("inf"))
                if avg > max(3.e-8, .32 * err):
                    incumbent = proposal
                    export(incumbent)
                    improved = True
                    break
        misses = 0 if improved else misses + 1
        if misses >= 6 and (it >= 13 or stop - time.monotonic() < 40):
            break


if __name__ == "__main__":
    main()
