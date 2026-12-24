import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ["ORTOPIA_SECONDS_LEFT"])
END = START + max(1, SECONDS - 3)
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "2"

import json
import hashlib
import math
import warnings
from fractions import Fraction
from collections import defaultdict

import numpy as np
from scipy import sparse as sp
from scipy.sparse.csgraph import maximum_flow, breadth_first_order
from scipy.optimize import linprog, milp, Bounds, LinearConstraint, minimize

warnings.filterwarnings("ignore", message="Unrecognized options detected.*")

D = 10**10
PAD = 2e-9
TOP = 1.0 - 1e-8
rng = np.random.default_rng(4412026)


def frac(x):
    return Fraction(str(x))


def market(row, prior, weight):
    hist = row["hist"]
    keys = sorted(hist, key=int)
    m = len(keys)
    p = np.array(list(map(int, keys)), dtype=float)
    Q = max((int(d) for k in keys for a in (hist[k], prior[k])
             for d, f in a if f), default=0)
    pn, pd = weight.numerator, weight.denominator
    num = np.zeros((m, Q + 1), dtype=np.int64)
    den = []
    for j, k in enumerate(keys):
        H, h = prior[k], hist[k]
        N = sum(f for d, f in H)
        n = sum(f for d, f in h)
        dd = N * (pd * n + pn)
        den.append(dd)
        f = np.zeros(Q + 1, dtype=np.int64)
        for d, a in H:
            f[d] += pn * a
        for d, a in h:
            f[d] += pd * N * a
        # S(q)-S(q-1) = P(D >= q).
        num[j, 1:] = np.cumsum(np.cumsum(f[:0:-1])[::-1])
    sale = num / np.asarray(den)[:, None]
    delta = (sale[1:] - sale[:-1]) / np.diff(p)[:, None]
    with np.errstate(divide="ignore", invalid="ignore"):
        v = (p[:-1, None] - sale[:-1] / delta) * .5
    interior = (delta < 0) & (v > p[:-1, None]) & (v < p[1:, None])
    v = np.where(interior, v, p[:-1, None])
    sv = sale[:-1] + delta * (v - p[:-1, None])
    P = np.vstack((np.broadcast_to(p[:, None], sale.shape), v))
    S = np.vstack((sale, sv))
    R = P * S
    R[m:] = np.where(interior, R[m:], -np.inf)
    idx = np.argmax(R, axis=0)
    columns = np.arange(Q + 1)
    revenue = R[idx, columns].copy()
    sales = S[idx, columns].copy()

    # The exact price tie-breaker matters when maximizers sell different amounts.
    near = (R >= revenue - 5e-10) & (np.abs(S - sales) > 3e-12)
    for q in np.flatnonzero(near.any(axis=0)):
        best = None
        for j in np.flatnonzero(R[:, q] >= revenue[q] - 5e-10):
            if j < m:
                price = Fraction(int(p[j]))
                s = Fraction(int(num[j, q]), den[j])
            else:
                a = j - m
                pa, pb = int(p[a]), int(p[a + 1])
                sa = Fraction(int(num[a, q]), den[a])
                sb = Fraction(int(num[a + 1, q]), den[a + 1])
                b = (sb - sa) / (pb - pa)
                if b >= 0:
                    continue
                price = min(Fraction(pb), max(Fraction(pa), (pa - sa / b) / 2))
                s = sa + b * (price - pa)
            item = (price * s, -price, s)
            if best is None or item > best:
                best = item
        if best is not None:
            revenue[q], sales[q] = float(best[0]), float(best[2])

    # Upper envelope of profit lines, in order of increasing quantity.
    c = float(frac(row["c"]))
    rr = revenue / c
    hq, hs = [], []
    for q in range(Q + 1):
        while hq:
            a = hq[-1]
            t = 1 - (rr[q] - rr[a]) / (q - a)
            if t > hs[-1]:
                break
            hq.pop()
            hs.pop()
        if not hq:
            t = -np.inf
        hq.append(q)
        hs.append(t)
    hs = np.asarray(hs)
    hq = np.asarray(hq, dtype=np.int32)
    k = max(0, np.searchsorted(hs, -PAD, side="right") - 1)
    l = max(k + 1, np.searchsorted(hs, 1 + PAD, side="right"))
    return hs[k:l], hq[k:l], sales[hq[k:l]]


class Lattice:
    """Maximum-weight closure over rate increments with edge implications."""
    def __init__(self, model, K, lower=None, upper=None):
        self.K = K
        self.m = model
        n = model.n
        a, b = model.a, model.b
        jump = int(round(model.gap * K))
        assert abs(jump / K - model.gap) < 1e-10
        low = np.zeros(n, dtype=np.int32) if lower is None else lower.copy()
        high = np.full(n, K, dtype=np.int32) if upper is None else upper.copy()
        for _ in range(K + 1):
            old = low.copy()
            np.maximum.at(low, a, old[b] - jump)
            np.maximum.at(low, b, old[a] - jump)
            if np.array_equal(old, low):
                break
        for _ in range(K + 1):
            old = high.copy()
            np.minimum.at(high, a, old[b] + jump)
            np.minimum.at(high, b, old[a] + jump)
            if np.array_equal(old, high):
                break
        if np.any(low > high):
            raise ValueError("Incompatible lattice bounds")
        self.low, self.high = low, high
        ct = high - low
        off = np.r_[0, np.cumsum(ct)].astype(np.int32)
        N = int(off[-1])
        self.N = N
        node = np.arange(N, dtype=np.int32)
        row = np.repeat(np.arange(n, dtype=np.int32), ct)
        lev = node - off[row] + low[row] + 1
        self.row = row
        x0 = np.minimum(TOP, (lev - 1) / K)
        x1 = np.minimum(TOP, lev / K)
        s0, q0 = model.responses(x0, row)
        s1, q1 = model.responses(x1, row)
        self.ds = s1 - s0
        self.dc = model.c[row] * (q1 * x1 - q0 * x0) / 100
        self.dx = x1 - x0

        internal = lev > low[row] + 1
        rr = [node[internal]]
        cc = [node[internal] - 1]
        a2 = np.r_[a, b]
        b2 = np.r_[b, a]
        for k in range(jump + 1, K + 1):
            ok = (k > low[a2]) & (k <= high[a2]) & (k - jump > low[b2])
            u, v = a2[ok], b2[ok]
            rr.append(off[u] + k - low[u] - 1)
            cc.append(off[v] + k - jump - low[v] - 1)
        ar, ac = np.concatenate(rr), np.concatenate(cc)
        del rr, cc
        ir = np.r_[ar, np.full(N, N, dtype=np.int32), node]
        ic = np.r_[ac, node, np.full(N, N + 1, dtype=np.int32)]
        data = np.empty(ir.size, dtype=np.int32)
        data[:ar.size] = 800000000
        data[ar.size:ar.size+N] = 1
        data[ar.size+N:] = 2
        self.mat = sp.coo_matrix((data, (ir, ic)), shape=(N + 2, N + 2)).tocsr()
        self.pos = np.flatnonzero(self.mat.data == 1)
        self.neg = np.flatnonzero(self.mat.data == 2)

    def run(self, lam, group_price=None, noise=None):
        u = self.ds - lam * self.dc
        if group_price is not None:
            u = u - group_price[self.row] * self.dx
        if noise is not None:
            u = u + noise[self.row] * self.dx
        factor = min(180000., 2.0e8 / (1. + np.abs(u).sum()))
        v = np.rint(u * factor).astype(np.int32)
        N = self.N
        self.mat.data[self.pos] = np.maximum(v, 0)
        self.mat.data[self.neg] = np.maximum(-v, 0)
        flow = maximum_flow(self.mat, N, N + 1, method="dinic").flow
        res = self.mat - flow
        reached = breadth_first_order(res, N, directed=True,
                                      return_predecessors=False)
        reached = reached[reached < N]
        count = np.bincount(self.row[reached], minlength=self.m.n)
        return np.minimum(TOP, (self.low + count) / self.K)


class Model:
    def __init__(self, raw, out):
        j = json.loads(raw)
        self.out = out
        self.ids = {k: j[k] for k in ("problem_id", "instance_id")}
        self.ids["instance_sha256"] = hashlib.sha256(raw).hexdigest()
        self.rows = j["rows"]
        self.n = n = len(self.rows)
        self.ii = np.arange(n)
        edges = np.array(j["edges"], dtype=np.int32).reshape(-1, 2)
        self.a, self.b = edges.T
        self.adj = [[] for _ in range(n)]
        for a, b in edges.tolist():
            self.adj[a].append(b)
            self.adj[b].append(a)
        g = frac(j.get("max_gap", "3/20"))
        self.gap = float(g)
        self.gap_int = int(D * g)
        self.gsafe = self.gap - 3e-9

        costs = [frac(row["c"]) for row in self.rows]
        self.unit = math.lcm(*(c.denominator for c in costs))
        self.cint = [int(c * self.unit) for c in costs]
        self.c = np.array(self.cint, dtype=float) / self.unit
        self.wint = [c * int(r["median_refill"]) for c, r in zip(self.cint, self.rows)]
        self.bint = sum(self.wint) * frac(j.get("budget_fraction", "1/4"))
        self.B = float(self.bint / (self.unit * 100))
        self.best = None
        self.bestscore = -np.inf
        self.anchor = None
        self.anchorcost = np.inf

        by = defaultdict(list)
        for i, r in enumerate(self.rows):
            if r.get("priority") in ("low", "high"):
                by[r["sku"], r["priority"]].append(i)
        pooled = j.get("pooled_terms", {})
        if not isinstance(pooled, dict):
            pooled = {}
        low = frac(pooled.get("low_floor", "0.35"))
        high = frac(pooled.get("high_cap", "0.27"))
        self.floor, self.cap = float(low), float(high)
        self.grp = np.full(n, -1, dtype=np.int32)
        self.pw = np.zeros(n)
        self.groups = []
        self.sign = []
        self.rhs = []
        self.nrhs = []
        self.grpsz = []
        self.policy_anchor = np.full(n, (self.floor + self.cap) / 2)
        for (_, typ), idx in by.items():
            if len(idx) < 2:
                continue
            k = len(self.groups)
            self.groups.append(np.array(idx, dtype=np.int32))
            self.grp[idx] = k
            sg = -1 if typ == "low" else 1
            f = low if sg < 0 else high
            wi = [self.wint[i] for i in idx]
            tot = sum(wi)
            self.pw[idx] = np.array(wi, dtype=float) * (len(idx) / tot)
            self.rhs.append(sg * float(f) * len(idx))
            self.nrhs.append(sg * tot * f * D)
            self.grpsz.append(len(idx))
            self.sign.append(sg)
            self.policy_anchor[idx] = float(f) + (.008 if sg < 0 else -.008)
        self.ng = ng = len(self.groups)
        self.grpsz = np.array(self.grpsz)
        self.sign = np.array(self.sign)
        self.rhs = np.array(self.rhs)
        active = np.flatnonzero(self.grp >= 0)
        self.polslope = np.zeros(n)
        self.polslope[active] = self.pw[active] * self.sign[self.grp[active]]
        self.active = active
        self.Apol = sp.coo_matrix(
            (self.polslope[active], (self.grp[active], active)),
            shape=(ng, n)).tocsr()
        self.gbound = self.rhs - 3e-9 * self.grpsz

        ee = np.r_[self.a, self.b]
        ff = np.r_[self.b, self.a]
        kk = np.arange(ee.size)
        self.Aedge = sp.coo_matrix((np.r_[np.ones(ee.size), -np.ones(ee.size)],
                                     (np.r_[kk, kk], np.r_[ee, ff])),
                                    shape=(ee.size, n)).tocsr()
        self.Abase = sp.vstack((self.Aedge, self.Apol), format="csr")
        self.bbase = np.r_[np.full(ee.size, self.gsafe), self.gbound]

        prior = j["prior"]
        weight = frac(j.get("prior_weight", 3))
        menus = [market(r, prior[str(r["sku"])], weight) for r in self.rows]
        K = max(map(lambda a: len(a[0]), menus))
        self.T = np.full((n, K), np.inf)
        self.Q = np.zeros((n, K), dtype=np.int32)
        self.S = np.zeros((n, K))
        for i, (t, q, s) in enumerate(menus):
            k = len(t)
            self.T[i, :k] = t
            self.Q[i, :k] = q
            self.S[i, :k] = s
        self.menus = menus

    def responses(self, x, row=None):
        # Binary searches on a padded array of the envelopes.
        if row is None:
            row = self.ii
        T = self.T
        k = np.zeros(len(x), dtype=np.int32)
        l = np.zeros(len(x), dtype=np.int32)
        for s in range((T.shape[1] - 1).bit_length() - 1, -1, -1):
            a = np.minimum(k + (1 << s), T.shape[1] - 1)
            t = T[row, a]
            k = np.where(t <= x + PAD, a, k)
            b = np.minimum(l + (1 << s), T.shape[1] - 1)
            l = np.where(T[row, b] <= x - PAD, b, l)
        q = self.Q[row, k]
        sales = np.minimum(self.S[row, k], self.S[row, l])
        return sales, q

    def intervals(self, x):
        k = np.maximum(0, (self.T <= x[:, None]).sum(axis=1) - 1)
        l = self.T[self.ii, k] + 2 * PAD
        u = self.T[self.ii, np.minimum(k+1, self.T.shape[1]-1)] - 2 * PAD
        u[(k == self.T.shape[1]-1)] = TOP
        l = np.maximum(0., l)
        u = np.minimum(TOP, u)
        bad = l > u
        l[bad], u[bad] = x[bad], x[bad]
        return l, u, self.c * self.Q[self.ii, k] / 100

    def score(self, x):
        s, q = self.responses(x)
        return float(s.sum()), float(np.dot(self.c * q / 100, x))

    def polval(self, x):
        return self.Apol @ x

    def accept(self, x, fix=False):
        if x is None or np.any(~np.isfinite(x)):
            return None
        x = np.asarray(x)
        if fix:
            x = (1 - 1e-7) * x + 1e-7 * self.policy_anchor
        z = np.rint(np.clip(x, 0, TOP) * D).astype(np.int64)
        y = z / D
        if np.max(np.abs(z[self.a] - z[self.b]), initial=0) > self.gap_int:
            return None
        pv = self.polval(y)
        if np.any(pv > self.rhs + 1e-9):
            return None
        for k in np.flatnonzero(pv >= self.rhs - 1e-7):
            a = sum(self.wint[i] * int(z[i]) for i in self.groups[k])
            if int(self.sign[k]) * a > self.nrhs[k]:
                return None
        s, q = self.responses(y)
        ql = q.tolist()
        zi = z.tolist()
        tot = sum(w * k * v for w, k, v in zip(self.cint, ql, zi))
        if tot > self.bint * D:
            return None
        val = float(s.sum())
        cost = tot / (self.unit * 100 * D)
        if cost < self.anchorcost:
            self.anchorcost = cost
            self.anchor = y.copy()
        if val > self.bestscore + 1e-9 or (
            val >= self.bestscore - 1e-9 and cost < getattr(self, "bestcost", np.inf) - 1e-8
        ):
            self.best = y.copy()
            self.bestscore = val
            self.bestcost = cost
            sol = dict(self.ids)
            sol["decisions"] = [str(t) + "/" + str(D) if t else "0" for t in zi]
            temp = self.out + ".tmp"
            with open(temp, "w") as f:
                json.dump(sol, f, separators=(",", ":"))
            os.replace(temp, self.out)
        return y

    def lp(self, obj, lo, hi, A=None, b=None, limit=8):
        t = min(limit, END - time.monotonic() - .3)
        if t <= .08:
            return None
        if A is None:
            A, b = self.Abase, self.bbase
        try:
            z = linprog(obj, A_ub=A, b_ub=b,
                        bounds=np.column_stack((lo, hi)), method="highs",
                        options={"time_limit": t, "threads": 2,
                                 "primal_feasibility_tolerance": 1e-9,
                                 "dual_feasibility_tolerance": 1e-8})
            if z.success:
                return z.x
        except (ValueError, RuntimeError):
            pass
        return None

    def blend(self, x, anchor=None):
        if x is None:
            return None
        r = self.accept(x, True)
        if r is not None:
            return r
        if anchor is None:
            anchor = self.anchor
        if anchor is None:
            return None
        l, h = 0., 1.
        for _ in range(24):
            t = (l+h)*.5
            z = anchor + t * (x - anchor)
            _, b = self.score(z)
            if b <= self.B - 3e-7:
                l = t
            else:
                h = t
        return self.accept(anchor + l * (x - anchor), True)

    def polish(self, x, limit=7):
        lo, hi, cost = self.intervals(x)
        if np.dot(lo, cost) > self.B + 1e-6:
            return None
        y = self.lp(cost, lo, hi, limit=limit)
        if y is not None:
            return self.accept(y)

    def repair(self, x, lam, soft=True):
        r = self.accept(x)
        y = self.polish(x)
        if y is not None:
            return y
        if r is not None or not soft:
            return r
        n = self.n
        lo, hi, cost = self.intervals(x)
        I = sp.eye(n, format="csr")
        Z = sp.csr_matrix((n, n))
        A = sp.vstack((
            sp.hstack((self.Abase, sp.csr_matrix((self.Abase.shape[0], 2*n)))),
            sp.hstack((-I, -I, Z)), sp.hstack((I, Z, -I))
        ), format="csr")
        b = np.r_[self.bbase, -lo, hi]
        ob = np.r_[np.maximum(.015, .16 * lam * cost),
                   1.8 + .35 * cost, 1.25 + .3 * cost]
        lb = np.zeros(3*n)
        ub = np.r_[np.full(n, TOP), np.ones(2*n)]
        C = sp.csr_matrix(np.r_[cost, np.zeros(2*n)][None, :])
        y = self.lp(ob, lb, ub, sp.vstack((A, C), format="csr"),
                    np.r_[b, self.B * .99996], limit=9)
        if y is None:
            y = self.lp(ob, lb, ub, A, b, limit=6)
        if y is not None:
            x = y[:n]
            r = self.accept(x)
            p = self.polish(x, limit=6)
            if p is not None:
                return p
            if r is None:
                return self.blend(x)
        return r

    def seed(self):
        low = (self.grp >= 0) & (self.polslope < 0)
        l = np.where(low, self.floor + 2e-8, 0.)
        for _ in range(24):
            t = l.copy()
            np.maximum.at(l, self.a, t[self.b] - self.gsafe)
            np.maximum.at(l, self.b, t[self.a] - self.gsafe)
            if np.max(abs(l - t)) < 1e-12:
                break
        self.accept(l)
        flat = self.policy_anchor.copy()
        self.accept(flat)
        for x in (l, flat):
            self.repair(x, .8, False)
        if self.anchor is None:
            x = l.copy()
            for it in range(7):
                _, q = self.responses(x)
                y = self.lp(self.c * (q + .03) / 100, np.zeros(self.n),
                            np.full(self.n, TOP), limit=8)
                if y is None:
                    break
                self.accept(y)
                self.polish(y)
                if self.anchor is not None:
                    break
                x = .45*x + .55*y

    def hard_search(self, stop):
        low = self.polslope < 0
        high = self.polslope > 0
        K = 40
        bounds = (np.where(low, math.ceil(self.floor * K - 1e-9), 0).astype(np.int32),
                  np.where(high, math.floor(self.cap * K + 1e-9), K).astype(np.int32))
        G = Lattice(self, K, *bounds)
        l, h = .0, 5.
        for it in range(17):
            if time.monotonic() > stop:
                break
            lam = 0. if it == 0 else (h if it == 1 else (l+h)*.5)
            x = G.run(lam)
            s, b = self.score(x)
            if b > self.B:
                l = lam
                if it == 1:
                    h = 24.
            else:
                h = lam
            if b < self.B * 1.26 or self.anchor is None:
                self.repair(x, lam, self.anchor is None)
                self.blend(x)
            if h - l < .0007:
                break
        return max(.025, (h + l)*.5)

    def dual_search(self, K, y0, stop, window=None, count=80):
        if time.monotonic() > stop:
            return y0
        if window is None or self.best is None:
            G = Lattice(self, K)
        else:
            tick = np.rint(self.best*K).astype(np.int32)
            d = int(round(window*K))
            G = Lattice(self, K, np.maximum(0, tick-d), np.minimum(K, tick+d))

        n = self.n
        center = y0.copy()
        y = y0.copy()
        fc = np.inf
        H = np.r_[.85, .55 * self.grpsz/n]
        step = .8
        planes = []
        bounds_hi = np.r_[24., np.full(self.ng, 35.)]
        qn = self.ng + 1
        last_x = None
        last_repair = -10
        best_metric = np.inf
        for it in range(count):
            if time.monotonic() > stop:
                break
            rowprice = np.zeros(n)
            rowprice[self.active] = y[1 + self.grp[self.active]] * self.polslope[self.active]
            x = G.run(float(y[0]), rowprice)
            s, c = self.score(x)
            gg = self.polval(x) - self.rhs
            g = np.r_[c-self.B, gg] / n
            f = s/n - np.dot(y, g)
            grad = -g
            planes.append((f - np.dot(grad, y), grad))
            if it == 0:
                fc = f
            elif f < fc - max(1e-8, .13 * predicted):
                if fc - f > .6 * predicted:
                    step = min(18., step * 1.24)
                center, fc = y.copy(), f
            elif it % 4 == 0:
                step = max(.09, step * .79)

            violation = (np.maximum(gg, 0).sum() + 2 * max(0, c-self.B))/n
            metric = -.45 * s/n + 1.8 * violation
            if ((it <= 3 or it-last_repair >= 5 or metric < best_metric-0.002)
                    and (last_x is None or np.mean(np.abs(x-last_x)) > 5e-5)
                    and time.monotonic() < stop-2):
                self.repair(x, max(.03, y[0]), True)
                last_x, last_repair = x, it
                best_metric = min(metric, best_metric)

            if len(planes) > 36:
                rank = sorted(range(len(planes)-3),
                              key=lambda k: planes[k][0] + planes[k][1]@center,
                              reverse=True)
                planes = [planes[k] for k in rank[:29]] + planes[-3:]
            a = np.array([t[0] for t in planes])
            M = np.array([t[1] for t in planes])
            a = a - fc
            inv = step / H

            def fun(z):
                v = z @ M
                u = np.clip(center - inv*v, 0, bounds_hi)
                dif = u - center
                val = z @ a + v @ u + .5*np.dot(dif / inv, dif)
                return -500*val, -500*(a+M@u)

            k = len(planes)
            z0 = np.full(k, 1./k)
            try:
                z = minimize(fun, z0, jac=True, method="SLSQP",
                             bounds=Bounds(np.zeros(k), np.ones(k)),
                             constraints={"type":"eq", "fun":lambda z: z.sum()-1,
                                          "jac":lambda z: np.ones(len(z))},
                             options={"maxiter":70, "ftol":2e-8}).x
                if not np.all(np.isfinite(z)):
                    z = z0
            except (ValueError, RuntimeError):
                z = z0
            y = np.clip(center - inv*(z@M), 0, bounds_hi)
            predicted = max(0., -np.max(a + M@y))
            if predicted < 1e-8 and it >= 15:
                # Break very flat dual ties with a small price perturbation.
                y = np.clip(center + rng.normal(0, .015, qn), 0, bounds_hi)
        return center

    def block(self, x, idx, lam, allowance, limit):
        if limit < .04:
            return None
        n = self.n
        s, q = self.responses(x)
        expense = self.c * q * x / 100
        pv = self.polval(x)
        inside = np.full(n, -1, dtype=np.int32)
        inside[idx] = np.arange(len(idx))
        k = len(idx)
        clo, chi = np.zeros(k), np.full(k, TOP)
        rr, cc, vv, rhs = [], [], [], []

        def ub(cols, vals, b):
            j = len(rhs)
            rr.extend([j]*len(cols))
            cc.extend(cols)
            vv.extend(vals)
            rhs.append(b)

        for a, i in enumerate(idx):
            for j in self.adj[i]:
                b = inside[j]
                if b < 0:
                    clo[a] = max(clo[a], min(x[i], x[j]-self.gsafe))
                    chi[a] = min(chi[a], max(x[i], x[j]+self.gsafe))
                elif a < b:
                    h = max(self.gsafe, min(self.gap, abs(x[i]-x[j])))
                    ub([a, b], [1., -1.], h)
                    ub([a, b], [-1., 1.], h)

        obj = [0.]*k
        integrality = [0]*k
        lbs, ubs = clo.tolist(), chi.tolist()
        costcols, costvals = [], []
        any_choice = False
        for a, i in enumerate(idx):
            l, h = clo[a], chi[a]
            t, qs, ss = self.menus[i]
            opts = []
            for j in range(len(t)):
                lo = max(l, t[j] + 2*PAD)
                hi = min(h, t[j+1] - 2*PAD) if j+1 < len(t) else h
                if lo <= hi:
                    opts.append((lo, hi, self.c[i] * qs[j] / 100, ss[j]))
            if not any(lo <= x[i] <= hi for lo, hi, _, _ in opts):
                opts.append((x[i], x[i], self.c[i]*q[i]/100, s[i]))
            if len(opts) == 1:
                l, h, c, v = opts[0]
                lbs[a], ubs[a] = l, h
                obj[a] = lam*c
                costcols.append(a)
                costvals.append(c)
                continue
            any_choice = True
            zlist, tlist = [], []
            for lo, hi, c, v in opts:
                j = len(obj)
                zlist.append(j)
                tlist.append(j+1)
                obj.extend([float(s[i]-v), lam*c])
                integrality.extend([1, 0])
                lbs.extend([0., 0.])
                ubs.extend([1., hi])
                costcols.append(j+1)
                costvals.append(c)
                ub([j, j+1], [-hi, 1.], 0.)
                if lo > 0:
                    ub([j, j+1], [lo, -1.], 0.)
            ub(zlist, [1.]*len(zlist), 1.)
            ub(zlist, [-1.]*len(zlist), -1.)
            ub([a]+tlist, [-1.]+[1.]*len(tlist), 0.)
            ub([a]+tlist, [1.]+[-1.]*len(tlist), 0.)
        if not any_choice:
            return None
        total = float(expense.sum())
        free = self.B-total
        cap = min(self.B-5e-8, total+max(0., free)*allowance)
        cap = max(total, cap)
        ub(costcols, costvals, cap-total+float(expense[idx].sum()))
        gps = defaultdict(list)
        for a, i in enumerate(idx):
            if self.grp[i] >= 0:
                gps[self.grp[i]].append((a, i))
        for g, items in gps.items():
            a, i = zip(*items)
            i = np.array(i)
            w = self.polslope[i]
            lim = min(self.rhs[g], max(self.gbound[g], pv[g]))
            ub(list(a), w.tolist(), lim-pv[g]+np.dot(w, x[i]))
        A = sp.coo_matrix((vv, (rr, cc)), shape=(len(rhs), len(obj))).tocsc()
        try:
            ans = milp(np.array(obj), integrality=np.array(integrality),
                       bounds=Bounds(lbs, ubs),
                       constraints=LinearConstraint(A, -np.inf, rhs),
                       options={"time_limit":limit, "threads":2,
                                "mip_rel_gap":.0004,
                                "mip_feasibility_tolerance":1e-8})
        except (RuntimeError, ValueError):
            return None
        if ans.x is None:
            return None
        y = x.copy()
        y[idx] = ans.x[:k]
        z = self.accept(y)
        if z is None:
            z = self.accept(y, True)
        if z is None and np.max(np.abs(y[idx]-x[idx])) > .001:
            # Remove numerical edge errors without changing the neighborhood.
            for _ in range(4):
                for i in idx:
                    if self.adj[i]:
                        nei = y[self.adj[i]]
                        lo = min(x[i], nei.max()-self.gap)
                        hi = max(x[i], nei.min()+self.gap)
                        y[i] = np.clip(y[i], lo, hi)
            z = self.accept(y, True)
        return z

    def improve(self, lam, stop):
        if self.best is None:
            return
        sites, skus = defaultdict(list), defaultdict(list)
        for i,r in enumerate(self.rows):
            sites[r["site"]].append(i)
            skus[r["sku"]].append(i)
        bysite = list(sites.values())
        bysku = list(skus.values())
        x = self.best.copy()
        for sweep in range(100):
            if time.monotonic() > stop:
                break
            if sweep % 5 == 0:
                x = self.best.copy()
            y = self.polish(x)
            if y is not None:
                x = y
            base_lam = max(.015, min(lam, 4.))
            mult = [0.11, .40, .045, .75, .13, 1.12, .24, .035][sweep % 8]
            size = [180, 260, 125, 310, 195, 400, 230][sweep % 7]
            step_limit = [.85, 1.35, .63, 1.5, 1.0, 3., 1.5][sweep % 7]
            if sweep % 4 in (0, 1):
                by = bysite if sweep % 4 == 0 else bysku
                groups = [np.asarray(by[j]) for j in rng.permutation(len(by))]
                order = np.concatenate([a if len(a) <= size else
                                        a if sweep % 8 < 4 else rng.permutation(a)
                                        for a in groups])
            elif sweep % 4 == 2:
                order = rng.permutation(self.n)
            else:
                # Connected neighborhoods, with a different ordering each pass.
                order_list = []
                seen = np.zeros(self.n, dtype=bool)
                for root in rng.permutation(self.n):
                    if seen[root]:
                        continue
                    queue = [root]
                    seen[root] = True
                    j = 0
                    cap = size - len(order_list) % size
                    while j < len(queue) and len(queue) < cap:
                        for v in self.adj[queue[j]]:
                            if not seen[v]:
                                seen[v] = True
                                queue.append(v)
                                if len(queue) >= cap:
                                    break
                        j += 1
                    order_list.extend(queue)
                order = np.array(order_list)
            xs, xc = self.score(x)
            for a in range(0, len(order), size):
                t = min(step_limit, stop-time.monotonic()-.1)
                if t < .05:
                    return
                idx = order[a:a+size]
                lam1 = base_lam * mult * rng.uniform(.79, 1.21)
                y = self.block(x, idx, lam1, rng.uniform(.32, .95), t)
                if y is not None:
                    ys, yc = self.score(y)
                    if ys - lam1*yc >= xs - lam1*xc - 2e-7:
                        x, xs, xc = y, ys, yc
            if sweep % 2 == 1:
                y = self.polish(x)
                if y is not None:
                    x = y


def main():
    with open(sys.argv[1], "rb") as f:
        raw = f.read()
    m = Model(raw, sys.argv[2])
    m.seed()
    start = time.monotonic()
    left = max(0., END - start)
    lam = .55
    if left > 12:
        lam = m.hard_search(start + min(150., .115*left))
    y = np.r_[lam, np.zeros(m.ng)]
    if END-time.monotonic() > 30:
        y = m.dual_search(40, y, start + .37*left, count=79)
    if END-time.monotonic() > 45:
        y = m.dual_search(100, y, start + .56*left, window=.18, count=64)
    if m.best is None and END-time.monotonic() > 12:
        # Search explicitly for a low-payment feasible portfolio.
        y[0] = max(y[0], 4.)
        y = m.dual_search(40, y, END-4, count=90)
    if m.best is not None:
        m.improve(max(.055, min(3., y[0])), END-1)
    else:
        # Retain a policy-feasible minimum-rate portfolio if the numerical
        # optimizers did not produce an incumbent.
        x = np.where(m.polslope < 0, m.floor+3e-9, 0.)
        for _ in range(30):
            old = x.copy()
            np.maximum.at(x, m.a, old[m.b]-m.gsafe)
            np.maximum.at(x, m.b, old[m.a]-m.gsafe)
            if np.array_equal(old, x):
                break
        z = np.rint(x*D).astype(np.int64).tolist()
        sol = dict(m.ids)
        sol["decisions"] = [str(v)+"/"+str(D) if v else "0" for v in z]
        with open(sys.argv[2], "w") as f:
            json.dump(sol, f, separators=(",", ":"))


if __name__ == "__main__":
    main()
