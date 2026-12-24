import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for name in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[name] = '2'

import base64
import io
import itertools
import json
import warnings
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import Bounds, LinearConstraint, milp, minimize


class FitTimeout(Exception):
    pass


def arc_blocks(cap, ns, nt, b):
    sizes = (ns*b, b*b, b*nt, ns*nt)
    pos = cap[cap > 0]
    floor = max(1e-15, .1*np.quantile(pos, .02)) if pos.size else 1e-15
    logs = np.r_[0., np.cumsum(np.log(np.maximum(cap, floor)))]
    best_score, best = np.inf, None
    for order in itertools.permutations(range(4)):
        off, end, inv = [0]*4, 0, 0
        for i, j in enumerate(order):
            off[j] = end
            end += sizes[j]
            for z in order[:i]:
                inv += int(z > j)
        h, d = off[1], off[3]
        score = logs[d+sizes[3]]-logs[d]-.72*(logs[h+sizes[1]]-logs[h])+1.2*inv
        if score < best_score:
            best_score, best = score, off
    return tuple(np.arange(o, o+n, dtype=np.int32) for o, n in zip(best, sizes))


class Solver:
    def __init__(self, ins, data, output):
        self.output = Path(output)
        self.stop = START+max(0.5, SECONDS-min(20., max(2., .018*SECONDS)))
        self.ns = ns = int(ins.get('sources', 353))
        self.nt = nt = int(ins.get('destinations', 367))
        self.b = b = int(ins.get('hubs_per_layer', 4))
        self.R = R = b*b
        self.rng = np.random.default_rng(int(ins.get('seed', 1740433629)))
        self.s = s = np.unique(data['origin'].reshape(-1), return_inverse=True)[1].astype(np.int32)
        self.t = t = np.unique(data['destination'].reshape(-1), return_inverse=True)[1].astype(np.int32)
        self.d = d = np.asarray(data['demand'], dtype=np.float64).reshape(-1)
        self.craw = np.asarray(data['unit_cost'], dtype=np.float64)
        self.fraw = np.asarray(data['fixed_cost'], dtype=np.float64)
        self.uraw = uall = np.asarray(data['capacity'], dtype=np.float64)
        self.n = n = d.size
        assert ns*b+R+b*nt+ns*nt == uall.size
        a, h, z, direct = arc_blocks(uall, ns, nt, b)
        self.shared = shared = np.r_[a, h, z]
        self.m = m = shared.size
        self.direct = direct = direct[s*nt+t]
        assert np.unique(direct).size == n
        self.u = u = uall[shared]
        self.eps = 2e-8
        self.can = can = d <= uall[direct]+self.eps
        self.mand = np.flatnonzero(~can)
        rr = np.arange(R, dtype=np.int32)
        self.A = A = s[:, None]*b+rr[None, :]//b
        self.H = H = ns*b+rr
        self.Z = Z = ns*b+R+t[:, None]+(rr[None, :] % b)*nt
        base = d*self.craw[direct]+self.fraw[direct]
        scale = max(1e-9, float(np.median(base)))
        c = self.craw[shared]/scale
        self.f = self.fraw[shared]/scale
        self.dc = dc = d[:, None]*(c[A]+c[H]+c[Z])-base[:, None]/scale
        self.valid = valid = ((d[:, None] <= u[A]+self.eps) &
                              (d[:, None] <= u[H]+self.eps) &
                              (d[:, None] <= u[Z]+self.eps) &
                              ((dc < 0.) | ~can[:, None]))
        self.nr = np.count_nonzero(valid, axis=1)
        self.use = np.flatnonzero(self.nr)
        self.optional = self.use[can[self.use]]
        self.empty = np.full(n, R, dtype=np.int16)
        self.best, self.obj = None, np.inf
        self.calls = 0
        self.gp = None
        self.gp_tried = False
        self.group_order = [np.empty(0, dtype=int), np.empty(0, dtype=int)]
        self.group_pos = [0, 0]
        if not self.mand.size:
            self.save(self.empty)

    def prepare(self):
        k, r = np.nonzero(self.valid)
        a, h, z = self.edges(k, r)
        avail = np.zeros(self.m)
        for e in (a, h, z):
            q = np.unique(k.astype(np.int64)*self.m+e)
            avail += np.bincount(q % self.m, weights=self.d[q//self.m], minlength=self.m)
        self.eff = np.minimum(avail, self.u)
        self.share = np.divide(self.f, self.eff, out=np.zeros(self.m), where=self.eff > 0)
        self.price = np.zeros(self.m)
        self.rank = self.adjusted(self.share)
        self.paths = [[] for _ in range(self.n)]
        for j, rr, aa, hh, zz, v in zip(k.tolist(), r.tolist(), a.tolist(), h.tolist(), z.tolist(), self.dc[k, r].tolist()):
            self.paths[j].append((rr, aa, hh, zz, v))
        self.dl, self.ul, self.fl, self.cl = self.d.tolist(), self.u.tolist(), self.f.tolist(), self.can.tolist()

    def left(self):
        return self.stop-time.monotonic()

    def edges(self, k, r):
        return self.A[k, r], self.H[r], self.Z[k, r]

    def adjusted(self, price):
        return np.where(self.valid, self.dc+self.d[:, None]*(price[self.A]+price[self.H]+price[self.Z]), np.inf)

    def flow(self, route):
        k = np.flatnonzero(route != self.R)
        flow = np.zeros(self.m)
        for e in self.edges(k, route[k]):
            flow += np.bincount(e, weights=self.d[k], minlength=self.m)
        return flow

    def save(self, route):
        if np.any((route < 0) | (route > self.R)):
            return False
        direct = route == self.R
        if np.any(direct & ~self.can):
            return False
        k = np.flatnonzero(~direct)
        if not self.valid[k, route[k]].all():
            return False
        load = np.zeros_like(self.uraw)
        load[self.shared] = self.flow(route)
        load[self.direct[direct]] = self.d[direct]
        if np.any(load > self.uraw+self.eps):
            return False
        opened = load > 0.
        obj = float(np.dot(load, self.craw)+self.fraw[opened].sum())
        if not np.isfinite(obj) or obj >= self.obj-1e-8:
            return False
        buf = io.BytesIO()
        np.savez_compressed(buf, route=route.astype(np.int16, copy=False), opened=np.packbits(opened, bitorder='big'))
        tmp = self.output.with_name(self.output.name+'.tmp')
        payload = {'npz_base64': base64.b64encode(buf.getvalue()).decode('ascii'), 'objective': obj}
        with tmp.open('w', encoding='utf-8') as f:
            json.dump(payload, f, separators=(',', ':'))
        os.replace(tmp, self.output)
        self.best, self.obj = route.astype(np.int16, copy=True), obj
        return True

    def greedy(self, price, opening, noise=0., mandatory_only=False, amort=.0):
        m = self.mand
        key = self.nr[m].astype(float)+noise*self.rng.random(m.size)
        order = m[np.lexsort((-self.d[m], key))]
        if not mandatory_only:
            rank = self.adjusted(price+.55*self.share)
            k = self.optional
            q = np.partition(np.column_stack((rank[k], np.zeros(k.size))), 1, axis=1)
            key = (-q[:, 0]+.35*(q[:, 1]-q[:, 0]))/np.sqrt(self.d[k])
            if noise:
                key += noise*(.17+np.abs(key))*self.rng.standard_normal(k.size)
            order = np.r_[order, k[np.argsort(-key)]]
        residual, count = self.ul.copy(), [0]*self.m
        p = price.tolist()
        fixed = (opening*self.f).tolist()
        amortized = (amort*self.share).tolist()
        d = self.dl
        route = self.empty.copy()
        for j, k in enumerate(order.tolist()):
            if j % 4096 == 0 and self.best is not None and self.left() < .8:
                break
            w = d[k]
            val, pick = (0. if self.cl[k] else np.inf), None
            for rr, a, h, z, dc in self.paths[k]:
                if residual[a]+self.eps < w or residual[h]+self.eps < w or residual[z]+self.eps < w:
                    continue
                score = dc+w*(p[a]+p[h]+p[z])
                if not count[a]:
                    score += fixed[a]+w*amortized[a]
                if not count[h]:
                    score += fixed[h]+w*amortized[h]
                if not count[z]:
                    score += fixed[z]+w*amortized[z]
                if score < val:
                    val, pick = score, (rr, a, h, z)
            if pick is None:
                if not self.cl[k]:
                    return None
                continue
            rr, a, h, z = pick
            route[k] = rr
            for e in (a, h, z):
                residual[e] -= w
                count[e] += 1
        return route

    def fit_prices(self, seconds, fee):
        if not self.use.size or seconds < 1.:
            return
        end = min(self.stop, time.monotonic()+seconds)
        k = self.use
        A, H, Z = self.A[k], self.H, self.Z[k]
        d, b = self.d[k], self.b
        base = self.dc[k]/d[:, None]+fee[A]+fee[H]+fee[Z]
        base[~self.valid[k]] = np.inf
        direct = np.where(self.can[k], 0., np.inf)
        n1, n2 = self.ns*b, self.ns*b+self.R
        ia, iz = A[:, ::b].ravel(), (Z[:, :b]-n2).ravel()
        norm = max(1., d.sum()/4000.)
        scale = max(.01, float(np.median(1./d)))
        p = self.price.copy()
        last = p

        def fg(p):
            nonlocal last
            if time.monotonic() >= end:
                raise FitTimeout
            last = p.copy()
            c = base+p[A]+p[H]+p[Z]
            low = np.minimum(direct, c.min(axis=1))
            c -= low[:, None]
            c *= -1./tau
            np.exp(c, out=c)
            total = c.sum(axis=1)+np.exp((low-direct)/tau)
            obj = np.dot(d, low-tau*np.log(total))-np.dot(self.eff, p)
            c *= (d/total)[:, None]
            q = c.reshape(-1, b, b)
            loads = np.r_[np.bincount(ia, weights=q.sum(axis=2).ravel(), minlength=n1),
                          c.sum(axis=0),
                          np.bincount(iz, weights=q.sum(axis=1).ravel(), minlength=self.m-n2)]
            return -obj/norm, (self.eff-loads)/norm

        for tau in (.22*scale, .06*scale, .015*scale):
            try:
                p = minimize(fg, p, jac=True, method='L-BFGS-B', bounds=[(0., None)]*self.m,
                             options={'maxiter': 100, 'maxcor': 10, 'ftol': 3e-11}).x
            except FitTimeout:
                p = last
                break
        self.price = p
        self.rank = self.adjusted(p+.65*fee+.35*self.share)

    def polish(self, rounds):
        if self.best is None or self.left() < 2.:
            return False
        route = self.best.copy()
        residual = (self.u-self.flow(route)).tolist()
        count, chosen = [0]*self.m, [None]*self.n
        via = np.flatnonzero(route != self.R)
        for k in via.tolist():
            rr = int(route[k])
            a, h, z = int(self.A[k, rr]), int(self.H[rr]), int(self.Z[k, rr])
            chosen[k] = (rr, a, h, z, float(self.dc[k, rr]))
            count[a] += 1
            count[h] += 1
            count[z] += 1
        changed = False
        d, f = self.dl, self.fl
        for _ in range(rounds):
            moved = 0
            for j, k in enumerate(self.rng.permutation(self.use).tolist()):
                if j % 4096 == 0 and self.left() < .7:
                    break
                old, w = chosen[k], d[k]
                val, pick = 0., old
                if old is not None:
                    val = old[4]
                    for e in old[1:4]:
                        residual[e] += w
                        count[e] -= 1
                        if not count[e]:
                            val += f[e]
                if self.cl[k] and val > 1e-10:
                    val, pick = 0., None
                for rr, a, h, z, dc in self.paths[k]:
                    if dc >= val-1e-10 or min(residual[a], residual[h], residual[z])+1e-9 < w:
                        continue
                    score = dc+(0. if count[a] else f[a])+(0. if count[h] else f[h])+(0. if count[z] else f[z])
                    if score < val-1e-10:
                        val, pick = score, (rr, a, h, z, dc)
                if pick is not None:
                    for e in pick[1:4]:
                        residual[e] -= w
                        count[e] += 1
                if pick != old:
                    moved += 1
                    chosen[k] = pick
                    route[k] = self.R if pick is None else pick[0]
            if not moved:
                break
            changed |= self.save(route)
        return changed

    def improve(self, items, seconds, keep=None, feas=False, lock=False):
        end = min(self.stop, time.monotonic()+seconds)
        if not items.size or end-time.monotonic() < .35:
            return False
        if not self.gp_tried:
            self.gp_tried = True
            try:
                import gurobipy as gp
                self.gp = gp
            except ImportError:
                pass
        current = self.empty if self.best is None else self.best
        old = current[items]
        q = np.flatnonzero(old != self.R)
        load = self.flow(current)
        out = load.copy()
        for e in self.edges(items[q], old[q]):
            out -= np.bincount(e, weights=self.d[items[q]], minlength=self.m)
        out[out < 1e-9] = 0.
        residual = np.maximum(0., self.u-out)
        a, h, z = self.A[items], self.H, self.Z[items]
        w = self.d[items, None]
        allowed = self.valid[items] & (w <= self.eps+np.minimum(np.minimum(residual[a], residual[h]), residual[z]))
        if keep is not None and keep < self.R:
            p = self.price+np.where(out > 0., 0., self.share)
            score = np.where(allowed, self.dc[items]+w*(p[a]+p[h]+p[z]), np.inf)
            pick = np.argpartition(score, keep-1, axis=1)[:, :keep]
            mask = np.zeros_like(allowed)
            np.put_along_axis(mask, pick, True, axis=1)
            allowed &= mask
        allowed[q, old[q]] = True
        ok = allowed.any(axis=1)
        if np.any(~ok & ~self.can[items]):
            return False
        items, old, allowed = items[ok], old[ok], allowed[ok]
        loc, r = np.nonzero(allowed)
        nk, nx = items.size, loc.size
        if not nx:
            return False
        k = items[loc]
        arcs = np.stack(self.edges(k, r))
        keys, inv = np.unique((arcs.astype(np.int64)*nk+loc).ravel(), return_inverse=True)
        e, j = keys//nk, keys % nk
        possible = np.bincount(e, weights=self.d[items[j]], minlength=self.m)
        tight = np.minimum(residual, possible)
        binary = (out == 0.) & (possible > 0.) & (self.f > 0.)
        start = old[loc] == r
        on = np.zeros(self.m, dtype=bool)
        on[arcs[:, start].ravel()] = True
        if lock:
            binary &= ~(on & (load > .36*self.eff))
        y = np.flatnonzero(binary)
        ny = y.size
        yc = np.full(self.m, -1, dtype=np.int32)
        yc[y] = nx+np.arange(ny)
        ids = np.arange(nx, dtype=np.int32)
        repeated = np.tile(ids, 3)
        rf = [loc, nk+arcs.ravel(), nk+y]
        cf = [ids, repeated, yc[y]]
        wf = [np.ones(nx), np.tile(self.d[k], 3), -tight[y]]
        # Link each shipment's combined use of a chargeable arc to its activation.
        strong = binary[e] & (self.d[items[j]] < .98*tight[e])
        if nx > 65000:
            strong &= (e >= self.ns*self.b) & (e < self.ns*self.b+self.R)
        link = np.full(keys.size, -1, dtype=np.int32)
        nr = int(np.count_nonzero(strong))
        link[strong] = np.arange(nr, dtype=np.int32)
        links = link[inv]
        use = links >= 0
        rf.extend((nk+self.m+links[use], nk+self.m+link[strong]))
        cf.extend((repeated[use], yc[e[strong]]))
        wf.extend((np.ones(np.count_nonzero(use)), -np.ones(nr)))
        mat = sparse.coo_matrix((np.concatenate(wf), (np.concatenate(rf), np.concatenate(cf))),
                                shape=(nk+self.m+nr, nx+ny)).tocsr()
        rhs = np.r_[np.ones(nk), tight, np.zeros(nr)]
        rhs[nk+y] = 0.
        required = np.flatnonzero(~self.can[items])
        cost = np.r_[self.dc[k, r], self.f[y]]
        if feas:
            cost[:] = 0.
        self.calls += 1
        solution = None
        gp = self.gp
        if gp is not None and end-time.monotonic() > .18:
            try:
                with gp.Model() as model:
                    model.Params.OutputFlag = 0
                    model.Params.Threads = 2
                    model.Params.FeasibilityTol = 1e-9
                    model.Params.IntFeasTol = 1e-8
                    model.Params.MIPGap = 1e-6
                    model.Params.MIPFocus = int(self.calls % 5 != 0)
                    model.Params.Seed = self.calls % 1000000
                    if feas:
                        model.Params.SolutionLimit = 1
                    v = model.addMVar(nx+ny, obj=cost, vtype=gp.GRB.BINARY)
                    sense = np.full(rhs.size, '<', dtype='<U1')
                    sense[required] = '='
                    model.addMConstr(mat, v, sense, rhs)
                    if self.best is not None:
                        v.Start = np.r_[start, on[y]].astype(float)
                    model.Params.TimeLimit = max(.05, end-time.monotonic())
                    model.optimize()
                    if model.SolCount:
                        solution = v.X
            except gp.GurobiError as exc:
                if exc.errno in (10009, 10010, 10022):
                    self.gp = None
                gp = None
        if gp is None and solution is None and end-time.monotonic() > .3:
            lo = np.full(rhs.size, -np.inf)
            lo[required] = 1.
            with warnings.catch_warnings():
                warnings.simplefilter('ignore', RuntimeWarning)
                result = milp(cost, integrality=np.ones(nx+ny), bounds=Bounds(0., 1.),
                              constraints=LinearConstraint(mat, lo, rhs), options={
                                  'threads': 2, 'time_limit': max(.05, end-time.monotonic()),
                                  'mip_rel_gap': 1e-5, 'mip_feasibility_tolerance': 1e-9})
            solution = result.x
        if solution is None:
            return False
        take = solution[:nx] > .5
        if np.any(np.bincount(loc[take], minlength=nk) > 1):
            return False
        trial = current.copy()
        trial[items] = self.R
        trial[k[take]] = r[take]
        return self.save(trial)

    def groups(self, axis, width):
        total = self.ns if axis == 0 else self.nt
        pos = self.group_pos[axis]
        if pos >= self.group_order[axis].size:
            self.group_order[axis] = self.rng.permutation(total)
            pos = 0
        chosen = self.group_order[axis][pos:pos+width]
        self.group_pos[axis] = pos+width
        ids = self.s if axis == 0 else self.t
        return self.use[np.isin(ids[self.use], chosen)]

    def focus(self, size, mode):
        k = self.use
        if size >= k.size:
            return k
        old = self.best[k]
        via = old != self.R
        rank = self.rank[k]
        lo = rank.min(axis=1)
        lo = np.where(self.can[k], np.minimum(lo, 0.), lo)
        cost = np.zeros(k.size)
        cost[via] = rank[via, old[via]]
        p = .1+np.sqrt(np.minimum(25., np.maximum(0., cost-lo)))
        anchor = np.empty(0, dtype=int)
        if mode == 1 and via.any():
            load = self.flow(self.best)
            on = np.flatnonzero(load > 0.)
            weights = np.sqrt(self.f[on]/np.maximum(load[on], 1e-12)+1e-6)
            weights *= np.where((on >= self.ns*self.b) & (on < self.ns*self.b+self.R), 6., 1.)
            e = self.rng.choice(on, p=weights/weights.sum())
            a, h, z = self.edges(k[via], old[via])
            mask = np.zeros(k.size, dtype=bool)
            mask[via] = (a == e) | (h == e) | (z == e)
            p[mask] *= 5.
            if np.count_nonzero(mask) <= size//2:
                anchor = k[mask]
                p[mask] = 0.
                size -= anchor.size
            if e < self.ns*self.b:
                p[self.s[k] == e//self.b] *= 4.
            elif e >= self.ns*self.b+self.R:
                p[self.t[k] == (e-self.ns*self.b-self.R) % self.nt] *= 4.
            else:
                alt = rank[:, e-self.ns*self.b]-lo
                p *= 1.+2.*np.exp(-np.maximum(0., alt))
        elif mode == 2:
            p = .18+1./(.22+np.minimum(20., np.abs(lo)))+.55*p
        return np.sort(np.r_[anchor, self.rng.choice(k, size, replace=False, p=p/p.sum())])

    def try_greedy(self, price, opening, noise, mandatory=False, amort=0.):
        r = self.greedy(price, opening, noise, mandatory, amort)
        if r is not None:
            return self.save(r)
        return False

    def solve(self):
        if self.best is not None and (not self.use.size or self.left() < 1.):
            return
        if np.any(self.nr[self.mand] == 0):
            raise RuntimeError('A mandatory shipment has no capacity-feasible path')
        self.prepare()
        if self.best is None:
            for noise in (0., .4, .9, 2., 5., 12.):
                if self.try_greedy(.15*self.share, .1, noise, True):
                    break
            if self.best is None:
                self.improve(self.mand, min(100., max(2., .22*self.left())), feas=True)
        for weight, noise in ((.025, 0.), (.21, .1), (.38, .23)):
            if self.left() < 2.:
                break
            self.try_greedy(self.price, weight, noise, amort=.2)
        if self.left() > 12.:
            self.fit_prices(min(42., .10*self.left()), self.share)
        for factor, opening, noise, amort in ((.9, .05, 0., .1), (.55, .2, .06, .25),
                                                (1., .015, .07, .3), (.7, .32, .23, .0),
                                                (.85, .1, .36, .5)):
            if self.left() < 3.:
                break
            self.try_greedy(factor*self.price, opening, noise, amort=amort)
        if self.best is None:
            self.improve(self.mand, self.left(), feas=True)
        if self.best is None:
            raise RuntimeError('No feasible solution found')
        self.polish(3)
        if self.left() > 110. and self.use.size > 800:
            flow = self.flow(self.best)
            divisor = np.maximum(.48*self.eff, np.minimum(self.eff, 1.08*flow))
            fee = np.divide(self.f, divisor, out=np.zeros(self.m), where=divisor > 0.)
            self.fit_prices(min(24., .037*self.left()), fee)
            self.try_greedy(.9*self.price, .12, .1, amort=.3)
            self.try_greedy(.7*self.price, .21, .19, amort=.15)
        it = stall = 0
        while self.left() > 1.5 and self.use.size:
            mode = it % 10
            lock = False
            if self.use.size <= 700:
                items, budget, keep = self.use, min(32., 8.+5.*it), None
            elif mode in (0, 1, 3, 4, 6, 7):
                axis = int(mode in (1, 4, 7))
                width = (3 if mode < 2 else (8 if mode < 5 else 16))
                if self.gp_tried and self.gp is None:
                    width = 2
                items = self.groups(axis, width)
                keep = None if width < 10 else 8
                budget = 4.+.68*width
                if stall > 12 and width >= 8:
                    items = np.union1d(items, self.focus(1500, 2))
            elif mode == 8 and self.gp is not None and self.left() > 40.:
                size = 22000 if it % 20 == 8 else 38000
                items = self.focus(size, 2)
                budget, keep = min(46., .093*self.left()), 3
                lock = it % 20 != 8
            else:
                size, budget, keep = {2: (4000, 10., 5), 5: (6500, 16., 6),
                                      8: (2800, 9., 5), 9: (11000, 23., 4)}[mode]
                if self.gp_tried and self.gp is None:
                    size = min(size, 1000)
                items = self.focus(size, 1 if mode in (5, 9) else 2)
            if stall > 15:
                budget *= 1.3
            better = self.improve(items, min(budget, self.left()), keep=keep, lock=lock)
            if it % 10 == 5 and self.left() > 5.:
                better |= self.polish(2)
            stall = 0 if better else stall+1
            it += 1
            if self.use.size <= 700 and stall >= 3:
                break
        if self.left() > 2.:
            self.polish(2)


def main():
    path = Path(sys.argv[1])
    with path.open(encoding='utf-8') as f:
        ins = json.load(f)
    with np.load(path.parent/'data.npz', allow_pickle=False) as data:
        solver = Solver(ins, data, sys.argv[2])
    try:
        solver.solve()
    except Exception as exc:
        if solver.best is None:
            raise
        print('Optimization stopped after exporting an incumbent:', repr(exc), file=sys.stderr)


if __name__ == '__main__':
    main()
