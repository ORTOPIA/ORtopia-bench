#!/usr/bin/env python3
"""Security-constrained commitment by profile generation and exact primal dispatch."""
import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
for setting in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[setting] = '1'

import base64
import io
import json
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.optimize._highspy import _core as hs

INF = np.inf
TINY = 1e-5

def log(*args):
    print(f'[{time.monotonic()-START:7.1f}s]', *args, flush=True)


class Network:
    def __init__(self, data):
        self.d = data
        self.load = data['demand']
        self.H, self.B = self.load.shape
        self.bus = data['bus']
        self.G = len(self.bus)
        self.edges = data['edges']
        self.L = len(self.edges)
        self.sus = data['susceptance']
        self.normal = data['normal']
        self.emergency = data['emergency']
        self.req = data['reserve']
        self.p = data['pmin']
        self.P = data['pmax']
        self.ru = data['ramp_up']
        self.rd = data['ramp_down']
        self.ut = data['min_up']
        self.dt = data['min_down']
        self.width = data['width']
        self.mc = data['marginal']
        self.fixed = data['on_cost']
        self.start = data['start_cost']
        self.K = self.width.shape[1]
        self.bound = np.concatenate((self.p[:, None], self.p[:, None] + self.width.cumsum(axis=1)), axis=1)
        self.bound[:, -1] = self.P
        self.cost_at_bound = np.concatenate((np.zeros((self.G, 1)), (self.width*self.mc).cumsum(axis=1)), axis=1)
        self.bot = self.bound[:, :-1]
        self.hours = np.arange(self.H)
        self.units = np.arange(self.G)
        self.ones = np.ones((self.G, self.H), dtype=bool)
        self.aa = np.zeros((self.L, self.B))
        self.aa[np.arange(self.L), self.edges[:, 0]] = 1
        self.aa[np.arange(self.L), self.edges[:, 1]] = -1
        self.lapinv = np.linalg.inv((self.aa[:, 1:].T*self.sus) @ self.aa[:, 1:])
        ptdf = (self.sus[:, None] * self.aa[:, 1:]) @ self.lapinv
        bf = ptdf @ self.aa[:, 1:].T
        self.lodf = bf / (1. - np.diag(bf))[None, :]
        np.fill_diagonal(self.lodf, -1.)
        self.cl, self.cc = np.where((self.normal[:, None] + abs(self.lodf)*self.normal[None, :] > self.emergency[:, None]-TINY) & ~np.eye(self.L, dtype=bool))
        self.cf = self.lodf[self.cl, self.cc]
        self.cmax = self.emergency[self.cl]
        self.cutbank = set()
        self.buseye = sp.csr_matrix((np.ones(self.G), (self.bus, self.units)), shape=(self.B, self.G))
        self.energy_rows = self.H*self.B
        self.fixedrow = self.energy_rows
        self.netcols = self.energy_rows
        self.lap = (self.aa.T*self.sus) @ self.aa
        self.fmat = self.sus[:, None]*self.aa
        self.last_cost = INF

    def aggregate(self, yy):
        return (self.buseye @ yy).T

    def angles(self, gen):
        inject = self.aggregate(gen)-self.load
        theta = np.zeros_like(inject)
        theta[:, 1:] = inject[:, 1:] @ self.lapinv
        ff = (theta[:, self.edges[:, 0]]-theta[:, self.edges[:, 1]])*self.sus
        return theta, ff

    def lp_flow(self, vals):
        return vals[:self.netcols].reshape(self.H,self.B) @ self.fmat.T

    def switches(self, xx):
        zz = np.zeros_like(xx)
        ww = np.zeros_like(xx)
        zz[:, 1:] = xx[:, 1:] & ~xx[:, :-1]
        ww[:, 1:] = xx[:, :-1] & ~xx[:, 1:]
        return zz, ww

    def cap(self, xx, zz=None, ww=None):
        if zz is None:
            zz, ww = self.switches(xx)
        cap = self.P[:, None]*xx
        np.copyto(cap, self.ru[:, None], where=zz)
        cap[:, :-1] = np.where(ww[:, 1:], np.minimum(cap[:, :-1], self.rd[:, None]), cap[:, :-1])
        return cap

    def bid(self, yy):
        return np.clip(yy[:, :, None] - self.bot[:, None, :], 0., self.width[:, None, :])

    def costs(self, xx, yy, zz=None):
        if zz is None:
            zz, _ = self.switches(xx)
        return ((xx*self.fixed[:, None]) + zz*self.start[:, None] + (self.bid(yy)*self.mc[:, None, :]).sum(axis=2)).sum(axis=1)

    def validate(self, xx, yy, limit=2e-5):
        zz, ww = self.switches(xx)
        cap = self.cap(xx, zz, ww)
        theta, ff = self.angles(yy)
        dx = np.diff(yy, axis=1)
        off_flows = ff[:, :, None] + self.lodf[None, :, :] * ff[:, None, :]
        err = [abs(yy.sum(axis=0)-self.load.sum(axis=1)).max(),
               (abs(ff)-self.normal).max(), (abs(off_flows)-self.emergency[None, :, None]).max(),
               (self.p[:, None]*xx-yy).max(), (yy-cap).max(),
               (self.req-(cap-yy).sum(axis=0)).max(),
               (dx-self.ru[:, None]).max(), (-dx-self.rd[:, None]).max()]
        starts = np.concatenate((np.zeros((self.G, 1), dtype=np.int32), zz.cumsum(axis=1)), axis=1)
        for t in range(self.H):
            err.append(np.max(starts[:, t+1]-starts[self.units, np.maximum(0, t-self.ut+1)]-xx[:, t]))
            err.append(np.max(starts[:, t+1]-starts[self.units, np.maximum(0, t-self.dt+1)]+xx[self.units, np.maximum(0, t-self.dt)]-1))
        if max(err) > limit or not np.isfinite(yy).all():
            log('Rejected infeasible candidate, maximum violations:', [round(float(v), 6) for v in err[:8]], max(err[8:]))
            return None
        return zz, ww, cap, theta, ff

    def export(self, xx, yy, path):
        checked = self.validate(xx, yy)
        if checked is None:
            return False
        zz, ww, cap, theta, ff = checked
        bid = self.bid(yy)
        yy = self.p[:, None]*xx+bid.sum(axis=2)
        theta, ff = self.angles(yy)
        available = np.maximum(0., cap-yy)
        rr = available * (np.minimum(1., self.req/np.maximum(1e-50, available.sum(axis=0))))
        obj = float((self.fixed[:, None]*xx).sum() + (self.start[:, None]*zz).sum() + (self.mc[:, None, :]*bid).sum())
        if obj >= self.last_cost-1e-5:
            return False
        buf = io.BytesIO()
        np.savez_compressed(buf, on=xx.T, up=zz.T, down=ww.T, reserve=rr.T, generation=yy.T,
                            bid=bid.transpose(1, 0, 2), angle=theta, flow=ff)
        data = {'objective': obj, 'npz_base64': base64.b64encode(buf.getvalue()).decode('ascii')}
        tmp = str(path)+'.writing'
        with open(tmp, 'w') as stream:
            json.dump(data, stream, separators=(',', ':'))
        os.replace(tmp, path)
        self.last_cost = obj
        log(f'Incumbent {obj:,.4f}')
        return True

    def fallback(self):
        xx = self.ones.copy()
        base = np.bincount(self.bus, weights=self.p, minlength=self.B)
        cap = np.bincount(self.bus, weights=self.P-self.p, minlength=self.B)
        yy = self.p[:, None]+(self.P-self.p)[:, None]*((self.load-base)/cap)[:, self.bus].T
        return xx, yy

    def initial_prices(self):
        candidates = np.linspace(np.min(self.mc), np.max(self.mc), 301)
        best = np.empty((len(candidates), 2))
        for j, lam in enumerate(candidates):
            inc = self.width*(self.mc < lam)
            gen = self.p + inc.sum(axis=1)
            cost = self.fixed+(inc*self.mc).sum(axis=1)
            on = cost < lam*gen
            best[j] = gen[on].sum(), self.P[on].sum()
        lam = np.interp(self.load.sum(axis=1), best[:, 0], candidates)
        return np.broadcast_to(lam[:, None], (self.H, self.B)).copy(), np.zeros(self.H)

    def price(self, lam, mu, repair=True, indices=None):
        if indices is None:
            indices = slice(None)
            gnum = self.G
        else:
            gnum = len(indices)
        p, P = self.p[indices], self.P[indices]
        ru, rd = self.ru[indices], self.rd[indices]
        ut, dt = self.ut[indices], self.dt[indices]
        oc, sc = self.fixed[indices], self.start[indices]
        bot, wid, mc = self.bot[indices], self.width[indices], self.mc[indices]
        price = lam[:, self.bus[indices]].T-mu
        target = p[:, None] + ((mc[:, None, :] < price[:, :, None])*wid[:, None, :]).sum(axis=2)
        normal = (np.clip(target[:, :, None]-bot[:, None, :], 0, wid[:, None, :])*mc[:, None, :]).sum(axis=2) - target*price
        def delta_at(caps):
            power = np.minimum(target, caps[:, None])
            return ((np.clip(power[:, :, None]-bot[:, None, :], 0, wid[:, None, :])*mc[:, None, :]).sum(axis=2)
                    - power*price - normal + (P-caps)[:, None]*mu)
        aup, adn, aboth = delta_at(ru), delta_at(rd), delta_at(np.minimum(ru, rd))
        normal += oc[:, None]-P[:, None]*mu
        prefix = np.empty((self.H+1, gnum))
        prefix[0] = 0.
        np.cumsum(normal.T, axis=0, out=prefix[1:])
        start = np.zeros_like(prefix[:-1])
        start[1:] = aup[:, 1:].T+sc
        end = adn.T.copy()
        end[-1] = 0.
        pres = np.maximum(0, self.hours[:, None]-dt)
        units = np.arange(gnum)
        best = np.zeros_like(prefix)
        prev = np.full((self.H+1, gnum), -1, np.int16)
        for e in range(self.H):
            value = prefix[e+1]-prefix[:e+1]+start[:e+1]+end[e]+best[pres[:e+1], units]
            if 0 < e < self.H-1:
                value[e] = prefix[e+1]-prefix[e]+aboth[:, e]+sc+best[pres[e], units]
            if e < self.H-1 and e > 0:
                valid = (e+1-self.hours[1:e+1, None]) >= ut
                value[1:] = np.where(valid, value[1:], INF)
            opt = np.argmin(value, axis=0)
            val = value[opt, units]
            update = val < best[e]-1e-9
            best[e+1] = np.where(update, val, best[e])
            prev[e+1] = np.where(update, opt, -1)
        xx = np.zeros((gnum, self.H), dtype=bool)
        todo = np.full(gnum, self.H, dtype=int)
        for e in range(self.H, 0, -1):
            s = prev[e]
            active = todo == e
            good = active & (s >= 0)
            if good.any():
                xx[good] |= (self.hours <= e-1) & (self.hours >= s[good, None])
            todo = np.where(active, np.where(good, np.maximum(0, s-dt), e-1), todo)
        zz, ww = self.switches(xx)
        cap = P[:, None]*xx
        np.copyto(cap, ru[:, None], where=zz)
        cap[:, :-1] = np.where(ww[:, 1:], np.minimum(cap[:, :-1], rd[:, None]), cap[:, :-1])
        yy = np.minimum(target, cap)
        if repair:
            yy = self.repair_ramps(xx, yy, cap, price, indices)
        return xx, yy, cap, best[-1]

    def repair_ramps(self, xx, yy, cap, price, indices=slice(None)):
        ru, rd = self.ru[indices], self.rd[indices]
        change = np.diff(yy, axis=1)
        bad = np.any((change > ru[:, None]+1e-9) | (change < -rd[:, None]-1e-9), axis=1)
        if not bad.any():
            return yy
        ru, rd = ru[bad], rd[bad]
        ref = yy[bad]
        cap = cap[bad]
        floor = self.p[indices][bad, None]*xx[bad]
        price = price[bad]
        bot, wid, mc = self.bot[indices][bad], self.width[indices][bad], self.mc[indices][bad]
        upper = cap.copy()
        low = ref.copy()
        high = ref.copy()
        for h in range(1, self.H):
            upper[:, h] = np.minimum(upper[:, h], upper[:, h-1]+ru)
            low[:, h] = np.minimum(low[:, h], low[:, h-1]+ru)
            high[:, h] = np.maximum(high[:, h], high[:, h-1]-rd)
        for h in range(self.H-2, -1, -1):
            upper[:, h] = np.minimum(upper[:, h], upper[:, h+1]+rd)
            low[:, h] = np.minimum(low[:, h], low[:, h+1]+rd)
            high[:, h] = np.maximum(high[:, h], high[:, h+1]-ru)
        high = np.minimum(high, upper)
        def polish(lv):
            for r in (range(self.H), range(self.H-1, -1, -1)):
                for h in r:
                    lb = floor[:, h].copy()
                    ub = upper[:, h].copy()
                    if h:
                        lb = np.maximum(lb, lv[:, h-1]-rd)
                        ub = np.minimum(ub, lv[:, h-1]+ru)
                    if h+1 < self.H:
                        lb = np.maximum(lb, lv[:, h+1]-ru)
                        ub = np.minimum(ub, lv[:, h+1]+rd)
                    lv[:, h] = np.clip(ref[:, h], lb, ub)
            incr = np.clip(lv[:, :, None]-bot[:, None, :], 0, wid[:, None, :])
            return ((incr*mc[:, None, :]).sum(axis=2)-price*lv).sum(axis=1)
        lc, hc = polish(low), polish(high)
        yy[bad] = np.where((lc < hc)[:, None], low, high)
        return yy

    def cuts(self, ff, seen, width=2):
        flow = ff[:, self.cl]+ff[:, self.cc]*self.cf
        viol = abs(flow)-self.cmax
        hh, pp = np.where(viol > -TINY*.4)
        base = [(int(h),int(l),-1) for h,l in zip(*np.where(abs(ff)>self.normal-TINY*.4)) if (int(h),int(l),-1) not in seen]
        order = np.argsort(viol[hh, pp])[::-1]
        per = {}
        new = base
        seen.update(base)
        for i in order:
            h, l, c = int(hh[i]), int(self.cl[pp[i]]), int(self.cc[pp[i]])
            key = (h, l, c)
            if key not in seen and per.get((h, l), 0) < width:
                per[h, l] = per.get((h, l), 0)+1
                seen.add(key)
                new.append(key)
        self.cutbank.update(new)
        return new


def options(verbose=False):
    lp = hs._Highs()
    lp.setOptionValue('output_flag', verbose)
    lp.setOptionValue('threads', 1)
    lp.setOptionValue('primal_feasibility_tolerance', 1e-7)
    lp.setOptionValue('dual_feasibility_tolerance', 1e-7)
    lp.setOptionValue('simplex_scale_strategy', 2)
    lp.setOptionValue('simplex_strategy', 1)
    return lp


def rows(lp, lo, hi, matrix=None):
    if matrix is None:
        lp.addRows(len(lo), np.asarray(lo, float), np.asarray(hi, float), 0,
                   np.zeros(len(lo)+1, dtype=np.int32), np.empty(0, np.int32), np.empty(0))
        return
    mat = sp.csr_matrix(matrix)
    status = lp.addRows(len(lo), np.asarray(lo, float), np.asarray(hi, float), len(mat.data),
                        mat.indptr.astype(np.int32, copy=False), mat.indices.astype(np.int32, copy=False), mat.data)
    if status == hs.HighsStatus.kError:
        raise RuntimeError('could not add LP rows')


def cols(lp, obj, lo, hi, matrix):
    mat = sp.csc_matrix(matrix)
    status = lp.addCols(len(obj), np.asarray(obj, float), np.broadcast_to(lo, (len(obj),)).astype(float),
                        np.broadcast_to(hi, (len(obj),)).astype(float), len(mat.data),
                        mat.indptr.astype(np.int32, copy=False), mat.indices.astype(np.int32, copy=False), mat.data)
    if status == hs.HighsStatus.kError:
        raise RuntimeError('could not add LP columns')


def network_lp(net, rhs, reserve=None, convexity=0):
    nb, nl, h = net.B, net.L, net.H
    lp = options()
    rhs = rhs.ravel()
    lo, hi = rhs, rhs
    if reserve is not None:
        lo = np.r_[lo, reserve, np.ones(convexity)]
        hi = np.r_[hi, np.full(h, INF), np.ones(convexity)]
    rows(lp, lo, hi)
    mat = sp.kron(sp.eye(h), -sp.csr_matrix(net.lap), format='csc')
    mat = sp.csc_matrix((mat.data, mat.indices, mat.indptr), shape=(len(lo), mat.shape[1]))
    alo = np.full((h, nb), -INF)
    alo[:, 0] = 0
    cols(lp, np.zeros(net.netcols), alo.ravel(), -alo.ravel(), mat)
    return lp


def add_cuts(lp, net, cuts):
    if not len(cuts):
        return
    tt, ll, cc = np.asarray(cuts).T
    outage = cc >= 0
    ff = net.fmat[ll]+(outage*net.lodf[ll,cc])[:,None]*net.fmat[cc]
    i,j = np.where(abs(ff)>1e-12)
    mat = sp.coo_matrix((ff[i,j], (i,tt[i]*net.B+j)),shape=(len(cuts),lp.getNumCol())).tocsr()
    limit = np.where(outage,net.emergency[ll],net.normal[ll])-TINY
    rows(lp, -limit, limit, mat)


def set_time(lp, deadline):
    lp.setOptionValue('time_limit', lp.getRunTime()+max(.05, deadline-time.monotonic()))


class Master:
    def __init__(self, net, lam, mu):
        self.n = net
        self.lp = network_lp(net, net.load, net.req, net.G)
        self.seen = set(net.cutbank)
        add_cuts(self.lp, net, sorted(self.seen))
        self.off = net.netcols+2*net.energy_rows+net.H
        ids = np.r_[np.arange(net.energy_rows), np.arange(net.energy_rows), net.fixedrow+np.arange(net.H)]
        count = len(ids)
        cols(self.lp, np.zeros(count), 0., INF, sp.csc_matrix((np.r_[np.ones(net.energy_rows), -np.ones(net.energy_rows), np.ones(net.H)],
                ids, np.arange(count+1, dtype=np.int32)), shape=(self.lp.getNumRow(), count)))
        self.setbox(lam, 2., 8.)
        self.uid = np.empty(0, np.int32)
        self.masks = np.empty(0, np.uint32)
        self.py = np.empty((0, net.H))
        self.pc = np.empty((0, net.H))
        self.obj = np.empty(0)
        self.bit = np.left_shift(np.uint32(1), np.arange(net.H, dtype=np.uint32))

    def setbox(self, lam, radius, maxmu):
        n = self.n
        price = np.r_[(lam+radius).ravel(), (-lam+radius).ravel(), np.full(n.H, maxmu)]
        ids = np.arange(n.netcols, n.netcols+len(price), dtype=np.int32)
        self.lp.changeColsCost(len(ids), ids, price)

    def add(self, ids, xx, yy, cap, cost):
        n = self.n
        if not len(ids):
            return
        ids = np.asarray(ids, np.int32)
        count = len(ids)
        setrow = np.column_stack((n.fixedrow+n.H+ids, n.hours*n.B+n.bus[ids, None],
                                    np.broadcast_to(n.fixedrow+n.hours, (count, n.H))))
        val = np.column_stack((np.ones(count), yy, cap-yy))
        mask = abs(val) > 1e-10
        mat = sp.csc_matrix((val[mask], setrow[mask].astype(np.int32), np.r_[0, np.cumsum(mask.sum(axis=1), dtype=np.int32)]),
                             shape=(self.lp.getNumRow(), count))
        cols(self.lp, cost, 0., INF, mat)
        self.uid = np.concatenate((self.uid, ids))
        self.masks = np.concatenate((self.masks, xx @ self.bit))
        self.py = np.concatenate((self.py, yy))
        self.pc = np.concatenate((self.pc, cap))
        self.obj = np.concatenate((self.obj, cost))

    def solve(self, deadline):
        n, lp = self.n, self.lp
        for _ in range(20):
            if time.monotonic() > deadline:
                return None
            set_time(lp, deadline)
            lp.run()
            if lp.getModelStatus() != hs.HighsModelStatus.kOptimal:
                log('Master status', lp.modelStatusToString(lp.getModelStatus()))
                return None
            sol = lp.getSolution()
            val = np.asarray(sol.col_value)
            flow = n.lp_flow(val)
            new = n.cuts(flow, self.seen)
            if not new:
                dv = np.asarray(sol.row_dual)
                aa = val[n.netcols:self.off]
                weights = val[self.off:]
                return dv[:n.energy_rows].reshape(n.H, n.B), dv[n.fixedrow:n.fixedrow+n.H], dv[n.fixedrow+n.H:n.fixedrow+n.H+n.G], weights, aa
            log('Master separation:', len(new), 'new rows')
            add_cuts(lp, n, new)
        return None

    def prune(self, weights, gen_dual, lam, mu, limit=5.):
        n = self.n
        ids = np.where(weights < 1e-8)[0]
        uid = self.uid[ids]
        eff = self.obj[ids] - ((lam[:, n.bus[uid]].T-mu)*self.py[ids]+mu*self.pc[ids]).sum(axis=1) - gen_dual[uid]
        remove = ids[eff > limit]
        if not len(remove):
            return
        self.lp.deleteCols(len(remove), (self.off+remove).astype(np.int32))
        keep = np.ones(len(weights), dtype=bool)
        keep[remove] = False
        self.uid, self.masks, self.py, self.pc, self.obj = self.uid[keep], self.masks[keep], self.py[keep], self.pc[keep], self.obj[keep]

    def add_price(self, lam, mu, dd, true_lam=None, true_mu=None, tol=.005, maxcols=None):
        n = self.n
        xx, yy, cap, lo = n.price(lam, mu)
        cost = n.costs(xx, yy)
        if true_lam is None:
            true_lam, true_mu = lam, mu
        rc = cost-((true_lam[:, n.bus].T-true_mu)*yy+true_mu*cap).sum(axis=1)-dd
        ids = np.flatnonzero(rc < -tol)
        if maxcols is not None and len(ids) > maxcols:
            ids = ids[np.argpartition(rc[ids], maxcols)[:maxcols]]
        self.add(ids, xx[ids], yy[ids], cap[ids], cost[ids])
        return len(ids), float(np.minimum(rc, 0).sum()), float((np.minimum(lo-dd, 0)).sum())


def round_master(master, weights, lam, mu, rng, trial):
    n = master.n
    ii = np.flatnonzero(weights > 1e-8)
    ii = ii[np.lexsort((master.masks[ii], master.uid[ii]))]
    u, m = master.uid[ii], master.masks[ii]
    starts = np.flatnonzero(np.r_[True, (u[1:] != u[:-1]) | (m[1:] != m[:-1])])
    group_w = np.add.reduceat(weights[ii], starts)
    group_p = np.add.reduceat(master.py[ii]*weights[ii, None], starts, axis=0)/group_w[:, None]
    group_c = master.pc[ii[starts]]
    group_cost = np.add.reduceat(master.obj[ii]*weights[ii], starts)/group_w
    u, m = u[starts], m[starts]
    pointer = np.searchsorted(u, np.arange(n.G+1))
    frac = np.where(np.diff(pointer) > 1)[0]
    choose = pointer[:-1].copy()
    if len(frac):
        expected_y = n.aggregate(np.add.reduceat(group_w[:, None]*group_p, pointer[:-1], axis=0)).T
        expected_c = (group_w[:, None]*group_c).sum(axis=0)
        for g in frac:
            a, b = pointer[g:g+2]
            choose[g] = a + (np.argmax(group_w[a:b]) if trial == 0 else rng.choice(b-a, p=group_w[a:b]/group_w[a:b].sum()))
        gen_err = n.aggregate(group_p[choose]).T-expected_y
        capacity = group_c[choose].sum(axis=0)
        delta_c = capacity-expected_c
        gap = capacity-(n.load.sum(axis=1)+n.req+.05)
        price = lam[:, n.bus[u]].T-mu
        reduced = group_cost-(price*group_p+mu*group_c).sum(axis=1)
        alpha = .08 + .05*(trial % 3)
        for _ in range(6):
            changes = 0
            for g in rng.permutation(frac):
                a, b = pointer[g:g+2]
                curr = choose[g]
                bus = n.bus[g]
                dp = group_p[a:b]-group_p[curr]
                dc = group_c[a:b]-group_c[curr]
                val = (dp**2+2*dp*gen_err[bus]).sum(axis=1)
                val += (dc**2+2*dc*delta_c).sum(axis=1)*.008
                val += .9*(np.minimum(gap+dc, 0)**2-np.minimum(gap, 0)**2).sum(axis=1)
                val += (reduced[a:b]-reduced[curr])*10.
                val += alpha*100*(group_w[curr]-group_w[a:b])
                best = np.argmin(val)
                if best+a != curr:
                    choose[g] = best+a
                    gen_err[bus] += dp[best]
                    gap += dc[best]
                    delta_c += dc[best]
                    changes += 1
            if not changes:
                break
    xx = (m[choose, None] & master.bit) != 0
    yy = group_p[choose].copy()
    return xx, yy, len(frac)


def repair_capacity(n, xx, yy, lam, mu, spare=.01):
    cap = n.cap(xx)
    deficit = n.req+n.load.sum(axis=1)+spare-cap.sum(axis=0)
    if deficit.max() <= 0:
        return xx, yy
    newcap = n.P[:, None]-cap
    # A permanently committed unit has no start costs or transitional derates.
    price = lam[:, n.bus].T
    target = n.p[:, None]+(n.width[:, None, :]*(n.mc[:, None, :]<price[:, :, None])).sum(axis=2)
    target = n.repair_ramps(n.ones, target, n.P[:, None]*n.ones, price)
    dc = n.costs(n.ones, target)-n.costs(xx, yy)-(price*(target-yy)).sum(axis=1)
    excluded = np.all(xx, axis=1)
    for _ in range(n.G):
        need = np.maximum(deficit, 0)
        if need.max() <= 1e-8:
            break
        impact = np.minimum(need, newcap).sum(axis=1)
        idx = np.argmin(np.where((~excluded) & (impact > 1e-8), (np.maximum(dc, 0.)+1.)/np.maximum(1e-9, impact), INF))
        if excluded[idx] or impact[idx] < 1e-8:
            break
        xx[idx] = True
        yy[idx] = target[idx]
        excluded[idx] = True
        deficit -= newcap[idx]
    return xx, yy


def dispatch(n, xx, ref, lam, deadline, restricted=True, verbose=False):
    zz, ww = n.switches(xx)
    cap = n.cap(xx, zz, ww)
    low = n.p[:, None]*xx
    if np.any(cap.sum(axis=0) < n.req+n.load.sum(axis=1)-1e-6) or np.any(low.sum(axis=0) > n.load.sum(axis=1)+1e-6):
        return None
    upper = cap.copy()
    for h in range(1, n.H):
        upper[:, h] = np.minimum(upper[:, h], upper[:, h-1]+n.ru)
    for h in range(n.H-2, -1, -1):
        upper[:, h] = np.minimum(upper[:, h], upper[:, h+1]+n.rd)
    widths = np.minimum(n.width[:, None, :], np.maximum(0., upper[:, :, None]-n.bot[:, None, :]))
    ref_bid = np.minimum(widths, n.bid(ref))
    nodal = lam[:, n.bus].T
    fix = np.zeros_like(widths)
    allowed = widths.copy()
    if restricted:
        # Keep enough continuous flexibility for rounding and different ramp regimes.
        baseband = 1.7
        target_up = (n.mc[:, None, :] <= nodal[:, :, None]+baseband)
        target_dn = (n.mc[:, None, :] >= nodal[:, :, None]-baseband)
        grow = np.abs(ref_bid.sum(axis=2) - np.sum(widths*(n.mc[:, None, :]<nodal[:, :, None]), axis=2))
        wiggle = (.2 + .07*(n.P-n.p))[:, None] + np.minimum(5., .13*grow)
        lo_output = np.maximum(low, ref-wiggle)
        hi_output = np.minimum(upper, ref+wiggle)
        fix = np.minimum(widths, np.minimum(ref_bid, np.maximum(0., lo_output[:, :, None]-n.bot[:, None, :])))
        fix = np.where(target_dn, 0., fix)
        allowed = np.maximum(ref_bid, np.minimum(widths, np.maximum(0., hi_output[:, :, None]-n.bot[:, None, :])))
        allowed = np.where(target_up, widths, allowed)
    offset = low+fix.sum(axis=2)
    flex = allowed-fix
    u, t, k = np.where(flex > 1e-9)
    count = len(u)
    bid_index = np.full((n.G, n.H, n.K), -1, np.int32)
    first = n.netcols + 2*n.energy_rows
    bid_index[u, t, k] = first+np.arange(count, dtype=np.int32)
    lp = network_lp(n, n.load - n.aggregate(offset))
    lp.setOptionValue('output_flag', verbose)
    seen = set(n.cutbank)
    if len(seen) > 18000:
        _, f = n.angles(ref)
        seen = {c for c in seen if c[2]<0 or abs(f[c[0], c[1]] + n.lodf[c[1], c[2]]*f[c[0], c[2]]) > n.emergency[c[1]]-45.}
    add_cuts(lp, n, sorted(seen))
    const = (lam @ n.lap).ravel()
    lp.changeColsCost(len(const), np.arange(len(const), dtype=np.int32), const)
    ids = np.tile(np.arange(n.energy_rows, dtype=np.int32), 2)
    signs = np.r_[np.ones(n.energy_rows), -np.ones(n.energy_rows)]
    cols(lp, np.full(len(ids), 300.), 0., INF, sp.csc_matrix((signs, ids, np.arange(len(ids)+1, dtype=np.int32)), shape=(lp.getNumRow(), len(ids))))
    rid = t*n.B+n.bus[u]
    delta = n.mc[u, k]-nodal[u, t]
    cols(lp, delta, 0., flex[u, t, k], sp.csc_matrix((np.ones(count), rid.astype(np.int32), np.arange(count+1, dtype=np.int32)), shape=(lp.getNumRow(), count)))
    # Relax ramps initially, add every violated ramp pair on demand.
    ramp_seen = np.zeros((n.G, n.H-1), dtype=bool)
    opts = hs.HighsBasisStatus
    basis = hs.HighsBasis()
    basis.col_status = [opts.kZero]*n.energy_rows + [opts.kLower]*(n.netcols-n.energy_rows+2*n.energy_rows) + [opts.kUpper if d<0 else opts.kLower for d in delta]
    basis.row_status = [opts.kBasic]*lp.getNumRow()
    lp.setBasis(basis)
    log(f'Dispatch: {count:,} flexible bids, {len(seen):,} outage rows'+(' (restricted)' if restricted else ''))
    for passno in range(35):
        if time.monotonic() >= deadline:
            return None
        set_time(lp, deadline)
        lp.run()
        status = lp.getModelStatus()
        if status != hs.HighsModelStatus.kOptimal:
            log('Dispatch status', lp.modelStatusToString(status))
            return None
        sol = lp.getSolution()
        vals = np.asarray(sol.col_value)
        slack = vals[n.netcols:first].sum()
        if slack > 1e-5:
            log(f'Dispatch slack {slack:.5f}')
            return None
        ff = n.lp_flow(vals)
        yy = offset.copy()
        np.add.at(yy, (u,t), vals[first:])
        ramp = np.diff(yy, axis=1)
        gu, ht = np.where(((ramp > n.ru[:, None]+1e-7) | (-ramp > n.rd[:, None]+1e-7)) & ~ramp_seen)
        new = n.cuts(ff, seen)
        if not len(gu) and not len(new):
            ep = np.asarray(sol.row_dual[:n.energy_rows]).reshape(n.H,n.B)+lam
            return yy, ep
        if len(gu):
            ramp_seen[gu, ht] = True
            inds = np.hstack((bid_index[gu, ht, :], bid_index[gu, ht+1, :]))
            mask = inds >= 0
            entries = np.where(mask, np.r_[np.full(n.K, -1.), np.ones(n.K)], 0.)
            mat = sp.csr_matrix((entries[mask], inds[mask].astype(np.int32), np.r_[0, np.cumsum(mask.sum(axis=1), dtype=np.int32)]), shape=(len(gu), lp.getNumCol()))
            rrhs = offset[gu, ht+1]-offset[gu, ht]
            rows(lp, -n.rd[gu]-rrhs, n.ru[gu]-rrhs, mat)
        add_cuts(lp, n, new)
        if verbose:
            log('Dispatch pass',passno,'new ramps',len(gu),'new security rows',len(new))
    return None


def reference_prices(n, initial, deadline):
    """Hourly continuous convex hull of offers, with exact outage separation."""
    avg = (n.fixed[:, None]+n.cost_at_bound)/n.bound
    best = np.argmin(avg, axis=1)
    first = n.bound[n.units, best]
    gen = np.column_stack((first, n.width*(np.arange(n.K)>=best[:, None])))
    cost = np.column_stack((avg[n.units, best], n.mc))
    ident = n.hours[:, None, None]*n.B + n.bus[None, :, None]
    ident = np.broadcast_to(ident, (n.H, n.G, n.K+1))
    for bus in range(n.B):
        ii = n.bus == bus
        vv = cost[ii].ravel()
        ww = gen[ii].ravel()
        ss = np.argsort(vv)
        vv, ww = vv[ss], ww[ss]
        use = ww > 1e-9
        initial[:,bus] = np.interp(n.load[:,bus], ww[use].cumsum(), vv[use])
    center = initial[:, n.bus][:,:,None]
    spread = 19.
    fixed = gen[None, :, :] * (cost[None, :, :] < center-spread)
    msk = (gen[None, :, :] > 1e-9) & (np.abs(cost[None, :, :]-center) <= spread)
    h, u, k = np.where(msk)
    rhs = n.load.ravel()-np.bincount(ident.ravel(), weights=fixed.ravel(), minlength=n.energy_rows)
    lp = network_lp(n, rhs)
    seen = set(n.cutbank)
    add_cuts(lp, n, sorted(seen))
    const = (initial @ n.lap).ravel()
    lp.changeColsCost(len(const), np.arange(len(const), dtype=np.int32), const)
    idx = np.r_[np.arange(n.energy_rows, dtype=np.int32), np.arange(n.energy_rows, dtype=np.int32), ident[msk]]
    val = np.r_[np.ones(n.energy_rows), -np.ones(n.energy_rows), np.ones(len(h))]
    delta = cost[u,k]-initial[h,n.bus[u]]
    cols(lp, np.r_[np.full(2*n.energy_rows, 40.), delta], 0., np.r_[np.full(2*n.energy_rows, INF), gen[u,k]],
         sp.csc_matrix((val, idx, np.arange(len(idx)+1, dtype=np.int32)), shape=(lp.getNumRow(), len(idx))))
    opts = hs.HighsBasisStatus
    basis = hs.HighsBasis()
    basis.col_status = [opts.kZero]*n.energy_rows + [opts.kLower]*(n.netcols-n.energy_rows+2*n.energy_rows) + [opts.kUpper if d<0 else opts.kLower for d in delta]
    basis.row_status = [opts.kBasic]*lp.getNumRow()
    lp.setBasis(basis)
    for iteration in range(18):
        if time.monotonic() >= deadline:
            break
        set_time(lp, deadline)
        lp.run()
        if lp.getModelStatus() != hs.HighsModelStatus.kOptimal:
            break
        sol = lp.getSolution()
        vals = np.asarray(sol.col_value)
        ff = n.lp_flow(vals)
        cuts = n.cuts(ff, seen)
        if cuts:
            add_cuts(lp, n, cuts)
        else:
            if vals[n.netcols:n.netcols+2*n.energy_rows].sum() < 1e-5:
                price = np.asarray(sol.row_dual[:n.energy_rows]).reshape(n.H,n.B)+initial
                n.cutbank = {(t,l,c) for t,l,c in seen if (abs(ff[t,l])-n.normal[l] if c<0 else abs(ff[t,l]+n.lodf[l,c]*ff[t,c])-n.emergency[l]) > -22.}
                log('Reference dispatch prices:', price.min(), price.max(), 'active neighborhood', len(n.cutbank))
                return price
            break
    return initial


def polish_bus(n, ids, x, y, price, candidates, need, seconds):
    h, g, k = n.H, len(ids), n.K
    unit, masks = zip(*candidates)
    unit, masks = np.asarray(unit), np.asarray(masks, dtype=np.uint32)
    patterns = (masks[:, None] & (np.uint32(1) << np.arange(h, dtype=np.uint32))) != 0
    on = x[ids].copy()
    old = y[ids].copy()
    pu, pd = n.ru[ids], n.rd[ids]
    om, pm = n.p[ids], n.P[ids]
    basec = np.where(on, pm[:, None], 0.)
    up, down = n.switches(on)
    basec = np.where(up, pu[:, None], basec)
    basec[:, :-1] = np.where(down[:, 1:], np.minimum(basec[:, :-1], pd[:, None]), basec[:, :-1])
    up1, down1 = n.switches(patterns)
    newc = np.where(patterns, pm[unit,None], 0.)
    newc = np.where(up1, pu[unit,None], newc)
    newc[:, :-1] = np.where(down1[:, 1:], np.minimum(newc[:, :-1], pd[unit,None]), newc[:, :-1])
    floor0 = om[:, None]*on
    floor1 = om[unit,None]*patterns
    floor_diff = floor1-floor0[unit]
    cap_diff = newc-basec[unit]
    diffobj = (patterns.sum(axis=1)-on[unit].sum(axis=1))*n.fixed[ids[unit]]
    diffobj += (up1.sum(axis=1)-up[unit].sum(axis=1))*n.start[ids[unit]]
    varg = np.zeros(g, dtype=bool)
    varg[unit] = True
    bot = n.bot[ids, None, :]
    wid = n.width[ids, None, :]
    bid0 = np.clip(old[:,:,None]-bot, 0., wid)
    possible = np.clip(basec[:,:,None]-bot, 0., wid)
    np.maximum.at(possible, unit, np.clip(newc[:,:,None]-bot[unit], 0., wid[unit]))
    flexible = varg[:,None,None] | (abs(n.mc[ids,None,:]-price[None,:,None]) < 1.05)
    range_power = .6+.03*n.P[ids]
    bidlo = np.where(flexible, 0., np.clip((old-range_power[:,None])[:,:,None]-bot, 0., wid))
    bidhi = np.where(flexible, possible, np.minimum(possible, np.clip((old+range_power[:,None])[:,:,None]-bot, 0., wid)))
    offset = floor0 + bidlo.sum(axis=2)
    u, t, b = np.where(bidhi-bidlo>1e-9)
    fidx = u*h+t
    nv = len(unit)
    nt = len(u)
    row = (h*unit[:,None]+n.hours).ravel()
    col = np.repeat(np.arange(nv), h)
    dm = sp.csr_matrix((floor_diff.ravel(), (row,col)),shape=(g*h,nv))
    dc = sp.csr_matrix((cap_diff.ravel(), (row,col)),shape=(g*h,nv))
    qb = sp.csr_matrix((np.ones(nt), (fidx,np.arange(nt))),shape=(g*h,nt))
    addm = sp.hstack((dm,qb),format='csr')
    index = np.arange(g*h)
    agg = sp.csr_matrix((np.ones(g*h),(index%h,index)),shape=(h,g*h))
    a_cap = sp.hstack((dm-dc,qb),format='csr')
    cap_mask = np.repeat(varg, h)
    r_idx = np.arange(g*h).reshape(g,h)[:,:-1].ravel()
    rampm = addm[r_idx+1]-addm[r_idx]
    # Keep all possible ramp rows; empty rows are eliminated by presolve.
    jj = np.flatnonzero(np.asarray(rampm.getnnz(axis=1))>0)
    ramp_rb = np.diff(offset,axis=1).ravel()[jj]
    dualrow = sp.hstack((agg@dc, sp.csr_matrix((h,nt))),format='csr')
    comb = sp.csr_matrix((np.ones(nv), (unit,np.arange(nv))),shape=(g,nv))
    comb = sp.hstack((comb[varg], sp.csr_matrix((varg.sum(),nt))),format='csr')
    req = old.sum(axis=0)-offset.sum(axis=0)
    rows_lo = np.r_[req, need, np.full(cap_mask.sum(),-INF), (-pd[:,None]*np.ones((1,h-1))).ravel()[jj]-ramp_rb, np.full(varg.sum(),-INF)]
    rows_hi = np.r_[req, np.full(h,INF), (basec-offset).ravel()[cap_mask], (pu[:,None]*np.ones((1,h-1))).ravel()[jj]-ramp_rb, np.ones(varg.sum())]
    mat = sp.vstack((agg@addm,dualrow,a_cap[cap_mask],rampm[jj],comb),format='csc')
    lp = options()
    lp.setOptionValue('mip_rel_gap', 0.001)
    lp.setOptionValue('mip_abs_gap', .5)
    lp.setOptionValue('time_limit',max(.05,seconds))
    rows(lp,rows_lo,rows_hi)
    costs = np.r_[diffobj,n.mc[ids[u],b]]
    upper = np.r_[np.ones(nv), (bidhi-bidlo)[u,t,b]]
    cols(lp,costs,0.,upper,mat)
    lp.changeColsIntegrality(nv, np.arange(nv,dtype=np.int32), np.ones(nv,dtype=np.uint8))
    initial = np.r_[np.zeros(nv), (bid0-bidlo)[u,t,b]]
    lp.setSolution(len(initial),np.arange(len(initial),dtype=np.int32),initial)
    lp.run()
    sol = lp.getSolution()
    if not sol.value_valid or lp.getInfo().primal_solution_status != hs.kSolutionStatusFeasible:
        return None
    val = np.asarray(sol.col_value)
    if costs@(val-initial) >= -1e-4:
        return None
    chosen = np.where(val[:nv]>.5)[0]
    on[unit[chosen]] = patterns[chosen]
    yy = offset.copy()
    np.add.at(yy,(u,t),val[nv:])
    np.add.at(yy,unit[chosen],floor_diff[chosen])
    return on, yy, cap_diff[chosen].sum(axis=0), float(costs@(initial-val))


def polish(net, xx, yy, lam, mu, deadline, output, rng, master=None, seconds_bus=1.5, variants=1):
    n = net
    bits = np.uint32(1) << np.arange(n.H, dtype=np.uint32)
    bm = xx @ bits
    scores = [dict() for _ in range(n.G)]
    price = lam[:,n.bus].T
    cost_base = n.costs(xx,yy)-(yy*price).sum(axis=1)
    shifts = [0., -.25, -.65, -1.2, .25, .65, 1.2, -.03, .03]
    for v,delta in enumerate(shifts):
        if time.monotonic()+3. >= deadline:
            return xx,yy
        perturb = 0. if v==0 else rng.uniform(-.19,.19,lam.shape)
        if variants > 1 and v > 4:
            perturb += rng.uniform(-.4,.4,(n.H,1))
        testx, testy, _, _ = n.price(lam+delta+perturb,mu)
        mask = testx @ bits
        score = n.costs(testx,testy)-(testy*price).sum(axis=1)-cost_base
        change = np.flatnonzero(mask!=bm)
        for g in change:
            gg, mm = int(g), int(mask[g])
            scores[gg][mm] = min(scores[gg].get(mm, INF), float(score[g]))
    if master is not None and len(master.uid):
        rc = master.obj-((price[master.uid]-mu)*master.py+mu*master.pc).sum(axis=1)-cost_base[master.uid]
        valid = np.where((rc<25.) & (master.masks!=bm[master.uid]))[0]
        for col in valid:
            g, m = int(master.uid[col]), int(master.masks[col])
            scores[g][m] = min(scores[g].get(m,INF),float(rc[col]))
    xx, yy = xx.copy(), yy.copy()
    excess = n.cap(xx).sum(axis=0)-n.load.sum(axis=1)-n.req
    improved, gain = 0, 0.
    for bus in rng.permutation(n.B):
        available = deadline-time.monotonic()
        if available < 2.:
            break
        ids = np.flatnonzero(n.bus==bus)
        todo = []
        order = sorted([(min(scores[g].values()),i,g) for i,g in enumerate(ids) if scores[g]], key=lambda item:item[0])
        for _,i,g in order[:min(36, 24+6*variants)]:
            todo.extend((i,m) for m,_ in sorted(scores[g].items(),key=lambda item:item[1])[:8])
        if not len(todo):
            continue
        solution = polish_bus(n,ids,xx,yy,lam[:,bus],todo,np.minimum(0.,.01-excess),min(seconds_bus,available-1.))
        if solution is not None:
            xx[ids], yy[ids], dc, benefit = solution
            excess += dc
            improved += 1
            gain += benefit
            if improved % 20 == 0:
                net.export(xx,yy,output)
    log(f'Bus improvement: {improved} buses, {gain:,.3f} objective saved')
    net.export(xx,yy,output)
    return xx,yy


def main():
    instance, output = sys.argv[1:3]
    stop = START + max(1., SECONDS - 8.)
    with open(instance) as stream:
        meta = json.load(stream)
    with np.load(Path(instance).parent / meta['data_file'], allow_pickle=False) as dat:
        net = Network(dict(dat))
    xx, yy = net.fallback()
    net.export(xx, yy, output)
    if stop-time.monotonic() < 5.:
        return
    lam, mu = net.initial_prices()
    lam = reference_prices(net, lam, min(stop-20., time.monotonic()+80.))
    seed = np.random.default_rng(794216)
    state = None
    best_state = None
    best_dispatch = None
    calcs = 0
    if stop-time.monotonic() > 70.:
        xx1, yy1, _, _ = net.price(lam+.55, mu)
        xx1, yy1 = repair_capacity(net, xx1, yy1, lam, mu)
        candid = dispatch(net, xx1, yy1, lam, min(stop-25., time.monotonic()+65.), restricted=True)
        if candid is None:
            xx1, yy1, _, _ = net.price(lam+2.0, mu)
            xx1, yy1 = repair_capacity(net, xx1, yy1, lam, mu)
            candid = dispatch(net, xx1, yy1, lam, min(stop-20., time.monotonic()+45.), restricted=False)
        if candid is not None and net.export(xx1, candid[0], output):
            best_dispatch = xx1, candid[0], candid[1]
    if best_dispatch is not None and stop-time.monotonic() > 240.:
        bx, by, bp = best_dispatch
        bx, by = polish(net, bx, by, bp, mu, min(stop-170.,time.monotonic()+105.), output, seed, seconds_bus=.85)
        best_dispatch = bx, by, bp
    if best_dispatch is not None:
        bx, by, bp = best_dispatch
        if stop-time.monotonic() > 110.:
            improved_dispatch = dispatch(net,bx,by,bp,min(stop-82.,time.monotonic()+38.),restricted=False)
            if improved_dispatch is not None:
                by,bp = improved_dispatch
                net.export(bx,by,output)
                best_dispatch = bx,by,bp
        lam = bp
    else:
        bx,by = xx,yy
    m = Master(net, lam, mu)
    m.lp.setOptionValue('simplex_strategy', 4)
    basecost = net.costs(bx,by)
    m.add(net.units,bx,by,net.cap(bx),basecost)
    base_reduced = basecost-(lam[:,net.bus].T*by).sum(axis=1)
    for shift in [0., -.35, .35, -.9, .9, -1.7, 1.7]:
        if stop-time.monotonic() < 15.:
            break
        ap = lam + shift + .12*seed.standard_normal(lam.shape)
        xx1, yy1, cap, _ = net.price(ap, mu)
        cost = net.costs(xx1,yy1)
        rc = cost-(lam[:,net.bus].T*yy1).sum(axis=1)-base_reduced
        take = ((xx1 != bx).any(axis=1) | (abs(yy1-by).max(axis=1) > 1e-7)) & (rc < 46.)
        if best_dispatch is None:
            take |= xx1.any(axis=1)
        take = np.flatnonzero(take)
        m.add(take,xx1[take],yy1[take],cap[take],cost[take])
    master_end = min(stop-min(340.,max(85.,(stop-START)*.33)),time.monotonic()+1000.)
    if best_dispatch is None:
        master_end = min(stop-55.,time.monotonic()+650.)
    last_recovery = -INF
    for it in range(200):
        ct = time.monotonic()
        deadline = min(master_end, ct+(78. if it == 0 else 55.))
        if ct > deadline:
            break
        status = m.solve(deadline)
        if status is None:
            break
        lnew, munew, gamm, weights, aa = status
        exact = float(m.obj @ weights)
        amid = aa[:net.energy_rows]-aa[net.energy_rows:2*net.energy_rows]
        mismatch = abs(amid).sum() + aa[-net.H:].sum()
        obj_corr = exact + (amid * lnew.ravel()).sum() + (aa[-net.H:]*munew).sum()
        log(f'Master {it}: profiles {len(weights):,}, outages {len(m.seen):,}, physical cost {exact:,.1f}, corrected {obj_corr:,.1f}, slack {mismatch:,.1f}, reserve price {munew.max():.3f}')
        state = (weights, lnew, munew)
        working = time.monotonic()
        should_recover = ((it == 1) or (it in (4, 9, 17, 30, 45, 65, 90, 125)) or (it >= 7 and working - last_recovery > 280.))
        if should_recover and (it >= 1) and working < stop-16.:
            rec_stop = min(stop-1., working + min(140., max(15., (stop-working)*.20)))
            xx1, yy1, nf = round_master(m, weights, lnew, munew, seed, calcs)
            xx1, yy1 = repair_capacity(net, xx1, yy1, lnew, munew)
            log(f'Recover {it}: {nf} fractional commitments, {xx1.sum():,} operating hours')
            primal = dispatch(net, xx1, yy1, lnew, rec_stop, restricted=True)
            if primal is None and rec_stop-time.monotonic() > 12.:
                primal = dispatch(net, xx1, yy1, lnew, rec_stop, restricted=False)
            if primal is not None and net.export(xx1, primal[0], output):
                best_dispatch = xx1, primal[0], primal[1]
            last_recovery = time.monotonic()
            calcs += 1
        if time.monotonic() > deadline-3.:
            break
        # The reduced costs of feasible profiles control the restricted master;
        # the no-ramp oracle is also a bound even when its selected output is repaired.
        cnt, rc_sum, relax = m.add_price(lnew, munew, gamm, tol=(.08 if it < 10 else .012 if it < 36 else .003))
        log(f'Pricing {it}: +{cnt:,}, repaired rc {rc_sum:,.1f}, relaxed rc {relax:,.1f}')
        if cnt < 2 and mismatch < .1:
            state = None
            master_snapshot = m.solve(min(stop-12., time.monotonic()+40.))
            if master_snapshot is not None:
                li, mui, _, ww, _ = master_snapshot
                state = ww, li, mui
            break
        if len(m.uid) > 115000 and it % 4 == 3:
            m.prune(np.r_[weights, np.zeros(len(m.uid)-len(weights))], gamm, lnew, munew, limit=(18. if it < 30 else 5.))
        radius = 2.5 if it < 8 else 1.1 if it < 22 else .5 if it < 45 else .27
        if cnt < 40 and mismatch > .1:
            radius *= 2.
        m.setbox(lnew, radius, max(6., min(25., munew.max()+3.)))
    remaining = stop-time.monotonic()
    if remaining > 10.:
        snapshot = m.solve(min(stop-25., time.monotonic()+min(30., remaining*.10))) if state is not None else None
        if snapshot is not None:
            lnew, munew, _, weights, _ = snapshot
            state = weights, lnew, munew
        elif state is not None and len(state[0]) != len(m.uid):
            state = None
        if state is not None:
            weights, lnew, munew = state
            for attempt in range(3):
                remaining = stop-time.monotonic()
                if remaining < 12.:
                    break
                dd = min(stop-20., time.monotonic()+max(12., min(65., remaining*.23)))
                xx1, yy1, nf = round_master(m, weights, lnew, munew, seed, calcs+attempt)
                xx1, yy1 = repair_capacity(net, xx1, yy1, lnew, munew)
                log('Final recovery', attempt, 'fractional units', nf)
                primal = dispatch(net, xx1, yy1, lnew, dd, restricted=(attempt != 2))
                if primal is not None and net.export(xx1, primal[0], output):
                    best_dispatch = xx1, primal[0], primal[1]
    if best_dispatch is not None and stop-time.monotonic() > 35.:
        x,y,p = best_dispatch
        for v in range(9):
            if stop-time.monotonic() < 29.:
                break
            previous = net.last_cost
            x,y = polish(net, x,y,p,mu,min(stop-21.,time.monotonic()+185.),output,seed,master=m,seconds_bus=1.6 if v<3 else 1.,variants=v+1)
            if stop-time.monotonic() > 22.:
                primal = dispatch(net,x,y,p,min(stop-9.,time.monotonic()+45.),restricted=False)
                if primal is not None:
                    y,p = primal
                    net.export(x,y,output)
            if v>=3 and previous-net.last_cost < 12.:
                break
        best_dispatch = x,y,p
    if best_dispatch is not None and stop-time.monotonic() > 10.:
        x, y, p = best_dispatch
        primal = dispatch(net, x, y, p, stop-.75, restricted=False)
        if primal is not None:
            net.export(x, primal[0], output)
    log('Best feasible cost:', net.last_cost)


if __name__ == '__main__':
    main()
