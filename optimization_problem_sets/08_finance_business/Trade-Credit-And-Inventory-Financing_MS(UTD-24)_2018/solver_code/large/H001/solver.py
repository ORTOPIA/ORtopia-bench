#!/usr/bin/env python3
"""Market response optimization and shared-resource allocation."""
import base64
import io
import json
import os
from pathlib import Path
import sys
import time

for var in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[var] = '1'

import numpy as np
from scipy.optimize import minimize
from scipy.linalg import solve
from scipy.special import expit
from scipy.sparse import coo_matrix


def quantity(k, a, b, d):
    t = b + d
    e = (k + .5*a*b*b)/(1-a*b)
    shaped = (1-t)*(t+e)
    return 2*shaped/(1+np.sqrt(np.maximum(0, 1-4*shaped)))


def external(k, a, loss, cost, multiplier, b, d):
    """Optimize convex lower-order sheets in two nonnegative finance thresholds."""
    b, d = b.copy(), d.copy()
    active = np.arange(len(b))
    for iteration in range(48):
        idx = active
        if idx.size == 0:
            break
        ki, ai, li, ci, mi = k[idx], a[idx], loss[idx], cost[idx], multiplier[idx]
        bi, di = b[idx], d[idx]
        ti = bi+di
        v = 1-ti
        m = 1-ai*bi
        e = (ki+.5*ai*bi*bi)/m
        ep = ai*(ki+bi-.5*ai*bi*bi)/(m*m)
        epp = ai*(1+2*ai*ki)/(m*m*m)
        y = np.sqrt(np.maximum(1e-18, 1-4*v*(ti+e)))
        g = 1-2*ti-e
        qb = (g+v*ep)/y
        qd = g/y
        gb = v-(ai-1)*bi-ci*qb
        gd = v-li*di-mi-ci*qd
        hb = ai+ci*(2*qb*qb-2-2*ep+v*epp)/y
        hd = 1+li+ci*(2*qd*qd-2)/y
        hbd = 1+ci*(2*qb*qd-2-ep)/y
        grad_tol = 2e-10
        working = ((np.abs(gb)>grad_tol)&((bi>0)|(gb>0))) | ((np.abs(gd)>grad_tol)&((di>0)|(gd>0)))
        if not np.any(working):
            break
        if not np.all(working):
            idx, ki, ai, li, ci, mi, bi, di, ti, v, e, y, gb, gd, hb, hd, hbd = (
                ar[working] for ar in (idx, ki, ai, li, ci, mi, bi, di, ti, v, e, y, gb, gd, hb, hd, hbd))
        det = hb*hd-hbd*hbd
        sb = (hd*gb-hbd*gd)/det
        sd = (hb*gd-hbd*gb)/det
        outside = (sb < -bi)|(sd < -di)
        if np.any(outside):
            bo, do = bi[outside], di[outside]
            gbo, gdo, hbo, hdo, ho = (ar[outside] for ar in (gb, gd, hb, hd, hbd))
            cand_d = np.maximum(-do,(gdo+ho*bo)/hdo)
            cand_b = np.maximum(-bo,(gbo+ho*do)/hbo)
            val1 = -gbo*bo+gdo*cand_d-.5*(hbo*bo*bo-2*ho*bo*cand_d+hdo*cand_d*cand_d)
            val2 = -gdo*do+gbo*cand_b-.5*(hdo*do*do-2*ho*do*cand_b+hbo*cand_b*cand_b)
            sb[outside] = np.where(val1>=val2,-bo,cand_b)
            sd[outside] = np.where(val1>=val2,cand_d,-do)
        move = (np.abs(sb)+np.abs(sd))>2e-13
        idx, ki, ai, li, ci, mi, bi, di, ti, v, e, y, gb, gd, sb, sd = (
            ar[move] for ar in (idx, ki, ai, li, ci, mi, bi, di, ti, v, e, y, gb, gd, sb, sd))
        active = idx
        if not idx.size:
            break
        initial_val = ti-.5*(ti*ti+(ai-1)*bi*bi+li*di*di)-ci*(2*v*(ti+e)/(1+y))-mi*di
        gain = gb*sb+gd*sd
        step = 1.
        for backtrack in range(35):
            bn, dn = np.maximum(0,bi+step*sb), np.maximum(0,di+step*sd)
            tn = bn+dn
            mn = 1-ai*bn
            en = (ki+.5*ai*bn*bn)/np.maximum(1e-12,mn)
            shaped = (1-tn)*(tn+en)
            yn = np.sqrt(np.maximum(0,1-4*shaped))
            next_val = tn-.5*(tn*tn+(ai-1)*bn*bn+li*dn*dn)-ci*(2*shaped/(1+yn))-mi*dn
            good = (tn<.5)&(mn>0)&(shaped<.25)&(next_val>=initial_val+1e-4*step*gain-2e-16)
            b[idx[good]], d[idx[good]] = bn[good], dn[good]
            if np.all(good):
                break
            bad = ~good
            idx, ki, ai, li, ci, mi, bi, di, sb, sd, initial_val, gain = (
                ar[bad] for ar in (idx, ki, ai, li, ci, mi, bi, di, sb, sd, initial_val, gain))
            step *= .5
    q = quantity(k, a, b, d)
    p = k+b+d-.5*((b+d)**2+(a-1)*b*b+loss*d*d)
    return q, p, b, d


class TimeLimit(Exception):
    pass


class Instance:
    def __init__(self, path, deadline):
        with path.open() as fp:
            info = json.load(fp)
        with np.load(path.parent/info['data_file'], allow_pickle=False) as data:
            self.u, self.c, k, ab, self.loss, self.w, self.l, self.stock, self.line = (
                data[name] for name in ('U','c','K','alpha_b','alpha_t','warehouse','portfolio','stocks','lines'))
        self.k = k/self.u
        self.a = 1+ab
        self.q0 = np.minimum(.5, 2*self.k/(1+np.sqrt(np.maximum(0,1-4*self.k))))
        self.qmax = np.minimum(self.q0, 1-self.c)
        self.eligible = (self.k<.25) & (self.q0<1-self.c)
        self.eligible_idx = np.flatnonzero(self.eligible)
        self.nw = len(self.stock)
        self.np = len(self.line)
        self.cap = np.r_[self.stock,self.line]
        self.target = np.maximum(0,self.cap-8e-11)
        self.scale = np.sqrt(np.maximum(1,np.r_[.43*self.sw(np.ones(len(self.u))), .20*self.sl(np.ones(len(self.u)))]))
        self.deadline = deadline
        self.b = np.zeros(len(self.u))
        self.d = np.zeros(len(self.u))
        self.best = -np.inf
        self.it = 0
        self.upper = np.inf

    def sw(self, q):
        return np.bincount(self.w, self.u*q, minlength=self.nw)

    def sl(self, d):
        return np.bincount(self.l, self.u*d, minlength=self.np)

    def evaluate(self, x, curvature=False, tau=None, fixed=None):
        """Maximize each market's Lagrangian, then aggregate resource use."""
        if time.monotonic() >= self.deadline:
            raise TimeLimit
        price = x/self.scale
        lam, mu = price[:self.nw], price[self.nw:]
        eff = self.c+lam[self.w]
        free_q = .5*(1-eff)
        cash_q = np.clip(free_q, 0, self.qmax)
        idx = self.eligible_idx
        ki, ai, li, ci, ui, wi, pi = (ar[idx] for ar in (
            self.k,self.a,self.loss,eff,self.u,self.w,self.l))
        mi = mu[pi]
        ext_q, receipts, bi, di = external(ki,ai,li,ci,mi,self.b[idx],self.d[idx])
        self.b[idx], self.d[idx] = bi, di
        val = cash_q*(1-eff-cash_q)
        delta = receipts-ci*ext_q-mi*di-val[idx]
        chosen = delta>=0 if fixed is None else np.where(fixed < 0, delta >= 0, fixed > 0)
        if tau is None:
            weight = chosen
            value = np.dot(self.u,val)+np.dot(ui[chosen],delta[chosen])
        else:
            weight = expit(delta/tau)
            value = np.dot(self.u,val)+np.dot(ui,tau*np.logaddexp(0,delta/tau))
        q = cash_q.copy()
        q[idx] += weight*(ext_q-cash_q[idx])
        usage = np.r_[self.sw(q),np.bincount(pi,ui*weight*di,minlength=self.np)]
        grad = (self.target-usage)/self.scale
        primal = cash_q, ext_q[chosen], bi[chosen], di[chosen], idx[chosen]
        self.it += 1
        if not curvature:
            return float(value+np.dot(price,self.target)), grad, primal, chosen

        ti = bi+di
        v = 1-ti
        m = 1-ai*bi
        e = (ki+.5*ai*bi*bi)/m
        ep = ai*(ki+bi-.5*ai*bi*bi)/(m*m)
        epp = ai*(1+2*ai*ki)/(m*m*m)
        y = np.sqrt(1-4*v*(ti+e))
        g = 1-2*ti-e
        qb, qd = (g+v*ep)/y, g/y
        hb = ai+ci*(2*qb*qb-2-2*ep+v*epp)/y
        hd = 1+li+ci*(2*qd*qd-2)/y
        cross = 1+ci*(2*qb*qd-2-ep)/y
        gb = v-(ai-1)*bi-ci*qb
        gd = v-li*di-mi-ci*qd
        bm, dm = bi>0, di>0
        gb = np.where(bm,gb,np.maximum(gb,0))
        gd = np.where(dm,gd,np.maximum(gd,0))
        modulus = np.minimum(ai-1,li)
        correction = np.minimum(.5*(np.abs(gb)+np.abs(gd)),
                                .5*(gb*gb+gd*gd)/np.maximum(modulus,1e-250))
        ext_upper = ui*(delta+correction)
        total_base = np.dot(self.u,val)+np.dot(price,self.cap)+2e-10
        global_upper = total_base+np.maximum(0,ext_upper).sum()
        if fixed is None:
            restricted_upper = global_upper
        else:
            restricted_upper = total_base + ext_upper[fixed > 0].sum()
            restricted_upper += np.maximum(0, ext_upper[fixed < 0]).sum()
        self.upper = min(self.upper, float(global_upper))
        self.branch_bounds = float(global_upper), ext_upper, float(restricted_upper)

        along = np.zeros_like(bi)
        mixed = np.zeros_like(bi)
        credit = np.zeros_like(bi)
        both, bank, trade = bm&dm, bm&~dm, dm&~bm
        along[bank] = qb[bank]**2/hb[bank]
        credit[trade] = 1/hd[trade]
        mixed[trade] = qd[trade]*credit[trade]
        along[trade] = qd[trade]*mixed[trade]
        det = (hb*hd-cross*cross)[both]
        along[both] = (hd*qb**2-2*cross*qb*qd+hb*qd**2)[both]/det
        mixed[both] = (hb*qd-cross*qb)[both]/det
        credit[both] = hb[both]/det
        uncapped = (free_q>0)&(free_q<self.qmax)
        uncapped[idx[chosen]] = False
        diagonal = np.r_[self.sw(.5*uncapped)+np.bincount(wi,ui*chosen*along,minlength=self.nw),
                         np.bincount(pi,ui*chosen*credit,minlength=self.np)]/self.scale**2
        credit_idx = pi+self.nw
        mixed *= chosen*ui/(self.scale[wi]*self.scale[credit_idx])
        hessian = coo_matrix((np.r_[mixed,mixed],(np.r_[wi,credit_idx],np.r_[credit_idx,wi])),
                             shape=(len(x),len(x))).toarray()
        hessian.flat[::len(x)+1] = diagonal
        return float(value+np.dot(price,self.target)), grad, primal, hessian

    def search(self, x, tau=None, fixed=None):
        def evaluate(x):
            value, grad, _, _ = self.evaluate(x,tau=tau,fixed=fixed)
            return value, grad
        result = minimize(evaluate, x, jac=True, method='L-BFGS-B', bounds=[(0,None)]*len(x),
                          options={'maxiter':100,'maxls':30,'ftol':2.3e-16,'gtol':1e-9,'maxcor':20})
        print('dual solve:',tau,result.nit,'iterations',flush=True)
        return result.x

    def polish(self, path, x, fixed, maxiter=12):
        value, grad, primal, hessian = self.evaluate(x, curvature=True, fixed=fixed)
        upper = self.branch_bounds[2]
        for iteration in range(maxiter):
            free = (x>0)|(grad<0)
            error = np.max(np.abs(grad[free])*self.scale[free], initial=0)
            if error <= 2e-10 or upper <= self.best:
                break
            reduced = hessian[np.ix_(free,free)]
            reduced.flat[::len(reduced)+1] += 1e-10
            direction = np.zeros_like(x)
            direction[free] = solve(reduced, -grad[free], assume_a='pos', check_finite=False)
            old_error = np.linalg.norm(np.where(x>0,grad,np.minimum(0,grad)))
            for exponent in range(12):
                candidate = np.maximum(0,x+direction*(.5**exponent))
                new_value, new_grad, new_primal, new_hessian = self.evaluate(candidate,curvature=True,fixed=fixed)
                upper = min(upper, self.branch_bounds[2])
                new_error = np.linalg.norm(np.where(candidate>0,new_grad,np.minimum(0,new_grad)))
                if new_value < value-1e-10 or (new_value <= value+1e-10 and new_error < old_error):
                    x, value, grad, primal, hessian = candidate, new_value, new_grad, new_primal, new_hessian
                    break
            else:
                break
        self.save(path,*self.recover(*primal))
        return x, upper

    def switch_branches(self, path, x, original):
        """Screen regime switches with a quadratic model of the reoptimized dual."""
        idx = self.eligible_idx
        fixed = original.astype(np.int8)
        fixed[self.b[idx]+self.d[idx] <= 1e-9] = -1
        for _ in range(16):
            _, grad, _, hessian = self.evaluate(x, curvature=True, fixed=fixed)
            upper, gains, _ = self.branch_bounds
            gap = max(0., upper-self.best)
            if gap < 3e-9:
                break
            candidates = np.flatnonzero((np.abs(gains) <= gap+2e-9) & (fixed >= 0))
            if not len(candidates):
                break
            ids = idx[candidates]
            free = (x>0)|(grad<0)
            reduced = hessian[np.ix_(free,free)]
            reduced.flat[::len(reduced)+1] += 1e-10
            inv = np.zeros_like(hessian)
            inv[np.ix_(free,free)] = solve(reduced, np.eye(free.sum()), assume_a='pos', check_finite=False)
            c_eff = self.c[ids] + (x/self.scale)[self.w[ids]]
            cash = np.clip(.5*(1-c_eff), 0, self.qmax[ids])
            ext = quantity(self.k[ids], self.a[ids], self.b[ids], self.d[ids])
            warehouses = self.w[ids]
            portfolios = self.nw+self.l[ids]
            direction = 1-2*fixed[candidates]
            dq = direction*self.u[ids]*(ext-cash)/self.scale[warehouses]
            dd = direction*self.u[ids]*self.d[ids]/self.scale[portfolios]
            penalty = .5*(dq*dq*inv[warehouses,warehouses]+dd*dd*inv[portfolios,portfolios]
                           +2*dq*dd*inv[warehouses,portfolios])
            single = direction*gains[candidates]-penalty
            neighbor = [(float(single[j]), (int(j),)) for j in np.argsort(single)[-8:]]
            best_single = np.argsort(single)[-min(len(single),128):]
            for j in best_single:
                cross = dq[j]*dq*inv[warehouses[j],warehouses]+dd[j]*dd*inv[portfolios[j],portfolios]
                cross += dq[j]*dd*inv[warehouses[j],portfolios]+dd[j]*dq*inv[portfolios[j],warehouses]
                pair = single[j]+single-cross
                pair[j] = -np.inf
                if len(pair)>1:
                    partner = int(np.argmax(pair))
                    neighbor.append((float(pair[partner]),tuple(sorted((int(j),partner)))))
            group = tuple(int(j) for j in np.flatnonzero(direction*gains[candidates] > 1e-9))
            if group:
                signal = np.bincount(warehouses[list(group)],dq[list(group)],minlength=len(x))
                signal += np.bincount(portfolios[list(group)],dd[list(group)],minlength=len(x))
                total_gain = np.dot(direction[list(group)],gains[candidates[list(group)]])
                neighbor.append((float(total_gain-.5*signal@inv@signal),group))
            print('branch candidates',len(candidates),'best modeled gain',max(neighbor)[0],flush=True)
            tried = set()
            before = self.best
            for estimate, changes in sorted(neighbor,reverse=True):
                if changes in tried:
                    continue
                if estimate < -1e-8 and tried:
                    break
                tried.add(changes)
                trial = fixed.copy()
                switched = candidates[list(changes)]
                trial[switched] = 1-trial[switched]
                new_x, _ = self.polish(path, x, trial)
                if self.best > before+5e-10:
                    x, fixed = new_x, trial
                    break
                if len(tried) >= 8:
                    break
            else:
                break
            if self.best <= before+5e-10:
                break
        print('dual bound estimate',format(self.upper,'.12f'),'absolute gap estimate',self.upper-self.best,flush=True)

    def recover(self, cash_q, ext_q, ext_b, ext_d, idx):
        q = cash_q.copy()
        b, d = np.zeros_like(q),np.zeros_like(q)
        q[idx], b[idx], d[idx] = ext_q, ext_b, ext_d
        mask = b+d>1e-12
        q[~mask] = np.minimum(q[~mask],self.qmax[~mask])
        effective_d = d.copy()
        effective_d[~mask] = 0
        line_scale = np.minimum(1,np.maximum(0,self.line-5e-11)/np.maximum(1e-100,self.sl(effective_d)))
        d[mask] *= line_scale[self.l[mask]]
        b[~mask] = 0
        d[~mask] = 0
        ar = self.a[mask]
        kr = self.k[mask]
        q[mask] = quantity(kr,ar,b[mask],d[mask])
        target = np.maximum(0,self.stock-5e-11)
        over = np.maximum(0,self.sw(q)-target)
        cashq = np.where(mask,0,q)
        have = self.sw(cashq)
        q[~mask] *= np.maximum(0,1-over/np.maximum(1e-100,have))[self.w[~mask]]
        if np.any(self.sw(q)>target+1e-10):
            base = q.copy()
            base[mask] = self.q0[mask]
            lower, upper = np.zeros(self.nw), np.ones(self.nw)
            need = self.sw(q)>target
            lower[~need] = 1
            for _ in range(42):
                mid = (lower+upper)/2
                frac = mid[self.w[mask]]
                q[mask] = quantity(kr,ar,b[mask]*frac,d[mask]*frac)
                fits = (self.sw(q)<=target)|(~need)
                lower = np.where(fits,mid,lower)
                upper = np.where(fits,upper,mid)
            b[mask] *= lower[self.w[mask]]
            d[mask] *= lower[self.w[mask]]
            q[mask] = quantity(kr,ar,b[mask],d[mask])
            last = self.sw(q)>target+1e-10
            if np.any(last):
                use = last[self.w]
                b[use],d[use] = 0,0
                q[use] = base[use]*np.minimum(1,target/np.maximum(1e-100,self.sw(base)))[self.w[use]]
        cash = b+d<=1e-12
        d[d<=1e-14] = 0
        b[cash],d[cash] = 0,0
        q[cash] = np.minimum(q[cash], self.qmax[cash])
        transition = cash & (self.k<=.25)
        q[transition] = np.minimum(q[transition],np.maximum(0,self.q0[transition]-2e-15))
        bank = (d==0)&(~cash)
        trade = ~(cash|bank)
        wc = 1-q
        wt = np.ones_like(q)
        t = b+d
        m = 1-self.a*b
        wt[trade] = ((1-q)/(1-t))[trade]
        wc[bank] = ((1-q)/(1-t)*m)[bank]
        wc[trade] = wt[trade]*m[trade]
        qc = q.copy()
        qt = np.zeros_like(q)
        qt[trade] = d[trade]/wt[trade]
        qc[trade] -= qt[trade]
        assert np.min(wc-self.c)>-1e-9 and min(np.min(wt-wc),np.min(1-wt))>=-1e-12
        assert np.max(self.sw(q)-self.stock)<=1e-9 and np.max(self.sl(t-b)-self.line)<=1e-9
        obj = np.sum(self.u*(wc*qc-self.c*q + (t-b)*(1-t)+.5*(1-self.loss)*(t-b)**2))
        return float(obj), dict(wc=wc,wt=wt,q=q,qc=qc,qt=qt,b=b,t=t,cash=cash,bank=bank,trade=trade)

    def save(self, path, obj, arrays):
        if obj <= self.best:
            return
        stream = io.BytesIO()
        np.savez_compressed(stream, **arrays)
        packed = base64.b64encode(stream.getvalue()).decode('ascii')
        temporary = path.with_name(path.name+'.tmp')
        with temporary.open('w') as fp:
            json.dump(dict(objective=obj,npz_base64=packed),fp,separators=(',',':'))
        temporary.replace(path)
        self.best = obj
        print('incumbent',format(obj,'.12f'),'dual bound estimate',format(self.upper,'.12f'),flush=True)

    def run(self, path):
        zeros = np.zeros(0)
        empty = np.zeros(0,dtype=int)
        q = np.clip(.5*(1-self.c),0,self.qmax)
        self.save(path,*self.recover(q,zeros,zeros,zeros,empty))
        init = np.r_[np.full(self.nw,.20),np.full(self.np,.04)]*self.scale
        x = init
        for tau in (2e-4,1.2e-5,3e-7):
            x = self.search(x,tau=tau)
            _, _, primal, fixed = self.evaluate(x)
            self.save(path,*self.recover(*primal))
        x, _ = self.polish(path,self.search(x,fixed=fixed),fixed)
        self.switch_branches(path,x,fixed)


def main():
    start = time.monotonic()
    seconds = int(os.environ.get('ORTOPIA_SECONDS_LEFT','3600'))
    stopper = start+max(.15,seconds-5)
    problem = Instance(Path(sys.argv[1]),stopper)
    try:
        problem.run(Path(sys.argv[2]))
    except TimeLimit:
        print('Time limit reached; keeping incumbent', problem.best, flush=True)


if __name__ == '__main__':
    main()
