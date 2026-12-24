import os
import sys
import time
import json
import hashlib
import warnings
from collections import defaultdict
from fractions import Fraction
from types import SimpleNamespace

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '2'
os.environ['MKL_NUM_THREADS'] = '1'
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix, diags, hstack, vstack
try:
    from scipy.optimize._highspy import _core as highs
except ImportError:
    highs = None

warnings.filterwarnings('ignore', category=OptimizeWarning)
MARGIN = 3e-6
SEP = 0.00002
TINY = 0.0000001
SCALE = 10**10


def frac(value):
    return Fraction(str(value))


def fixed(units):
    whole, decimal = divmod(int(units), SCALE)
    if not decimal:
        return str(whole)
    return f'{whole}.{decimal:010d}'.rstrip('0')


def floor_units(value):
    return value.numerator * SCALE // value.denominator


class Matrix:
    def __init__(self):
        self.rr, self.cc, self.vv, self.rhs = [], [], [], []

    def add(self, rhs, *terms):
        rhs = np.atleast_1d(rhs)
        size = len(rhs)
        if not size:
            return
        ids = len(self.rhs) + np.arange(size, dtype=np.int32)
        self.rhs.extend(rhs)
        for cols, vals in terms:
            vals = np.broadcast_to(vals, (size,))
            self.rr.append(ids)
            self.cc.append(np.broadcast_to(cols, (size,)))
            self.vv.append(vals)

    def make(self, cols):
        mat = coo_matrix((np.concatenate(self.vv), (np.concatenate(self.rr), np.concatenate(self.cc))),
                         shape=(len(self.rhs), cols)).tocsc()
        mat.eliminate_zeros()
        return mat, np.asarray(self.rhs)


class Search:
    def __init__(self, raw, path, deadline):
        self.data = json.loads(raw)
        self.digest = hashlib.sha256(raw).hexdigest()
        self.path = path
        self.deadline = deadline
        self.rng = np.random.default_rng(68329)
        self.rows = self.data['rows']
        self.n = len(self.rows)
        self.ii = np.arange(self.n, dtype=np.int32)
        self.p, self.c, self.v, self.b = [np.array([float(frac(row[key])) for row in self.rows])
                                           for key in ('p', 'c', 'volume', 'reference_rebate')]
        self.K = float(frac(self.data['forecast_cost']))
        self.M = np.array([max(dom for dom, _ in row['H'] + row['L']) for row in self.rows])
        self.knots = np.arange(self.M.max()+1, dtype=float)
        masses = []
        curves = []
        for signal in ('H', 'L'):
            mass = np.zeros(self.n, dtype=np.int64)
            curve = np.zeros((self.n, len(self.knots)))
            for idx, row in enumerate(self.rows):
                for dom, cnt in row[signal]:
                    mass[idx] += cnt
                    curve[idx] += cnt*np.minimum(self.knots, dom)
            curves.append(curve/mass[:, None])
            masses.append(mass)
        self.hs, self.ls = curves
        self.lam = masses[0]/(masses[0]+masses[1])
        self.low = 1-self.lam
        self.ns = self.lam[:, None]*self.hs + self.low[:, None]*self.ls
        self.ds = self.hs-self.ls
        self.req = self.K/(self.lam*self.low)
        self.rent_offset = self.K/self.low
        self.groups = {}
        for field in ('site', 'sku'):
            groups = defaultdict(list)
            for idx, row in enumerate(self.rows):
                groups[row[field]].append(idx)
            self.groups[field] = [np.array(group, dtype=np.int32) for group in groups.values() if len(group)>1]
        self.terms = {key: float(frac(value)) for key, value in self.data['pooled_terms'].items()}
        self.budget = self.terms['payout_factor']*np.dot(self.v, self.b)
        self.cap = self.budget - max(0.002, 1e-8*self.budget)
        self.qmat, self.qrhs = self.network('site', 'quantity_gap', self.v, 'inventory_floor', 'inventory_cap')
        self.bmat, self.brhs = self.network('sku', 'rebate_gap', self.v*self.b, 'min_rebate', 'max_rebate')
        self.best = -np.inf
        self.best_state = None
        self.last_price = 0.
        self.qty_price = np.zeros(self.n)

    def network(self, group_field, gap_field, weights, min_key, max_key):
        block = Matrix()
        left, right = np.array(self.data['edges'], dtype=np.int32).T
        gap = float(frac(self.data[gap_field]))-MARGIN
        block.add(np.full(len(left), gap), (left, 1), (right, -1))
        block.add(np.full(len(left), gap), (left, -1), (right, 1))
        for ids in self.groups[group_field]:
            weight = weights[ids]/sum(weights[ids])
            block.add(self.terms[max_key]-MARGIN, *(([idx], [val]) for idx, val in zip(ids, weight)))
            block.add(-self.terms[min_key]-MARGIN, *(([idx], [-val]) for idx, val in zip(ids, weight)))
        return block.make(self.n)

    def sales(self, curves, quantity):
        idx = np.minimum(np.maximum(quantity, 0.).astype(np.int32), curves.shape[1]-2)
        rows = self.ii.reshape((-1,)+(1,)*(quantity.ndim-1))
        return curves[rows, idx]+(quantity-idx)*(curves[rows, idx+1]-curves[rows, idx])

    def price_terms(self, state):
        mode, qh, ql, rebate, low_share = state
        share_h = np.where(mode, self.lam, 1.)
        rh = self.b*(rebate-low_share)/share_h
        rl = self.b*low_share/self.low
        return share_h, rh, rl

    def score(self, state):
        mode, qh, ql, rebate, low_share = state
        sn = self.sales(self.ns, qh)
        sh, sl = self.sales(self.hs, qh), self.sales(self.ls, ql)
        dh, dl = self.sales(self.ds, qh), self.sales(self.ds, ql)
        share_h, rh, rl = self.price_terms(state)
        paid = np.where(mode, self.b*((rebate-low_share)*sh+low_share*sl), self.b*rebate*sn)
        rent = np.maximum(0, self.lam*(self.p+rh)*dh-self.rent_offset)
        nprofit = self.p*sn-self.c*qh-rent
        fprofit = self.lam*(self.p*sh-self.c*qh)+self.low*(self.p*sl-self.c*ql)-self.K-self.lam*(self.p+rl)*dl
        return np.where(mode, fprofit, nprofit), paid, (self.p+rh)*dh-(self.p+rl)*dl

    def check_and_write(self, state, label):
        profit, paid, sep = self.score(state)
        if os.environ.get('SOLVER_TRACE'):
            print(f'{label} candidate: {profit.sum():.8f} {paid.sum():.6f}',file=sys.stderr,flush=True)
        if not np.isfinite(profit.sum()) or profit.sum() <= self.best + 1e-6:
            return
        mode, qh, ql, rebate, low_share = state
        share_h, rh, rl = self.price_terms(state)
        qty = (share_h*qh+np.where(mode, self.low*ql, 0.))/self.v
        if (np.max(self.qmat@qty-self.qrhs)>MARGIN/2 or np.max(self.bmat@rebate-self.brhs)>MARGIN/2
                or paid.sum()>self.budget-1e-6 or np.any(sep[mode]<self.req[mode]+1e-8)):
            return
        actual = []
        total_paid, objective = Fraction(), Fraction()
        quantities, rebates, volumes, references = [], [], [], []
        kval = frac(self.data['forecast_cost'])
        scale = SCALE
        for idx, row in enumerate(self.rows):
            n_hi = sum(cnt for _, cnt in row['H'])
            n_lo = sum(cnt for _, cnt in row['L'])
            lam = Fraction(n_hi, n_hi+n_lo)
            price, cost = frac(row['p']), frac(row['c'])
            h_units = min(int(self.M[idx])*scale, max(0, round(float(qh[idx])*scale)))
            l_units = max(0, round(float(ql[idx])*scale))
            rh_units = max(0, round(float(rh[idx])*scale)) if h_units else 0
            rl_units = max(0, round(float(rl[idx])*scale)) if l_units else 0
            hqty, lqty, hreb, lreb = [Fraction(num, scale) for num in (h_units,l_units,rh_units,rl_units)]
            def expected(signal, units, mass):
                return Fraction(sum(cnt*min(units, dom*scale) for dom,cnt in row[signal]), mass*scale)
            sh = expected('H', h_units, n_hi)
            sl_alt = expected('L', h_units, n_lo)
            gh, gl_alt = (price+hreb)*sh, (price+hreb)*sl_alt
            if mode[idx]:
                if not hqty > lqty:
                    return
                sl = expected('L', l_units, n_lo)
                sh_alt = expected('H', l_units, n_hi)
                gl, gh_alt = (price+lreb)*sl, (price+lreb)*sh_alt
                ltrans = floor_units(gl)
                utl = gl-Fraction(ltrans,scale)
                htrans = floor_units(gh-utl-(gh_alt-gl)-kval/lam)
                uth = gh-Fraction(htrans,scale)
                net = lam*uth+(1-lam)*utl-kval
                if htrans < 0 or net < 0 or uth < 0 or utl < 0:
                    return
                if uth < gh_alt-Fraction(ltrans,scale) or utl < gl_alt-Fraction(htrans,scale):
                    return
                if net < lam*gh+(1-lam)*gl_alt-Fraction(htrans,scale):
                    return
                if net < lam*gh_alt+(1-lam)*gl-Fraction(ltrans,scale):
                    return
                quantity = lam*hqty+(1-lam)*lqty
                reb = lam*hreb+(1-lam)*lreb
                pay = lam*hreb*sh+(1-lam)*lreb*sl
                trans = Fraction(lam*htrans+(1-lam)*ltrans,scale)
                actual.append(['F', *map(fixed, (h_units,rh_units,htrans,l_units,rl_units,ltrans))])
            else:
                sn = lam*sh+(1-lam)*sl_alt
                transfer = floor_units(min((price+hreb)*sn, gl_alt+kval/(1-lam)))
                quantity, reb, pay = hqty, hreb, hreb*sn
                trans = Fraction(transfer,scale)
                utility = (price+hreb)*sn-trans
                if utility < max(Fraction(), lam*max(gh-trans,0)+(1-lam)*max(gl_alt-trans,0)-kval):
                    return
                actual.append(['N', *map(fixed,(h_units,rh_units,transfer))])
            total_paid += pay
            objective += trans-cost*quantity-pay
            quantities.append(quantity)
            rebates.append(reb)
            volumes.append(frac(row['volume']))
            references.append(frac(row['reference_rebate']))
        ratios_q = [qty/vol for qty,vol in zip(quantities,volumes)]
        ratios_r = [reb/ref for reb,ref in zip(rebates,references)]
        qgap, rgap = frac(self.data['quantity_gap']), frac(self.data['rebate_gap'])
        for idx, other in self.data['edges']:
            if abs(ratios_q[idx]-ratios_q[other])>qgap or abs(ratios_r[idx]-ratios_r[other])>rgap:
                return
        terms = self.data['pooled_terms']
        for field, vals, weights, target, bound_lo, bound_hi in (
                ('site', quantities, [Fraction(1)]*self.n, volumes, 'inventory_floor', 'inventory_cap'),
                ('sku', rebates, volumes, references, 'min_rebate', 'max_rebate')):
            lower, upper = frac(terms[bound_lo]), frac(terms[bound_hi])
            for ids in self.groups[field]:
                target_sum = sum(weights[idx]*target[idx] for idx in ids)
                lhs = sum(weights[idx]*vals[idx] for idx in ids)
                if not lower*target_sum <= lhs <= upper*target_sum:
                    return
        cap = frac(terms['payout_factor'])*sum(vol*ref for vol,ref in zip(volumes,references))
        if total_paid > cap or float(objective) <= self.best:
            return
        result = {'problem_id': self.data['problem_id'], 'instance_id': self.data['instance_id'],
                  'instance_sha256': self.digest, 'decisions': actual}
        temppath = self.path+'.tmp'
        with open(temppath,'w',encoding='utf-8') as stream:
            json.dump(result,stream,separators=(',',':'))
            stream.write('\n')
        os.replace(temppath,self.path)
        self.best = float(objective)
        self.best_state = tuple(arr.copy() for arr in state)
        print(f'{label}: objective {self.best:.8f}, menus {mode.sum()}, payout {float(total_paid):.5f}/{self.budget:.5f}',
              file=sys.stderr,flush=True)

    def optimize_lp(self, cost, bounds, block, matrices, limit=22., favor_ipm=True):
        if self.deadline-time.monotonic() < 2:
            return None
        dynamic, rhs = block.make(len(cost))
        mat = vstack([dynamic]+[item[0] for item in matrices], format='csc')
        rhs = np.concatenate([rhs]+[item[1] for item in matrices])
        if highs is not None:
            row_bounds = np.full(len(rhs), -np.inf)
            for crossover in (True,):
                left = self.deadline-time.monotonic()-1
                if left < 1:
                    return None
                engine = self.highs_model(mat, cost, bounds, row_bounds, rhs, min(left,limit))
                engine.setOptionValue('solver', 'ipm' if favor_ipm else 'simplex')
                engine.setOptionValue('run_crossover', 'on' if crossover else 'off')
                engine.run()
                sol = engine.getSolution()
                if sol.value_valid:
                    values = np.asarray(sol.col_value)
                    residual = max(np.max(mat@values-rhs),np.max(bounds[:,0]-values),np.max(values-bounds[:,1]))
                    if os.environ.get('SOLVER_TRACE'):
                        print(f'lp {mat.shape} {engine.getModelStatus()} {residual:.4g}',file=sys.stderr,flush=True)
                    if residual < 7e-7 and np.all(np.isfinite(values)):
                        return SimpleNamespace(x=values,ineqlin=SimpleNamespace(marginals=np.asarray(sol.row_dual)))
                if engine.getModelStatus() in (highs.HighsModelStatus.kInfeasible, highs.HighsModelStatus.kTimeLimit):
                    break
            return None
        res = linprog(cost, A_ub=mat, b_ub=rhs, bounds=bounds,
                      method='highs-ipm' if favor_ipm else 'highs-ds',
                      options={'threads':2, 'time_limit':min(limit,self.deadline-time.monotonic()-1),
                               'dual_feasibility_tolerance':2e-8, 'primal_feasibility_tolerance':2e-8})
        if os.environ.get('SOLVER_TRACE'):
            print(f'lp {mat.shape} {res.status}: {res.message}',file=sys.stderr,flush=True)
        return res if res.success else None

    def highs_model(self, mat, cost, bounds, row_lower, row_upper, limit):
        model = highs.HighsLp()
        model.num_row_, model.num_col_ = mat.shape
        model.col_cost_ = cost
        model.col_lower_, model.col_upper_ = bounds.T
        model.row_lower_, model.row_upper_ = row_lower, row_upper
        model.a_matrix_.format_ = highs.MatrixFormat.kColwise
        model.a_matrix_.start_ = mat.indptr.astype(np.int32, copy=False)
        model.a_matrix_.index_ = mat.indices.astype(np.int32, copy=False)
        model.a_matrix_.value_ = mat.data
        engine = highs._Highs()
        engine.setOptionValue('output_flag', False)
        engine.setOptionValue('threads', 2)
        engine.setOptionValue('time_limit', limit)
        engine.setOptionValue('primal_feasibility_tolerance', 5e-8)
        engine.setOptionValue('dual_feasibility_tolerance', 5e-8)
        engine.setOptionValue('small_matrix_value', 1e-12)
        engine.passModel(model)
        return engine

    def rebate_step(self, state):
        mode, qh, ql, rebate, low_share = state
        idx, n = self.ii, self.n
        nf, ff = idx[~mode], idx[mode]
        sn = self.sales(self.ns,qh)
        sh, sl = self.sales(self.hs,qh), self.sales(self.ls,ql)
        dh, dl = self.sales(self.ds,qh), self.sales(self.ds,ql)
        block = Matrix()
        disp = np.where(mode, sh, sn)*self.b
        ldisp = np.where(mode, sl-sh,0.)*self.b
        block.rr.append(np.zeros(2*n,dtype=np.int32))
        block.cc.append(np.arange(2*n,dtype=np.int32))
        block.vv.append(np.concatenate([disp,ldisp])/100)
        block.rhs.append(self.cap/100)
        block.add(np.zeros(len(ff)),(ff,-1),(n+ff,1))
        block.add((self.p*(dh-dl)-self.req-SEP)[ff],
                  (ff,(-self.b*dh/self.lam)[ff]),(n+ff,(self.b*(dh/self.lam+dl/self.low))[ff]))
        block.add((self.rent_offset-self.lam*self.p*dh)[nf], (nf,(self.lam*self.b*dh)[nf]), (2*n+nf,-1))
        bounds = np.column_stack((np.zeros(3*n),np.full(3*n,np.inf)))
        bounds[n:2*n,1] = np.where(mode & (ql>0),np.inf,0.)
        bounds[2*n:,1] = np.where(mode,0.,np.inf)
        cost = np.concatenate([1e-7+2e-7*disp,np.where(mode,self.lam*self.b*dl/self.low,0.)+2e-7*ldisp,(~mode).astype(float)])
        mat = hstack([self.bmat,coo_matrix((self.bmat.shape[0],2*n))],format='csc')
        res = self.optimize_lp(cost,bounds,block,[(mat,self.brhs)])
        if res is None:
            return state
        self.last_price = max(0.,-res.ineqlin.marginals[0]/100)
        return mode,qh,ql,res.x[:n],res.x[n:2*n]

    def piece_lower(self, block, curves, anchor, bounds_lo, bounds_hi, subset, var, aux, side):
        slopes = np.diff(curves,axis=1)
        slopes[np.abs(slopes)<1e-11] = 0
        base = slopes[:,0].copy()
        offset = curves[:,0].copy()
        changes = np.diff(slopes,axis=1)
        delta_root = anchor[:,None]-self.knots[None,1:-1]
        active = (delta_root>1e-9) | ((np.abs(delta_root)<=1e-9) & side[:,None])
        pos = np.maximum(changes,0.)*active
        base += pos.sum(axis=1)
        offset -= pos@self.knots[1:-1]
        neg = np.minimum(changes,0.)
        active_lo = self.knots[None,1:-1]<=bounds_lo[:,None]+1e-10
        prev = neg*active_lo
        base += prev.sum(axis=1)
        offset -= prev@self.knots[1:-1]
        block.add(offset[subset],(var[subset],-base[subset]),(aux[subset],1))
        for jj, knot in enumerate(self.knots[1:-1]):
            use = subset[(neg[subset,jj] < -1e-10)&(~active_lo[subset,jj])&(bounds_hi[subset]>knot+1e-10)]
            delta = neg[:,jj]*(~active_lo[:,jj])
            base += delta
            offset -= delta*knot
            block.add(offset[use],(var[use],-base[use]),(aux[use],1))

    def quantity_step(self, state, radius, direction):
        mode, qh, ql, rebate, low_share = state
        idx, n = self.ii,self.n
        ff, nf = idx[mode], idx[~mode]
        share_h, rh, rl = self.price_terms(state)
        share_l = np.where(mode,self.low,0.)
        lboundh = np.maximum(TINY,qh-radius*self.v/share_h)
        uboundh = np.minimum(self.M,qh+radius*self.v/share_h)
        openlow = mode & (ql>0.)
        lboundl = np.where(openlow,np.maximum(TINY,ql-radius*self.v/self.low),0.)
        uboundl = np.where(openlow,np.minimum(self.M,ql+radius*self.v/self.low),0.)
        sideh = (self.rng.random(n)<direction)
        sidel = (self.rng.random(n)<direction)
        block = Matrix()
        pc_h = (np.where(mode,self.lam*self.p,0.)[:,None]*self.hs + np.where(mode,0.,self.p)[:,None]*self.ns
                -(share_h*self.c)[:,None]*self.knots)
        pc_n2 = self.p[:,None]*self.ls - self.c[:,None]*self.knots - (self.lam*rh)[:,None]*self.ds+self.rent_offset[:,None]
        pc_l = (self.low[:,None]*(self.p[:,None]*self.ls-self.c[:,None]*self.knots)
                -(self.lam*(self.p+rl))[:,None]*self.ds-self.K)
        self.piece_lower(block,pc_h,qh,lboundh,uboundh,idx,idx,idx+2*n,sideh)
        self.piece_lower(block,pc_n2,qh,lboundh,uboundh,nf,idx,idx+2*n,sideh)
        self.piece_lower(block,pc_l,ql,lboundl,uboundl,ff,idx+n,idx+3*n,sidel)
        self.piece_lower(block,(self.p+rh)[:,None]*self.ds,qh,lboundh,uboundh,ff,idx,idx+4*n,sideh)
        self.piece_lower(block,-(self.p+rl)[:,None]*self.ds,ql,lboundl,uboundl,ff,idx+n,idx+5*n,sidel)
        block.add(-self.req[ff]-SEP,(idx[ff]+4*n,-1),(idx[ff]+5*n,-1))
        block.add(np.full(len(ff),-TINY),(ff,-1),(n+ff,1))
        payout_h = self.b[:,None]*(rebate-low_share)[:,None]*np.where(mode[:,None],self.hs,self.ns)
        payout_l = (self.b*low_share)[:,None]*self.ls
        slopes = []
        budget = self.cap
        for curves, qt, side in ((payout_h,qh,sideh),(payout_l,ql,sidel)):
            ix = np.clip(np.floor(np.round(qt,9) - np.where(side,0.,1e-9)).astype(int),0,curves.shape[1]-2)
            slope = curves[idx,ix+1]-curves[idx,ix]
            budget -= np.sum(curves[idx,ix]-ix*slope)
            slopes.append(slope)
        block.rr.append(np.full(2*n,len(block.rhs),dtype=np.int32))
        block.cc.append(np.arange(2*n,dtype=np.int32))
        block.vv.append(np.concatenate(slopes)/100)
        block.rhs.append(budget/100)
        mat = hstack([self.qmat@diags(share_h/self.v), self.qmat@diags(share_l/self.v),
                      coo_matrix((self.qmat.shape[0],4*n))],format='csc')
        bounds = np.column_stack([np.concatenate([lboundh,lboundl,np.full(4*n,-np.inf)]),
                                  np.concatenate([uboundh,uboundl,np.full(4*n,np.inf)])])
        for offset in (3,4,5):
            bounds[offset*n+nf]=0
        cost = np.concatenate([np.zeros(2*n),-np.ones(n),-mode.astype(float),np.zeros(2*n)])
        res = self.optimize_lp(cost,bounds,block,[(mat,self.qrhs)])
        if res is None:
            return state
        self.qty_price = np.asarray(self.qmat.T@(-res.ineqlin.marginals[-len(self.qrhs):]))/self.v
        self.last_price = max(0.,-res.ineqlin.marginals[len(block.rhs)-1]/100)
        return mode,res.x[:n],res.x[n:2*n],rebate,low_share

    def menu_candidates(self, totalq, rebate, previous_low, refine=False):
        qvec = totalq[:,None]
        minl = np.maximum(0,(qvec-self.lam[:,None]*self.M[:,None])/self.low[:,None])
        maxl = np.maximum(minl,qvec-1e-7)
        choices = np.linspace(0.,1.,41 if refine else 21)[None,:]
        grids = [minl + (maxl-minl)*choices, np.maximum(minl,TINY),
                 self.knots[None,:]+np.zeros_like(qvec),
                 (qvec-self.lam[:,None]*self.knots[None,:])/self.low[:,None],previous_low[:,None]]
        if refine:
            breaks = np.sort(np.clip(np.concatenate([minl,maxl,grids[2],grids[3]],axis=1),minl,maxl),axis=1)
            deltahl = self.sales(self.ds,breaks)
            deltahh = self.sales(self.ds,np.minimum(self.M[:,None],(qvec-self.low[:,None]*breaks)/self.lam[:,None]))
            for share in (0.,1.):
                sep = ((self.p+self.b*rebate*(1-share)/self.lam)[:,None]*deltahh
                       -(self.p+self.b*rebate*share/self.low)[:,None]*deltahl-self.req[:,None]-2*SEP)
                left, right = sep[:,:-1], sep[:,1:]
                weight = np.divide(left,left-right,out=np.zeros_like(left),where=left!=right)
                weight = np.where((weight>0)&(weight<1),weight,0.)
                grids.append(breaks[:,:-1]+(breaks[:,1:]-breaks[:,:-1])*weight)
        lq = np.clip(np.concatenate(grids,axis=1),minl,maxl)
        lq = np.where((lq>0)&(lq<TINY),np.minimum(TINY,maxl),lq)
        hq = np.minimum(self.M[:,None],(qvec-self.low[:,None]*lq)/self.lam[:,None])
        dh, dl = self.sales(self.ds,hq),self.sales(self.ds,lq)
        sh, sl = self.sales(self.hs,hq),self.sales(self.ls,lq)
        lmb, low, price, cost, bnorm = [arr[:,None] for arr in (self.lam,self.low,self.p,self.c,self.b)]
        available = rebate[:,None]
        g = price*(dh-dl)+bnorm*available*dh/lmb-self.req[:,None]-2*SEP
        csep = bnorm*(dh/lmb+dl/low)
        max_share = np.maximum(0,np.minimum(available,g/np.maximum(1e-20,csep)))
        max_share = np.where(lq>0,max_share,0.)
        base = lmb*price*sh+low*price*sl-cost*qvec-self.K-lmb*price*dl
        base = np.where((g>=-1e-10)&(hq>lq+3e-8),base,-1e25)
        basep = bnorm*available*sh
        return hq,lq,max_share,base,basep,lmb*bnorm*dl/low,bnorm*(sl-sh)

    def mode_step(self, state, refine=False):
        mode, qh, ql, rebate, low_share = state
        idx = self.ii
        totalq = np.where(mode,self.lam*qh+self.low*ql,qh)
        hq,lq,max_share,base,basep,share_cost,share_paid = self.menu_candidates(totalq,rebate,ql,refine)
        nprofit = self.p*self.sales(self.ns,totalq)-self.c*totalq-np.maximum(0,self.lam*(self.p+self.b*rebate)*self.sales(self.ds,totalq)-self.rent_offset)
        npay = self.b*rebate*self.sales(self.ns,totalq)
        prevprofit, prevpay, _ = self.score(state)
        profits = np.column_stack([nprofit,prevprofit,base,base-share_cost*max_share])
        payouts = np.column_stack([npay,prevpay,basep,basep+share_paid*max_share])
        def choose(price):
            which = np.argmax(profits-(price+1e-9)*payouts,axis=1)
            return which,payouts[idx,which].sum()
        modes, ptotal = choose(0.)
        if ptotal>self.cap+1e-7:
            upper = max(.05,self.last_price*1.1)
            lower = 0.
            for _ in range(16):
                modes, ptotal = choose(upper)
                if ptotal<=self.cap+1e-7:
                    break
                lower = upper
                upper *= 2
            if ptotal>self.cap+1e-7:
                return state
            not_fit = None
            for _ in range(25):
                mid = (lower+upper)*.5
                test, total = choose(mid)
                if total<=self.cap+1e-7:
                    upper,modes,ptotal = mid,test,total
                else:
                    lower,not_fit=mid,test
            if not_fit is not None:
                gains = profits[idx,not_fit]-profits[idx,modes]
                weights = payouts[idx,not_fit]-payouts[idx,modes]
                for pos in np.argsort(-gains):
                    if gains[pos]<=1e-9:
                        break
                    if ptotal+weights[pos] <= self.cap+1e-7:
                        modes[pos]=not_fit[pos]
                        ptotal+=weights[pos]
        proposal = modes>=2
        num = lq.shape[1]
        where = (modes-2)%num
        newmode = np.where(modes==1,mode,proposal)
        newqh = np.where(modes==0,totalq,np.where(proposal,hq[idx,where],qh))
        newql = np.where(modes==0,0.,np.where(proposal,lq[idx,where],ql))
        newshare = np.where(modes==1,low_share,np.where(modes>=num+2,max_share[idx,where],0.))
        return newmode,newqh,newql,rebate,newshare

    def neighborhood_options(self, state, round_index):
        mode, qh, ql, rebate, low_share = state
        totalq = np.where(mode,self.lam*qh+self.low*ql,qh)
        old_profit, old_pay, _ = self.score(state)
        paid_price = self.last_price
        if round_index%3==1:
            paid_price *= .5
        if round_index%3==2:
            paid_price = .25+paid_price
        qty_price = self.qty_price.copy()
        if round_index > 0:
            qty_price += self.rng.normal(0,1.0,self.n)
        old_reduced = old_profit-paid_price*old_pay-qty_price*totalq
        best_quality = np.full(self.n,-1e25)
        best_h = qh.copy()
        best_l = ql.copy()
        best_share = low_share.copy()
        for offset in (0.,.04,-.04,.09,-.09,.16,-.16,.25,-.25,.34,-.34):
            targetq = np.clip(totalq+offset*self.v,TINY,self.M)
            sn = self.sales(self.ns,targetq)
            rent = np.maximum(0,self.lam*(self.p+self.b*rebate)*self.sales(self.ds,targetq)-self.rent_offset)
            nval = (self.p-paid_price*self.b*rebate)*sn-self.c*targetq-rent
            alth, altl, altshare, fval, fpay, share_cost, share_pay = self.menu_candidates(targetq,rebate,ql,False)
            vchange = -share_cost-paid_price*share_pay
            allocation = np.where(vchange>0,altshare,0.)
            table = fval-paid_price*fpay+vchange*allocation
            which = np.argmax(table,axis=1)
            fnet = table[self.ii,which]
            quality = np.where(mode,nval,fnet)-qty_price*targetq-old_reduced
            record = quality > best_quality
            best_quality[record] = quality[record]
            best_h[record] = np.where(mode,targetq,alth[self.ii,which])[record]
            best_l[record] = np.where(mode,0.,altl[self.ii,which])[record]
            best_share[record] = np.where(mode,0.,allocation[self.ii,which])[record]
        take_count = (850,480,1100,550)[round_index%4]
        use = np.argsort(-best_quality)[:take_count]
        use = use[best_quality[use]>-2.5]
        return use,best_h[use],best_l[use],best_share[use]

    def cell_slopes(self, table, rows, quantities, positive_side):
        at_int = np.abs(quantities-np.rint(quantities))<1e-10
        idx = np.floor(quantities).astype(np.int32)
        idx[at_int] = np.rint(quantities[at_int]).astype(np.int32)-(~positive_side[at_int]).astype(np.int32)
        idx = np.minimum(np.maximum(idx,0),self.M[rows]-1)
        slope = table[rows,idx+1]-table[rows,idx]
        intercept = table[rows,idx]-idx*slope
        return idx, slope, intercept

    def neighborhood_step(self, state, round_index):
        left = self.deadline-time.monotonic()
        if highs is None or left < 30:
            return state
        mode, qh, ql, rebate, low_share = state
        market_idx, alt_h, alt_l, alt_share = self.neighborhood_options(state,round_index)
        if not len(market_idx):
            return state
        rows = np.concatenate([self.ii,market_idx])
        menu = np.concatenate([mode,~mode[market_idx]])
        q_hi = np.concatenate([qh,alt_h])
        q_lo = np.concatenate([ql,alt_l])
        z_low = np.concatenate([low_share,alt_share])
        bval = rebate[rows]
        shares_hi = np.where(menu,self.lam[rows],1.)
        shares_lo = np.where(menu,self.low[rows],0.)
        norm_rebate = self.b[rows]
        rh = norm_rebate*(bval-z_low)/shares_hi
        rl = norm_rebate*z_low/self.low[rows]
        p,c,lam = self.p[rows],self.c[rows],self.lam[rows]
        side_h = self.rng.random(len(rows))<(.65 if round_index%2==0 else .35)
        side_l = self.rng.random(len(rows))<.5
        qh_floor, sh_slope, sh_inter = self.cell_slopes(self.hs,rows,q_hi,side_h)
        _, hl_slope, hl_inter = self.cell_slopes(self.ls,rows,q_hi,side_h)
        ql_floor, sl_slope, sl_inter = self.cell_slopes(self.ls,rows,q_lo,side_l)
        _, lh_slope, lh_inter = self.cell_slopes(self.hs,rows,q_lo,side_l)
        sn_slope = lam*sh_slope+(1-lam)*hl_slope
        sn_inter = lam*sh_inter+(1-lam)*hl_inter
        dh_slope, dh_inter = sh_slope-hl_slope,sh_inter-hl_inter
        dl_slope, dl_inter = lh_slope-sl_slope,lh_inter-sl_inter
        ncols = len(rows)
        col = np.arange(ncols,dtype=np.int32)
        thi, tlo, util = col+ncols,col+2*ncols,col+3*ncols
        block = Matrix()
        valid_lo = menu & ((z_low>0)|(q_lo>0))
        min_hi = np.maximum(qh_floor,TINY)
        max_hi = qh_floor+1.
        min_lo = np.where(valid_lo,np.maximum(ql_floor,TINY),0.)
        max_lo = np.where(menu,ql_floor+1.,0.)
        block.add(np.zeros(ncols),(col,min_hi),(thi,-1))
        block.add(np.zeros(ncols),(col,-max_hi),(thi,1))
        block.add(np.zeros(menu.sum()),(col[menu],min_lo[menu]),(tlo[menu],-1))
        block.add(np.zeros(menu.sum()),(col[menu],-max_lo[menu]),(tlo[menu],1))
        block.add(np.zeros(menu.sum()),(col[menu],TINY),(thi[menu],-1),(tlo[menu],1))
        sep_intercept = (p+rh)*dh_inter-(p+rl)*dl_inter
        incentive = self.req[rows]+SEP*.92-sep_intercept
        block.add(np.zeros(menu.sum()),(col[menu],incentive[menu]),(thi[menu],(-(p+rh)*dh_slope)[menu]),
                  (tlo[menu],((p+rl)*dl_slope)[menu]))
        obj_high = shares_hi*(p*np.where(menu,sh_slope,sn_slope)-c)
        obj_low = shares_lo*(p*sl_slope-c)-lam*(p+rl)*dl_slope
        constant = shares_hi*p*np.where(menu,sh_inter,sn_inter)+np.where(menu,shares_lo*p*sl_inter-self.K-lam*(p+rl)*dl_inter,0.)
        block.add(np.zeros(ncols),(col,-constant),(thi,-obj_high),(tlo,np.where(menu,-obj_low,0.)),(util,1))
        rent_slope, rent_const = lam*(p+rh)*dh_slope,lam*(p+rh)*dh_inter-self.rent_offset[rows]
        block.add(np.zeros((~menu).sum()),(col[~menu],(rent_const-constant)[~menu]),
                  (thi[~menu],(rent_slope-obj_high)[~menu]),(util[~menu],1))
        high_paid = norm_rebate*(bval-z_low)*np.where(menu,sh_slope,sn_slope)
        low_paid = norm_rebate*z_low*sl_slope
        setup_paid = norm_rebate*((bval-z_low)*np.where(menu,sh_inter,sn_inter)+z_low*sl_inter)
        block.rr.append(np.full(3*ncols,len(block.rhs),dtype=np.int32))
        block.cc.append(np.arange(3*ncols,dtype=np.int32))
        block.vv.append(np.concatenate([setup_paid,high_paid,low_paid])/100)
        block.rhs.append(self.cap/100)
        dynamic,rhs = block.make(4*ncols)
        zero = coo_matrix((self.n,ncols))
        qh_map = coo_matrix((shares_hi/self.v[rows],(rows,col)),shape=(self.n,ncols))
        ql_map = coo_matrix((shares_lo/self.v[rows],(rows,col)),shape=(self.n,ncols))
        network = self.qmat@hstack([zero,qh_map,ql_map,zero],format='csc')
        exclusive = hstack([coo_matrix((np.ones(ncols),(rows,col)),shape=(self.n,ncols)),zero,zero,zero],format='csc')
        mat = vstack([dynamic,network,exclusive],format='csc')
        upper = np.concatenate([rhs,self.qrhs,np.ones(self.n)])
        lower = np.concatenate([np.full(len(rhs)+len(self.qrhs),-np.inf),np.ones(self.n)])
        bounds = np.column_stack([np.concatenate([np.zeros(3*ncols),np.full(ncols,-np.inf)]),
                                  np.concatenate([np.ones(ncols),self.M[rows],np.where(menu,self.M[rows],0.),np.full(ncols,np.inf)])])
        bounds[:self.n,0] = 1
        bounds[market_idx,0] = 0
        objective = np.concatenate([np.zeros(3*ncols),-np.ones(ncols)])
        limit = min(65 if round_index==0 else 85.,self.deadline-time.monotonic()-10)
        if limit < 12:
            return state
        engine = self.highs_model(mat,objective,bounds,lower,upper,limit)
        engine.setOptionValue('mip_rel_gap',0.00012)
        engine.setOptionValue('mip_feasibility_tolerance',8e-8)
        engine.setOptionValue('mip_heuristic_effort',0.3)
        binary_cols = np.concatenate([market_idx,col[self.n:]]).astype(np.int32)
        engine.changeColsIntegrality(len(binary_cols),binary_cols,np.ones(len(binary_cols),dtype=np.uint8))
        start = np.zeros(4*ncols)
        start[:self.n] = 1
        start[thi[:self.n]] = qh
        start[tlo[:self.n]] = ql
        start[util[:self.n]] = self.score(state)[0]
        engine.setSolution(len(start),np.arange(len(start),dtype=np.int32),start)
        engine.run()
        result = engine.getSolution()
        if not result.value_valid:
            return state
        vector = np.asarray(result.col_value)
        if os.environ.get('SOLVER_TRACE'):
            info = engine.getInfo()
            print(f'neighborhood {round_index+1}: {len(market_idx)} alternatives, '
                  f'{info.mip_node_count} nodes, bound {-info.mip_dual_bound:.4f}',file=sys.stderr,flush=True)
        selected = np.flatnonzero(vector[col]>.5)
        if len(selected) != self.n or len(np.unique(rows[selected])) != self.n:
            return state
        selected = selected[np.argsort(rows[selected])]
        proposal = menu[selected],vector[thi[selected]],vector[tlo[selected]],rebate,z_low[selected]
        if self.score(proposal)[0].sum() > self.score(state)[0].sum()+1e-6:
            return proposal
        return state

    def rebate_neighborhood(self, state, round_index):
        if highs is None or self.deadline-time.monotonic()<33:
            return state
        mode, qh, ql, rebate, low_share = state
        totalq = np.where(mode,self.lam*qh+self.low*ql,qh)
        old_profit, old_paid, _ = self.score(state)
        payout_price = max(self.last_price,0.035 if round_index%2 else 0.008)
        low_b = np.maximum(0.,rebate-.5)
        high_b = rebate+.62
        sn = self.sales(self.ns,totalq)
        ndelta = self.sales(self.ds,totalq)
        nprofit = self.p*sn-self.c*totalq-np.maximum(0,self.lam*(self.p+self.b*rebate)*ndelta-self.rent_offset)
        npaid = self.b*rebate*sn
        merit = np.where(mode,nprofit-payout_price*npaid,-1e25)
        besth, bestl, bestmenu = totalq.copy(),np.zeros(self.n),np.zeros(self.n,dtype=bool)
        for upward in (.00,.13,.28,.43,.61):
            hq,lq,maxshare,base,basep,sharecost,sharepay = self.menu_candidates(totalq,rebate+upward,ql,upward==0.)
            change = -sharecost-payout_price*sharepay
            val = base-payout_price*basep+np.maximum(change,0.)*maxshare-3.*upward
            identical = mode[:,None] & (np.abs(hq-qh[:,None])+np.abs(lq-ql[:,None])<1e-6)
            val[identical]=-1e25
            arg = np.argmax(val,axis=1)
            rank = val[self.ii,arg]
            better = rank>merit
            merit[better] = rank[better]
            besth[better] = hq[self.ii,arg][better]
            bestl[better] = lq[self.ii,arg][better]
            bestmenu[better] = True
        gains = merit-old_profit+payout_price*old_paid
        pick = np.argsort(-gains)[:750]
        pick = pick[gains[pick]>-1.9]
        if not len(pick):
            return state
        rows = np.concatenate([self.ii,pick])
        menu = np.concatenate([mode,bestmenu[pick]])
        highq = np.concatenate([qh,besth[pick]])
        lowq = np.concatenate([ql,bestl[pick]])
        ncols = len(rows)
        theta = np.arange(ncols,dtype=np.int32)
        brow, zrow, gainrow = theta+ncols, theta+2*ncols, theta+3*ncols
        highk = np.minimum(highq.astype(int),self.hs.shape[1]-2)
        lowk = np.minimum(lowq.astype(int),self.ls.shape[1]-2)
        def sample(curve, qty, knot):
            return curve[rows,knot]+(qty-knot)*(curve[rows,knot+1]-curve[rows,knot])
        sh, sl, sn = sample(self.hs,highq,highk),sample(self.ls,lowq,lowk),sample(self.ns,highq,highk)
        dh, dl = sample(self.ds,highq,highk),sample(self.ds,lowq,lowk)
        p,c,b,lam,low = self.p[rows],self.c[rows],self.b[rows],self.lam[rows],self.low[rows]
        block = Matrix()
        block.add(np.zeros(ncols),(theta,low_b[rows]),(brow,-1))
        block.add(np.zeros(ncols),(theta,-high_b[rows]),(brow,1))
        block.add(np.zeros(menu.sum()),(brow[menu],-1),(zrow[menu],1))
        block.add(np.zeros(menu.sum()),(theta[menu],(self.req[rows]+SEP*.91-p*(dh-dl))[menu]),
                  (brow[menu],(-b*dh/lam)[menu]),(zrow[menu],(b*(dh/lam+dl/low))[menu]))
        base = np.where(menu,lam*(p*sh-c*highq)+low*(p*sl-c*lowq)-self.K-lam*p*dl,p*sn-c*highq)
        block.add(np.zeros(ncols),(theta,-base),(zrow,np.where(menu,lam*b*dl/low,0.)),(gainrow,1))
        nrows = ~menu
        block.add(np.zeros(nrows.sum()),(theta[nrows],(lam*p*dh-self.rent_offset[rows]-base)[nrows]),
                  (brow[nrows],(lam*b*dh)[nrows]),(gainrow[nrows],1))
        dp = b*np.where(menu,sh,sn)
        dz = b*np.where(menu,sl-sh,0.)
        block.rr.append(np.full(2*ncols,len(block.rhs),dtype=np.int32))
        block.cc.append(np.concatenate([brow,zrow]))
        block.vv.append(np.concatenate([dp,dz])/100)
        block.rhs.append(self.cap/100)
        dynamic,rhs = block.make(4*ncols)
        zero = coo_matrix((self.n,ncols))
        aggregate = coo_matrix((np.ones(ncols),(rows,theta)),shape=(self.n,ncols))
        network = self.bmat @ hstack([zero,aggregate,zero,zero],format='csc')
        exclusive = hstack([aggregate,zero,zero,zero],format='csc')
        matrices = vstack([dynamic,network,exclusive],format='csc')
        upper = np.concatenate([rhs,self.brhs,np.ones(self.n)])
        lower = np.concatenate([np.full(len(rhs)+len(self.brhs),-np.inf),np.ones(self.n)])
        bounds = np.column_stack([np.concatenate([np.zeros(3*ncols),np.full(ncols,-np.inf)]),
                                  np.concatenate([np.ones(ncols),high_b[rows],np.where(menu & (lowq>0),high_b[rows],0.),np.full(ncols,np.inf)])])
        bounds[:self.n,0] = 1.
        bounds[pick,0] = 0.
        objective = np.concatenate([np.zeros(ncols),2e-7*dp,2e-7*dz,-np.ones(ncols)])
        limit = min(63.,self.deadline-time.monotonic()-10)
        if limit < 12:
            return state
        engine = self.highs_model(matrices,objective,bounds,lower,upper,limit)
        engine.setOptionValue('mip_rel_gap',0.00007)
        engine.setOptionValue('mip_feasibility_tolerance',8e-8)
        kinds = np.concatenate([pick,theta[self.n:]]).astype(np.int32)
        engine.changeColsIntegrality(len(kinds),kinds,np.ones(len(kinds),dtype=np.uint8))
        start = np.zeros(4*ncols)
        start[:self.n] = 1.
        start[brow[:self.n]] = rebate
        start[zrow[:self.n]] = low_share
        start[gainrow[:self.n]] = old_profit
        engine.setSolution(len(start),np.arange(len(start),dtype=np.int32),start)
        engine.run()
        result = engine.getSolution()
        if not result.value_valid:
            return state
        vector = np.asarray(result.col_value)
        selected = np.flatnonzero(vector[theta]>.5)
        if len(selected)!=self.n or len(np.unique(rows[selected]))!=self.n:
            return state
        selected = selected[np.argsort(rows[selected])]
        prospect = menu[selected], highq[selected], lowq[selected], vector[brow[selected]], vector[zrow[selected]]
        if self.score(prospect)[0].sum() > old_profit.sum()+1e-6:
            return prospect
        return state

    def uniform(self):
        best = -np.inf
        result = None
        for fill in np.linspace(self.terms['inventory_floor']+3*MARGIN,self.terms['inventory_cap']-3*MARGIN,41):
            for rebate in [self.terms['min_rebate']+3*MARGIN]:
                state = np.zeros(self.n,dtype=bool),fill*self.v,np.zeros(self.n),np.full(self.n,rebate),np.zeros(self.n)
                profit, paid, _ = self.score(state)
                if paid.sum()<self.cap and profit.sum()>best:
                    best = profit.sum()
                    result = state
        return result

    def envelope_seed(self, baseline):
        block = Matrix()
        rebate = baseline[3]
        for idx, maximum in enumerate(self.M):
            knots = self.knots[:maximum+1]
            price, cost, high_prob, low_prob = self.p[idx],self.c[idx],self.lam[idx],self.low[idx]
            surplus = price*self.ns[idx,:maximum+1]-cost*knots
            rent = high_prob*(price+self.b[idx]*rebate[idx])*self.ds[idx,:maximum+1]-self.rent_offset[idx]
            points = list(zip(knots,surplus-np.maximum(rent,0.)))
            for cell in np.where(rent[:-1]*rent[1:]<0.)[0]:
                weight = -rent[cell]/(rent[cell+1]-rent[cell])
                points.append((cell+weight,surplus[cell]+weight*(surplus[cell+1]-surplus[cell])))
            gross_hi = high_prob*(price*self.hs[idx,:maximum+1]-cost*knots)
            gross_lo = low_prob*(price*self.ls[idx,:maximum+1]-cost*knots)-high_prob*price*self.ds[idx,:maximum+1]
            for hi_cell in range(maximum+1):
                for lo_cell in range(hi_cell+1):
                    points.append((high_prob*hi_cell+low_prob*lo_cell,gross_hi[hi_cell]+gross_lo[lo_cell]-self.K))
            hull = []
            for qty, value in sorted(points,key=lambda pair:(pair[0],-pair[1])):
                if hull and qty-hull[-1][0]<1e-10:
                    continue
                while len(hull)>1:
                    start, end = hull[-2:]
                    if (value-end[1])*(end[0]-start[0]) <= (qty-end[0])*(end[1]-start[1])+1e-10:
                        break
                    hull.pop()
                hull.append((qty,value))
            for start,end in zip(hull,hull[1:]):
                slope = (end[1]-start[1])/(end[0]-start[0])
                block.add(start[1]-slope*start[0],(idx,-slope*self.v[idx]),(idx+self.n,1.))
        bounds = np.column_stack([np.concatenate([TINY/self.v,np.full(self.n,-np.inf)]),
                                  np.concatenate([self.M/self.v,np.full(self.n,np.inf)])])
        network = hstack([self.qmat,coo_matrix((self.qmat.shape[0],self.n))],format='csc')
        objective = np.concatenate([np.zeros(self.n),-np.ones(self.n)])
        result = self.optimize_lp(objective,bounds,block,[(network,self.qrhs)],limit=12.)
        if result is None:
            return None
        zero = np.zeros(self.n)
        state = zero.astype(bool),result.x[:self.n]*self.v,zero,rebate,zero
        state = self.rebate_step(state)
        if self.score(state)[1].sum()>self.cap:
            return None
        return state

    def run(self):
        state = self.uniform()
        if state is None:
            raise RuntimeError('No uniform baseline found')
        self.check_and_write(state,'baseline')
        state = self.quantity_step(state,.55,.70)
        self.check_and_write(state,'single-contract quantities')
        for iteration in range(7):
            if time.monotonic() > self.deadline-4:
                break
            if iteration==0:
                state = self.rebate_step(state)
                self.check_and_write(state,'single-contract rebates')
            prior = self.score(state)[0].sum()
            state = self.mode_step(state, iteration%5==0)
            self.check_and_write(state,'menu selection')
            state = self.rebate_step(state)
            self.check_and_write(state,'menu rebates')
            state = self.quantity_step(state, [.55,.27,.12,.44][iteration%4], [.6,.3,.75,.5][iteration%4])
            self.check_and_write(state,'menu quantities')
            if iteration>=3 and self.score(state)[0].sum() < prior+1e-4:
                break
        for round_index in range(10):
            if self.deadline - time.monotonic() < 38:
                break
            state = self.best_state
            if round_index==2 and self.deadline-time.monotonic()>75:
                alternate = self.envelope_seed(state)
                if alternate is not None:
                    for iteration in range(5):
                        alternate = self.mode_step(alternate,True)
                        self.check_and_write(alternate,'envelope menus')
                        alternate = self.rebate_step(alternate)
                        alternate = self.quantity_step(alternate,.38,.67)
                        self.check_and_write(alternate,'envelope polish')
                        if self.deadline-time.monotonic()<40:
                            break
                state = self.best_state
            if round_index%3 == 1:
                state = self.rebate_neighborhood(state,round_index)
            else:
                state = self.neighborhood_step(state,round_index)
            self.check_and_write(state,'network neighborhood')
            for iteration in range(4):
                if self.deadline - time.monotonic() < 5:
                    break
                prior = self.score(state)[0].sum()
                state = self.rebate_step(state)
                self.check_and_write(state,'rebate polish')
                state = self.mode_step(state,True)
                self.check_and_write(state,'menu polish')
                state = self.quantity_step(state,.33,[.4,.65,.55,.8][iteration])
                self.check_and_write(state,'quantity polish')
                if self.score(state)[0].sum() < prior+1e-3:
                    break
        if self.best_state is None:
            raise RuntimeError('No audited solution written')


def main():
    start = time.monotonic()
    seconds = int(os.environ.get('ORTOPIA_SECONDS_LEFT','3600'))
    if len(sys.argv)!=3:
        raise SystemExit('usage: solver.py INSTANCE_PATH OUTPUT_PATH')
    with open(sys.argv[1],'rb') as stream:
        raw = stream.read()
    reserve = min(15,max(2,seconds//10))
    search = Search(raw,sys.argv[2],start+max(1,seconds-reserve))
    search.run()


if __name__ == '__main__':
    main()
