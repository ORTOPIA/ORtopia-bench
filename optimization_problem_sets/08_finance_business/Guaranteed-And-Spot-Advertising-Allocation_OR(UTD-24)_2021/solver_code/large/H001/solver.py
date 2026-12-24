import base64
import io
import json
import os
import sys
import time
from pathlib import Path

START = time.monotonic()
if __name__ == '__main__':
    EXECUTION_SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for thread_env in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[thread_env] = '1'

import numpy as np
from scipy import sparse
from scipy.optimize._highspy._core import _Highs, HighsLp, MatrixFormat


DELIVERY_SCALE = 250.
REVENUE_SCALE = 600.
PAD = 2e-5
CAP = 1. - 3e-10


def log(*args):
    print(f'[{time.monotonic()-START:.1f}]', *args, flush=True)


class Instance:
    def __init__(self, filename):
        meta = json.loads(Path(filename).read_text())
        with np.load(Path(filename).parent / meta['data_file'], allow_pickle=False) as values:
            for key in values.files:
                setattr(self, key, values[key])
        self.gamma = meta['global_budget']
        self.phi = meta['phi']
        self.nv, self.ng = self.g.shape
        _, self.nw = self.w.shape
        self.gid, self.wid = self.g.ravel(), self.w.ravel()
        self.j, self.k = self.demand.size, self.budget.size
        self.gn = np.bincount(self.gid, minlength=self.j)
        self.order = np.argsort(self.gid, kind='stable')
        maximum = int(self.gn.max())
        starts = np.cumsum(self.gn) - self.gn
        idx = starts[:, None] + np.arange(maximum)[None, :]
        self.mask = np.arange(maximum)[None, :] < self.gn[:, None]
        self.groups = self.order[np.where(self.mask, idx, 0)]
        self.mean_supply = self.phi * self.mu
        self.dev_supply = self.phi * self.unc
        self.lo_rev = self.phi * (self.mu-self.unc)[:, None] * self.rate
        self.dev_rev = self.phi * self.unc[:, None] * self.rate
        self.avg_rev = self.lo_rev + self.dev_rev
        phi_term = ((1-self.knots)**self.phi - 1)[None, :]
        logbase = np.log1p(phi_term / self.people[:, None])
        lower = -self.people[:, None] * np.expm1((self.mu-self.unc)[:, None]*logbase)
        upper = -self.people[:, None] * np.expm1((self.mu+self.unc)[:, None]*logbase)
        middle = (upper+lower) * .5
        self.slope = np.diff(middle, axis=1) / np.diff(self.knots)
        self.offset = middle[:, :-1]-self.slope*self.knots[:-1]
        self.lo_slope = np.diff(lower, axis=1) / np.diff(self.knots)
        self.lo_offset = lower[:, :-1]-self.lo_slope*self.knots[:-1]
        self.max_reach_dev = (middle-lower).max()

    def robust(self, pg):
        delivery_dev = pg * self.dev_supply[:, None]
        reach_mid = np.full(pg.shape, np.inf)
        reach_low = np.full(pg.shape, np.inf)
        for piece in range(self.slope.shape[1]):
            np.minimum(reach_mid, self.slope[:, piece, None]*pg+self.offset[:, piece, None], out=reach_mid)
            np.minimum(reach_low, self.lo_slope[:, piece, None]*pg+self.lo_offset[:, piece, None], out=reach_low)
        hd = self.quantile(delivery_dev, self.gd)
        hr = self.quantile(reach_mid-reach_low, self.gr)
        md = np.maximum(delivery_dev-hd[self.g], 0.)
        mr = np.minimum(reach_mid, reach_low+hr[self.g])
        delivery = self.gsum(pg*self.mean_supply[:, None]-md)-self.gd*hd
        reach = self.gsum(mr)-self.gr*hr
        return delivery, reach, md, mr, hd, hr

    def gsum(self, val):
        return np.bincount(self.gid, weights=val.ravel(), minlength=self.j)

    def wsum(self, val):
        return np.bincount(self.wid, weights=val.ravel(), minlength=self.k)

    def quantile(self, vals, budget):
        selected = np.where(self.mask, vals.ravel()[self.groups], 0.)
        selected.sort(axis=1)
        return np.maximum(0., selected[np.arange(self.j), selected.shape[1]-np.ceil(budget).astype(int)])

    def scale_to_contracts(self, pg, lower, upper, iters):
        for _ in range(iters):
            mid = (lower+upper)*.5
            delivery, reach, *_ = self.robust(pg * mid[self.g])
            ok = (delivery >= self.demand+PAD) & (reach >= self.reach+PAD)
            lower = np.where(ok, lower, mid)
            upper = np.where(ok, mid, upper)
        return pg * upper[self.g]

    def baseline(self):
        base = self.scale_to_contracts(np.ones(self.g.shape), np.zeros(self.j), np.full(self.j, .5), 26)
        delivery, reach, *_ = self.robust(base)
        log('Baseline max guaranteed load', base.sum(axis=1).max())
        if base.sum(axis=1).max() <= CAP and min((delivery-self.demand).min(), (reach-self.reach).min()) >= 0:
            return base
        return self.repair(base, None)

    def repair(self, pg, base):
        pg = np.maximum(pg, 0.)
        pg /= np.maximum(1., pg.sum(axis=1, keepdims=True)/CAP)
        for _ in range(7):
            delivery, reach, *_ = self.robust(pg)
            need = np.maximum((self.demand+PAD-delivery)/self.demand, (self.reach+PAD-reach)/self.reach)
            if need.max() <= 0:
                return pg
            weight = np.maximum(need[self.g], 0.)
            step = (CAP-pg.sum(axis=1, keepdims=True))*weight/np.maximum(1e-20,weight.sum(axis=1, keepdims=True))
            deliver2, reach2, *_ = self.robust(pg+step)
            ok = (deliver2 >= self.demand+PAD) & (reach2 >= self.reach+PAD)
            lower = np.zeros(self.j)
            upper = np.ones(self.j)
            for _ in range(13):
                mid = (lower+upper)*.5
                dv, rv, *_ = self.robust(pg+step*mid[self.g])
                feasible = (dv >= self.demand+PAD) & (rv >= self.reach+PAD)
                lower = np.where(feasible, lower, mid)
                upper = np.where(feasible, mid, upper)
            change = np.where(ok, upper, .9)[self.g]*step
            pg += np.maximum(change,0.)
        if base is None:
            return None
        delivery, reach, *_ = self.robust(pg)
        bd, br, *_ = self.robust(base)
        frac = max(np.max(np.maximum(self.demand-delivery,0.) / np.maximum(bd-delivery,1e-30)),
                   np.max(np.maximum(self.reach-reach,0.) / np.maximum(br-reach,1e-30)))
        frac = np.clip(frac+1e-6,0.,1.)
        return (1-frac)*pg+frac*base

    def greedy_spot(self, pg, threshold=None):
        remain = np.maximum(0., CAP - pg.sum(axis=1))
        if threshold is None:
            threshold = np.quantile(remain*np.max(self.dev_rev, axis=1), .992)
        score = self.lo_rev*remain[:, None] + np.minimum(self.dev_rev*remain[:, None], threshold)
        order = np.argsort(-self.rate, axis=1)
        pw = np.zeros_like(score)
        m = np.zeros_like(score)
        balance = self.budget.copy()
        left = remain.copy()
        left_threshold = np.full(self.nv, threshold)
        seq = np.argsort(-score.max(axis=1))
        for segment in seq:
            for position in order[segment]:
                campaign = self.w[segment, position]
                if balance[campaign] <= 1e-10:
                    continue
                full_rev = self.avg_rev[segment,position]
                bonus = self.dev_rev[segment,position]
                low_rev = self.lo_rev[segment,position]
                discounted = max(balance[campaign]-left_threshold[segment],0.)/low_rev
                full = balance[campaign]/full_rev
                used = min(max(discounted, full), left[segment])
                extra = min(left_threshold[segment], used*bonus)
                balance[campaign] -= used*low_rev+extra
                left[segment] -= used
                left_threshold[segment] -= extra
                pw[segment,position] = used
                m[segment,position] = extra
                if left[segment] <= 1e-12:
                    break
        return pw, m

    def decisions(self, pg, pw, m):
        delivery, reach, md, mr, hd, hr = self.robust(pg)
        guard = 2e-11
        md += guard
        mr -= guard
        delivery -= guard*self.gn
        reach -= guard*self.gn
        pw = np.maximum(pw,0.)
        factor = np.minimum(1., np.maximum(0.,CAP-pg.sum(axis=1))/np.maximum(pw.sum(axis=1),1e-30))
        pw = pw * factor[:, None]
        m = np.clip(m*factor[:, None], 0., pw*self.dev_rev)
        h = np.minimum(self.budget, self.wsum(self.lo_rev*pw+m))
        x = m.sum(axis=1).max()
        obj = float(h.sum()-self.gamma*x)
        assert np.all(np.isfinite(h)) and np.isfinite(obj)
        assert (pg.sum(axis=1)+pw.sum(axis=1)).max() <= 1.+1e-10
        assert delivery.min() >= 0 and reach.min() >= 0
        assert min((delivery-self.demand).min(), (reach-self.reach).min()) > -1e-7
        return obj, dict(pg=pg.ravel(), pw=pw.ravel(), md=md.ravel(), mr=mr.ravel(),
                         m=m.ravel(), h=h, x=np.array([x]), hd=hd, hr=hr)


class Writer:
    def __init__(self, filename):
        self.filename = Path(filename)
        self.best = -np.inf
        self.values = None

    def save(self, result):
        objective, values = result
        if objective <= self.best:
            return False
        buf = io.BytesIO()
        np.savez_compressed(buf, **values)
        output = {'npz_base64': base64.b64encode(buf.getbuffer()).decode(), 'objective': objective}
        temporary = self.filename.with_name(self.filename.name + '.tmp')
        temporary.write_text(json.dumps(output,separators=(',', ':')))
        temporary.replace(self.filename)
        self.best = objective
        self.values = values
        log('Saved verified objective', f'{objective:.6f}')
        return True


class Matrix:
    def __init__(self):
        self.cols, self.rows, self.coefs = [], [], []
        self.bound = []
        self.num = 0

    def add(self, size, rhs, *terms):
        self.bound.append(np.broadcast_to(rhs, (size,)).astype(float))
        for col, val, row in terms:
            col, val, row = np.broadcast_arrays(col, val, row)
            self.rows.append((row.ravel()+self.num).astype(np.int32))
            self.cols.append(col.ravel().astype(np.int32))
            self.coefs.append(val.ravel().astype(float))
        self.num += size

    def convert(self, nvar):
        data = np.concatenate(self.coefs)
        rows = np.concatenate(self.rows)
        cols = np.concatenate(self.cols)
        matrix = sparse.coo_matrix((data, (rows,cols)), shape=(self.num,nvar)).tocsr()
        matrix.eliminate_zeros()
        return matrix, np.concatenate(self.bound)


class LinearModel:
    def __init__(self, inst):
        self.inst = inst
        self.nvar = 0
        self.low, self.high, self.cost = [], [], []

    def alloc(self, size, low=0., high=np.inf, cost=0.):
        idx = np.arange(self.nvar,self.nvar+size,dtype=np.int32)
        self.nvar += size
        for vec, vals in [(self.low,low),(self.high,high),(self.cost,cost)]:
            vec.append(np.broadcast_to(vals,(size,)).astype(float))
        return idx

    def build(self, incremental=False):
        inst = self.inst
        nv,j,k = inst.nv,inst.j,inst.k
        gs, ws = inst.g.size,inst.w.size
        grange = np.arange(gs,dtype=np.int32)
        wrange = np.arange(ws,dtype=np.int32)
        gsegment = np.repeat(np.arange(nv,dtype=np.int32),inst.ng)
        wsegment = np.repeat(np.arange(nv,dtype=np.int32),inst.nw)
        markets = np.arange(nv,dtype=np.int32)
        guarantees = np.arange(j,dtype=np.int32)
        spots = np.arange(k,dtype=np.int32)
        gd, gr = inst.gd, inst.gr
        dscale,rscale = DELIVERY_SCALE,REVENUE_SCALE
        n_piece = inst.slope.shape[1]
        if incremental:
            self.pg = pg = self.alloc(gs*n_piece,high=np.tile(np.diff(inst.knots),gs)).reshape(gs,n_piece)
            g_segment_rows = gsegment[:,None]
            g_campaign_rows = inst.gid[:,None]
            g_pair_rows = grange[:,None]
        else:
            self.pg = pg = self.alloc(gs,high=1.)
            g_segment_rows = gsegment
            g_campaign_rows = inst.gid
            g_pair_rows = grange
        self.p0 = p0 = self.alloc(ws,high=1.)
        self.p1 = p1 = self.alloc(ws,high=1.)
        md = self.alloc(gs,high=inst.dev_supply[gsegment]/dscale)
        mr = self.alloc(gs,high=(inst.slope[:,-1]+inst.offset[:,-1])[gsegment]/dscale)
        hd = self.alloc(j,high=inst.dev_supply.max()/dscale)
        hr = self.alloc(j,high=inst.max_reach_dev/dscale)
        x = self.x = self.alloc(1,high=inst.dev_rev.max()/rscale,cost=inst.gamma)
        h = self.h = self.alloc(k,high=inst.budget/rscale,cost=-1.)
        builder = Matrix()
        builder.add(nv,CAP,(pg,1.,g_segment_rows),(p0,1.,wsegment),(p1,1.,wsegment))
        xscale = .18
        bonus_row = builder.num
        builder.add(nv,0.,(p1,inst.dev_rev.ravel()/rscale/xscale,wsegment),(x,-1./xscale,markets))
        revenue_row = builder.num
        builder.add(k,0.,(h,1.,spots),(p0,-inst.lo_rev.ravel()/rscale,inst.wid),(p1,-inst.avg_rev.ravel()/rscale,inst.wid))
        norm = 1./np.sqrt(inst.gn/3.)
        delivery_row = builder.num
        builder.add(j,-(inst.demand+PAD)*norm/dscale,
                    (pg,-inst.mean_supply[g_segment_rows]*norm[g_campaign_rows]/dscale,g_campaign_rows),
                    (md,norm[inst.gid],inst.gid),(hd,gd*norm,guarantees))
        uncertainty_row = builder.num
        builder.add(gs,0.,(pg,inst.dev_supply[g_segment_rows]/dscale,g_pair_rows),
                    (md,-1.,grange),(hd[inst.gid],-1.,grange))
        reach_row = builder.num
        builder.add(j,-(inst.reach+PAD)*norm/dscale,
                    (mr,-norm[inst.gid],inst.gid),(hr,norm*gr,guarantees))
        pessimistic_rows = []
        if incremental:
            builder.add(gs,0.,(pg,-inst.slope[gsegment]/dscale,g_pair_rows),(mr,1.,grange))
            pessimistic_rows.append(builder.num)
            builder.add(gs,0.,(pg,-inst.lo_slope[gsegment]/dscale,g_pair_rows),(mr,1.,grange),(hr[inst.gid],-1.,grange))
        else:
            for piece in range(n_piece):
                builder.add(gs,inst.offset[gsegment,piece]/dscale,
                            (pg,-inst.slope[gsegment,piece]/dscale,grange),(mr,1.,grange))
                pessimistic_rows.append(builder.num)
                builder.add(gs,inst.lo_offset[gsegment,piece]/dscale,
                            (pg,-inst.lo_slope[gsegment,piece]/dscale,grange),(mr,1.,grange),(hr[inst.gid],-1.,grange))
        self.dual_metadata = (bonus_row, revenue_row, delivery_row, uncertainty_row, reach_row,
                              pessimistic_rows, xscale, norm)
        matrix,rhs = builder.convert(self.nvar)
        obj = np.concatenate(self.cost)
        lb = np.concatenate(self.low)
        ub = np.concatenate(self.high)
        return make_highs(matrix, rhs, obj, lb, ub)

    def upper_bound(self, row_dual):
        inst = self.inst
        bonus_row, revenue_row, delivery_row, uncertainty_row, reach_row, low_rows, xscale, norm = self.dual_metadata
        dual = np.maximum(-row_dual,0.)
        bonus = dual[bonus_row:bonus_row+inst.nv] / xscale
        bonus *= min(1., inst.gamma/max(1e-30,bonus.sum()))
        weight_rev = np.minimum(1.,dual[revenue_row:revenue_row+inst.k])
        delivery = dual[delivery_row:delivery_row+inst.j] * norm * REVENUE_SCALE / DELIVERY_SCALE
        reach = dual[reach_row:reach_row+inst.j] * norm * REVENUE_SCALE / DELIVERY_SCALE
        unc_del = dual[uncertainty_row:uncertainty_row+inst.g.size].reshape(inst.g.shape)
        unc_reach = sum(dual[row:row+inst.g.size] for row in low_rows).reshape(inst.g.shape)
        unc_del = np.minimum(unc_del*REVENUE_SCALE/DELIVERY_SCALE, delivery[inst.g])
        unc_reach = np.minimum(unc_reach*REVENUE_SCALE/DELIVERY_SCALE, reach[inst.g])
        unc_del *= np.minimum(1.,inst.gd*delivery/np.maximum(1e-30,inst.gsum(unc_del)))[inst.g]
        unc_reach *= np.minimum(1.,inst.gr*reach/np.maximum(1e-30,inst.gsum(unc_reach)))[inst.g]
        spot = np.maximum((weight_rev[inst.w]*inst.lo_rev).max(axis=1),
                          (weight_rev[inst.w]*inst.avg_rev-bonus[:,None]*inst.dev_rev).max(axis=1))
        marginal = ((delivery[inst.g]*inst.mean_supply[:,None]-unc_del*inst.dev_supply[:,None])[:,:,None]
                    + (reach[inst.g]-unc_reach)[:,:,None]*inst.slope[:,None,:]
                    + unc_reach[:,:,None]*inst.lo_slope[:,None,:]).reshape(inst.nv,-1)
        idx = np.argsort(-marginal,axis=1)
        width = np.diff(inst.knots)[idx % inst.slope.shape[1]]
        cumulative = np.cumsum(width,axis=1)
        width = np.maximum(0.,np.minimum(width,1.-cumulative+width))
        improvement = np.maximum(np.take_along_axis(marginal,idx,axis=1)-spot[:,None],0.)*width
        return float(spot.sum()+improvement.sum()+np.dot(1.-weight_rev,inst.budget)
                     -np.dot(delivery,inst.demand)-np.dot(reach,inst.reach))

    def candidate(self, vals, base):
        inst = self.inst
        pg = vals[self.pg]
        if pg.ndim == 2:
            pg = pg.sum(axis=1)
        pg = pg.reshape(inst.g.shape)
        p0 = np.maximum(vals[self.p0],0.).reshape(inst.w.shape)
        p1 = np.maximum(vals[self.p1],0.).reshape(inst.w.shape)
        report = inst.robust(pg)
        log('LP allocation max shortfalls', (inst.demand-report[0]).max(), (inst.reach-report[1]).max())
        pg = inst.repair(pg, base)
        if pg is not None:
            return inst.decisions(pg,p0+p1,p1*inst.dev_rev)
        return None


def make_highs(matrix, rhs, obj, lb, ub):
    lp = HighsLp()
    lp.num_row_, lp.num_col_ = matrix.shape
    lp.col_cost_,lp.col_lower_,lp.col_upper_ = obj,lb,ub
    lp.row_lower_,lp.row_upper_ = np.full(len(rhs),-np.inf),rhs
    lp.a_matrix_.format_ = MatrixFormat.kRowwise
    lp.a_matrix_.start_,lp.a_matrix_.index_,lp.a_matrix_.value_ = matrix.indptr,matrix.indices,matrix.data
    highs = _Highs()
    highs.setOptionValue('threads', 1)
    highs.passModel(lp)
    return highs


def optimize_spot(inst, pg, threshold, seconds, adjust=False, margin=.07):
    if adjust:
        delivery, reach, md, mr, hd, hr = inst.robust(pg)
        lower = np.maximum(pg-margin,0.)
        upper = np.minimum(pg+margin,1.)
    else:
        lower = pg
    remain = np.maximum(0., CAP-lower.sum(axis=1))
    possible = inst.wsum(inst.avg_rev*remain[:,None])
    capped = possible > inst.budget
    sorted_edges = np.argsort(-inst.rate,axis=1)
    has_cap = capped[np.take_along_axis(inst.w,sorted_edges,axis=1)]
    useful = np.ones(inst.w.shape, dtype=bool)
    useful[:,1:] = np.logical_and.accumulate(has_cap[:,:-1],axis=1)
    mask = np.zeros_like(useful)
    np.put_along_axis(mask, sorted_edges, useful, axis=1)
    seg, col = np.where(mask & (remain > 1e-11)[:,None])
    w = inst.w[seg,col]
    lo = inst.lo_rev[seg,col]/REVENUE_SCALE
    avg = inst.avg_rev[seg,col]/REVENUE_SCALE
    dev = inst.dev_rev[seg,col]/REVENUE_SCALE
    limited = np.flatnonzero((inst.dev_rev.max(axis=1)*remain) > threshold + 1e-12)
    limited_map = np.full(inst.nv,-1,dtype=np.int32)
    limited_map[limited] = np.arange(limited.size)
    extra = np.flatnonzero(limited_map[seg] >= 0)
    selected = np.flatnonzero(capped)
    spot_map = np.full(inst.k,-1,dtype=np.int32)
    spot_map[selected] = np.arange(selected.size)
    base_idx = np.flatnonzero(capped[w])
    aux_idx = np.flatnonzero(capped[w[extra]])
    campaign_row = np.arange(selected.size,dtype=np.int32)
    bonus_row = limited_map[seg[extra]]
    scale = REVENUE_SCALE
    nedge = seg.size
    nbonus = extra.size
    extra_var = nedge+np.arange(nbonus,dtype=np.int32)
    h_var = nedge+nbonus+campaign_row
    shift = capped[w]
    per_edge = avg.copy()
    per_edge[extra] = lo[extra]
    matrix_builder = Matrix()
    count = nedge+nbonus+selected.size
    if adjust:
        variation = guarantee_intervals(inst, lower, upper, hd, hr, count)
        alloc_idx, alloc_seg, alloc_pair, alloc_d, alloc_r, alloc_width, delivery_rhs, reach_rhs = variation
        matrix_builder.add(inst.nv,remain,(np.arange(nedge),1.,seg),(extra_var,1.,seg[extra]),(alloc_idx,1.,alloc_seg))
    else:
        matrix_builder.add(inst.nv,remain,(np.arange(nedge),1.,seg),(extra_var,1.,seg[extra]))
    matrix_builder.add(limited.size,threshold/scale,(extra_var,dev[extra],bonus_row))
    matrix_builder.add(selected.size,0.,(h_var,1.,campaign_row),
                       (base_idx,-per_edge[base_idx],spot_map[w[base_idx]]),
                       (extra_var[aux_idx],-avg[extra[aux_idx]],spot_map[w[extra[aux_idx]]]))
    cost = -np.concatenate([np.where(shift,0.,per_edge),np.where(shift[extra],0.,avg[extra]),np.ones(selected.size)])
    up = np.concatenate([remain[seg],remain[seg[extra]],inst.budget[selected]/scale])
    if adjust:
        alloc_j = inst.gid[alloc_pair]
        matrix_builder.add(inst.j,delivery_rhs,(alloc_idx,-alloc_d,alloc_j))
        matrix_builder.add(inst.j,reach_rhs,(alloc_idx,-alloc_r,alloc_j))
        count += alloc_idx.size
        cost = np.concatenate([cost,np.zeros(alloc_idx.size)])
        up = np.concatenate([up,alloc_width])
    mat,rhs = matrix_builder.convert(count)
    highs = make_highs(mat,rhs,cost,np.zeros(count),up)
    highs.setOptionValue('solver','ipm')
    highs.setOptionValue('run_crossover','on')
    highs.setOptionValue('time_limit',max(1.,seconds))
    highs.run()
    sol = highs.getSolution()
    if not sol.value_valid:
        return None
    val = np.maximum(np.array(sol.col_value),0.)
    if not np.all(np.isfinite(val)):
        return None
    if adjust:
        pg = lower + np.bincount(alloc_pair, weights=np.minimum(val[alloc_idx],alloc_width), minlength=inst.g.size).reshape(inst.g.shape)
        pg = inst.repair(pg, None)
        if pg is None:
            return None
    pw, m = np.zeros(inst.w.shape), np.zeros(inst.w.shape)
    pw[seg,col] = val[:nedge]
    m[seg,col] = val[:nedge]*dev*scale
    pw[seg[extra],col[extra]] += val[extra_var]
    m[seg[extra],col[extra]] = val[extra_var]*dev[extra]*scale
    m *= np.minimum(1.,threshold/np.maximum(m.sum(axis=1),1e-30))[:,None]
    return inst.decisions(pg,pw,m)


def guarantee_intervals(inst, lower, upper, hd, hr, start_index):
    shape = inst.g.shape
    d_pair = hd[inst.g]
    r_pair = hr[inst.g]
    points = np.empty((*shape,2*inst.knots.size), dtype=float)
    points[:,:,:inst.knots.size] = inst.knots
    points[:,:,inst.knots.size] = d_pair/inst.dev_supply[:,None]
    delta_slope = inst.slope-inst.lo_slope
    delta_offset = inst.offset-inst.lo_offset
    with np.errstate(divide='ignore',invalid='ignore'):
        crossing = (r_pair[:,:,None]-delta_offset[:,None,:])/delta_slope[:,None,:]
    points[:,:,inst.knots.size+1:] = np.clip(np.nan_to_num(crossing,nan=-1.),inst.knots[:-1],inst.knots[1:])
    np.clip(points,lower[:,:,None],upper[:,:,None],out=points)
    points.sort(axis=2)
    lo_p, hi_p = points[:,:,:-1],points[:,:,1:]
    width = hi_p-lo_p
    seg, target, interval = np.where(width > 1e-12)
    a = lo_p[seg,target,interval]
    b = hi_p[seg,target,interval]
    mid = (a+b)*.5
    piece = np.clip(np.searchsorted(inst.knots,mid,side='right')-1,0,inst.knots.size-2)
    d_slope = inst.mean_supply[seg]-inst.dev_supply[seg]*(mid*inst.dev_supply[seg] > d_pair[seg,target])
    midreach = inst.slope[seg,piece]*mid+inst.offset[seg,piece]
    lowreach = inst.lo_slope[seg,piece]*mid+inst.lo_offset[seg,piece]+r_pair[seg,target]
    r_slope = np.where(midreach <= lowreach,inst.slope[seg,piece],inst.lo_slope[seg,piece])
    lower_piece = np.clip(np.searchsorted(inst.knots,lower,side='right')-1,0,inst.knots.size-2)
    full_seg = np.arange(inst.nv)[:,None]
    lower_mid = inst.slope[full_seg,lower_piece]*lower+inst.offset[full_seg,lower_piece]
    lower_low = inst.lo_slope[full_seg,lower_piece]*lower+inst.lo_offset[full_seg,lower_piece]+r_pair
    base_delivery = inst.gsum(inst.mean_supply[:,None]*lower-np.maximum(0.,inst.dev_supply[:,None]*lower-d_pair))-inst.gd*hd
    base_reach = inst.gsum(np.minimum(lower_mid,lower_low))-inst.gr*hr
    return (start_index+np.arange(seg.size,dtype=np.int32),seg,seg*inst.ng+target,d_slope/DELIVERY_SCALE,
            r_slope/DELIVERY_SCALE,b-a,(base_delivery-inst.demand-PAD)/DELIVERY_SCALE,(base_reach-inst.reach-PAD)/DELIVERY_SCALE)


def solve_exact(instance, writer, base, method, stop):
    log('Starting global LP with', method)
    model = LinearModel(instance)
    highs = model.build(incremental=method=='ipm')
    highs.setOptionValue('solver', method)
    highs.setOptionValue('presolve', 'off')
    highs.setOptionValue('run_crossover','off')
    highs.setOptionValue('primal_feasibility_tolerance', 1e-6)
    highs.setOptionValue('dual_feasibility_tolerance', 1e-6)
    highs.setOptionValue('ipm_optimality_tolerance', 1e-8)
    highs.setOptionValue('time_limit', max(1., stop-time.monotonic()))
    highs.run()
    info = highs.getInfo()
    log('LP result', highs.getModelStatus(), 'objective', -info.objective_function_value*REVENUE_SCALE)
    sol = highs.getSolution()
    bound = np.inf
    if sol.dual_valid:
        trial_bound = model.upper_bound(np.array(sol.row_dual))
        if np.isfinite(trial_bound):
            bound = trial_bound
            log('Upper bound from projected LP dual', bound)
    if sol.value_valid:
        vals = np.array(sol.col_value)
        if np.all(np.isfinite(vals)):
            result = model.candidate(vals, base)
            if result is not None:
                writer.save(result)
    return bound


def polish(instance, writer, seconds, adjust, margin=.07):
    if seconds < 2. or writer.values is None:
        return
    pg = writer.values['pg'].reshape(instance.g.shape)
    threshold = writer.values['x'][0]
    result = optimize_spot(instance, pg, threshold, seconds, adjust=adjust, margin=margin)
    if result is not None:
        writer.save(result)


def run(filename, output, seconds):
    deadline = START+seconds
    instance = Instance(filename)
    writer = Writer(output)
    base = instance.baseline()
    if base is not None:
        pw,m = instance.greedy_spot(base)
        writer.save(instance.decisions(base,pw,m))

    def remaining():
        return deadline-time.monotonic()

    if remaining() < 22.:
        return
    first_cap = 425. if remaining() >= 1250. else 135.
    first_time = min(first_cap, .85*remaining()-15.)
    bound = solve_exact(instance, writer, base, 'pdlp', time.monotonic()+first_time)
    polish(instance, writer, min(10.,remaining()-12.), False)
    if bound-writer.best <= .2:
        return
    if remaining() >= 100.:
        polish(instance, writer, min(115.,remaining()*.45), True, margin=.065)
    if remaining() >= 205.:
        more = min(1750.,remaining()-max(55.,.13*remaining()))
        bound = min(bound, solve_exact(instance, writer, base, 'ipm', time.monotonic()+more))
        if bound-writer.best <= 2.:
            return
    if remaining() >= 190. and bound-writer.best > 25.:
        bound = min(bound, solve_exact(instance, writer, base, 'pdlp', time.monotonic()+max(60.,remaining()-160.)))
    if bound-writer.best > 2.:
        polish(instance, writer, min(120.,remaining()-25.), True, margin=.045)
        polish(instance, writer, min(8.,remaining()-11.), False)


if __name__ == '__main__':
    run(sys.argv[1], sys.argv[2], EXECUTION_SECONDS)
