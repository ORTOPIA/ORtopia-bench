import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
STOP = START + max(0.5, SECONDS - min(22.0, max(2.0, SECONDS * .035)))
for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
            'NUMEXPR_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[key] = '1'

import hashlib
import json
import math
import warnings
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse as sp
from scipy.optimize import linprog, OptimizeWarning

try:
    import osqp
except ImportError:
    osqp = None

warnings.filterwarnings('ignore', category=OptimizeWarning)


def remaining():
    return STOP - time.monotonic()


def main():
    infile = Path(sys.argv[1])
    outfile = Path(sys.argv[2])
    raw = infile.read_bytes()
    data = json.loads(raw, parse_float=Decimal)
    rows = data['rows']
    n = len(rows)
    ix = np.arange(n)
    vf = [Fraction(r['volume']) for r in rows]
    bf = [Fraction(r['cost_share']) for r in rows]
    vol = np.array(list(map(float, vf)))
    b = np.array(list(map(float, bf)))
    f = np.array([float(Fraction(r['f'])) for r in rows])
    p, d, p2, d2, m = np.array([[float(Fraction(s)) for s in r['moments']] for r in rows]).T
    terms = data.get('pooled_terms', {})
    floor_f = Fraction(terms.get('supplier_floor', '3/100'))
    site_f = Fraction(terms.get('site_cap', '13/100'))
    cap_f = Fraction(data.get('mean_share_cap', '1/2'))
    gap_f = Fraction(data.get('max_gap', '1/10'))
    floor, site_cap, cap, gap = map(float, (floor_f, site_f, cap_f, gap_f))
    edge_list = [(int(i), int(j)) for i, j in data['edges']]
    ei, ej = np.asarray(edge_list, dtype=int).reshape(-1, 2).T
    ne = len(ei)

    def groups(key):
        tab = defaultdict(list)
        for i, row in enumerate(rows):
            tab[row[key]].append(i)
        return [np.asarray(g) for g in tab.values() if len(g) >= 2]

    sku_groups = groups('sku')
    site_groups = groups('site')
    mi = [np.repeat(np.arange(ne), 2)]
    mj = [np.column_stack((ei, ej)).ravel()]
    mv = [np.tile([1., -1.], ne)]
    lower = [-gap] * ne
    upper = [gap] * ne
    for g, l, u in ([(ix, -np.inf, cap - np.dot(vol, b) / vol.sum())] +
                    [(g, floor, np.inf) for g in sku_groups] +
                    [(g, -np.inf, site_cap) for g in site_groups]):
        mi.append(np.full(len(g), len(lower)))
        mj.append(g)
        mv.append(vol[g] / vol[g].sum())
        lower.append(l)
        upper.append(u)
    C = sp.csr_matrix((np.concatenate(mv), (np.concatenate(mi), np.concatenate(mj))),
                      shape=(len(lower), n))
    lower, upper = np.array(lower), np.array(upper)
    pos, neg = np.isfinite(upper), np.isfinite(lower)
    A = sp.vstack([C[pos], -C[neg]], format='csr')
    rhs = np.r_[upper[pos], -lower[neg]]
    pad = 4.e-8
    yl, yu = -b + pad, 1. - b - pad
    rhs0 = rhs - pad

    def lin(c, mat, rr, bounds, lim, method='highs-ipm'):
        opts = {'time_limit': max(.05, lim), 'threads': 2,
                'primal_feasibility_tolerance': 1e-8,
                'dual_feasibility_tolerance': 1e-8}
        return linprog(c, A_ub=mat, b_ub=rr, bounds=bounds, method=method, options=opts)

    anchor = np.full(n, min(floor + .008, (floor + site_cap) * .5,
                            cap - np.dot(vol, b) / vol.sum() - .001))
    if (np.max(A @ anchor - rhs) > -1e-5 or np.min(anchor - yl) < 1e-5
            or np.min(yu - anchor) < 1e-5):
        # Find a point with slack simultaneously in the group, edge, and box rows.
        I = sp.eye(n, format='csr')
        am = sp.vstack([A, I, -I], format='csr')
        ar = np.r_[rhs, yu + pad, -yl + pad]
        am = sp.hstack([am, np.ones((len(ar), 1))], format='csr')
        out = lin(np.r_[np.zeros(n), -1.], am, ar,
                  [(None, None)] * n + [(None, .01)], min(45., max(2., remaining() * .25)))
        if out.x is None or out.x[-1] < 2e-10:
            out = lin(np.r_[np.zeros(n), -1.], am, ar,
                      [(None, None)] * n + [(None, .01)], max(1., min(90., remaining() * .6)),
                      method='highs-ds')
        if out.x is None or out.x[-1] <= 0:
            raise RuntimeError('Could not find a feasible point with slack')
        anchor = out.x[:n]
        if out.x[-1] < 10 * pad:
            pad = max(1e-11, out.x[-1] * .05)
            yl, yu = -b + pad, 1. - b - pad
            rhs0 = rhs - pad
    anchor_slacks = rhs0 - A @ anchor

    # Scale the wholesale calculations in price units to avoid ill-conditioned powers.
    sig = np.sqrt(np.maximum(0., d2 - d*d))
    beta = p2 / (4*p*p)
    covdet = np.maximum(0., p2*d2 - m*m)
    U = .5 * (1. + (m*d - sig*np.sqrt(covdet)) / (d2*p))
    fl = f / p
    mh = m / (2*p)

    def response(g, grad=False, inds=None, steps=36):
        if inds is None:
            ff, uu, ss, bb, dd, mm, pp = fl, U, sig, beta, d, mh, p
        else:
            ff, uu, ss, bb, dd, mm, pp = (a[inds] for a in (fl, U, sig, beta, d, mh, p))
        t = 1. - np.clip(g, 0., 1.)
        a_u = .5 - uu
        h_u2 = np.maximum(1e-30, bb - a_u*a_u)
        h_u = np.sqrt(h_u2)
        q_u = dd + ss*a_u/h_u
        l_u = ss*bb/(h_u*h_u2)
        active = t*q_u < (uu-ff)*l_u
        lo, hi = ff, uu
        for _ in range(steps):
            mid = (lo + hi) * .5
            a = .5 - mid
            h2 = np.maximum(1e-30, bb - a*a)
            h = np.sqrt(h2)
            q = dd + ss*a/h
            l = ss*bb/(h*h2)
            go = t*q > (mid-ff)*l
            lo = np.where(go, mid, lo)
            hi = np.where(go, hi, mid)
        w = np.where(t == 0., ff, (lo+hi)*.5)
        a = .5 - w
        h2 = np.maximum(1e-30, bb - a*a)
        h = np.sqrt(h2)
        # Subtract the value at U, where the profit is mathematically zero.
        profit = (uu-w) * (dd + ss*(a+a_u)/(h+h_u))
        val = np.where(active, pp*t*profit, 0.)
        if not grad:
            return val
        q = dd + ss*a/h
        l = ss*bb/(h*h2)
        k = 1. + t - 3.*(w-ff)*a/h2
        slope = pp*(-profit + t*q*q/(l*k))
        return val, np.where(active, slope, 0.)

    # Export on a fixed decimal lattice, with an exact feasibility certificate.
    lattice = 10**14
    cert_scale = 10**22
    b_units = [(z.numerator*cert_scale)//z.denominator for z in bf]
    gap_units = (gap_f.numerator*cert_scale)//gap_f.denominator
    dc = cert_scale // lattice
    glob_weights = [(z.numerator, z.denominator) for z in vf]

    def certify(ticks):
        if min(ticks) < 0 or max(ticks) > lattice:
            return False
        yy = [t*dc-u for t, u in zip(ticks, b_units)]
        if any(abs(yy[i]-yy[j])+1 > gap_units for i, j in edge_list):
            return False
        if sum((a*(t*dc))//q for t, (a, q) in zip(ticks, glob_weights)) < 0:
            return False
        cap_up = (cap_f.numerator*cert_scale)//cap_f.denominator
        if sum(-((-a*(t*dc-cap_up))//q) for t, (a, q) in zip(ticks, glob_weights)) > 0:
            return False
        flo = -((-floor_f.numerator*cert_scale)//floor_f.denominator)
        sit = (site_f.numerator*cert_scale)//site_f.denominator
        for g in sku_groups:
            total = 0
            for i in g.tolist():
                a, q = glob_weights[i]
                total += a*(yy[i]-1-flo)//q
            if total < 0:
                return False
        for g in site_groups:
            total = 0
            for i in g.tolist():
                a, q = glob_weights[i]
                total -= (-a*(yy[i]-sit))//q
            if total > 0:
                return False
        return True

    def repair(y):
        err = A @ y - rhs0
        s = max(float(np.max(err / np.maximum(1e-14, anchor_slacks))),
                float(np.max((yl-y) / np.maximum(1e-14, anchor-yl))),
                float(np.max((y-yu) / np.maximum(1e-14, yu-anchor))), 0.)
        if s > 0.:
            lam = min(1., (s + 1e-10)/(1. + s))
            return (1.-lam)*y + lam*anchor
        return y.copy()

    ident = {'problem_id': data['problem_id'], 'instance_id': data['instance_id'],
             'instance_sha256': hashlib.sha256(raw).hexdigest()}
    best_y, best_val = anchor.copy(), -np.inf

    def save(y):
        nonlocal best_y, best_val
        if not np.all(np.isfinite(y)):
            return False
        y = repair(y)
        if response(y+b, steps=29).sum() <= best_val + 1e-7:
            return False
        ticks = np.rint((y+b)*lattice).astype(np.int64).tolist()
        if not certify(ticks):
            for lam in (1e-6, 1e-4, .01, 1.):
                yp = (1.-lam)*y + lam*anchor
                ticks = np.rint((yp+b)*lattice).astype(np.int64).tolist()
                if certify(ticks):
                    break
            else:
                return False
        gam = np.asarray(ticks, dtype=float)/lattice
        value = float(response(gam, steps=47).sum())
        if value <= best_val + 1e-7:
            return False
        sol = dict(ident, decisions=[str(t)+'/'+str(lattice) for t in ticks])
        temp = outfile.with_name(outfile.name + '.tmp')
        temp.write_text(json.dumps(sol, separators=(',', ':'))+'\n', encoding='utf-8')
        os.replace(temp, outfile)
        best_y, best_val = gam-b, value
        return True

    if not save(anchor):
        raise RuntimeError('Could not certify the initial contracts')
    if remaining() < 2:
        return

    # A grid serves both the separable relaxations and graduated smoothing.
    N = 240
    tab = np.empty((n, N+1))
    grid = np.linspace(0., 1., N+1)
    for k in range(0, n, 384):
        ids = ix[k:k+384, None]
        tab[k:k+384] = response(grid[None, :], inds=ids, steps=31)
    area = np.zeros_like(tab)
    area[:, 1:] = np.cumsum((tab[:, :-1]+tab[:, 1:])*(.5/N), axis=1)
    unit = max(1., np.median(np.max(tab, axis=1)))
    tab /= unit
    area /= unit
    row_scale = np.clip(np.max(tab, axis=1), .08, 40.)
    D = 12.*row_scale

    def pl(g, integ=False, inds=ix):
        x = np.clip(g, 0., 1.)*N
        k = np.minimum(x.astype(np.int32), N-1)
        t = x-k
        v = tab[inds, k]
        dv = (tab[inds, k+1]-v)*t
        if integ:
            return area[inds, k]+t*(v+.5*dv)/N
        return v+dv

    def merit(y, delta, grad=False):
        g = y+b
        if delta > 0.:
            v = (pl(g+delta, True)-pl(g-delta, True))/(2.*delta)
            if grad:
                return v.sum(), (pl(g+delta)-pl(g-delta))/(2.*delta)
            return v.sum()
        if grad:
            v, s = response(g, True, steps=31)
            return v.sum()/unit, s/unit
        return response(g, steps=30).sum()/unit

    qp = None
    if osqp is not None and remaining() > 3:
        try:
            qp = osqp.OSQP()
            M = sp.vstack([C, sp.eye(n, format='csr')], format='csc')
            qp.setup(P=sp.diags(D, format='csc'), q=-D*anchor, A=M,
                     l=np.r_[lower+pad, yl], u=np.r_[upper-pad, yu],
                     verbose=False, eps_abs=1.3e-7, eps_rel=2e-8,
                     max_iter=1800, check_termination=25, adaptive_rho=True,
                     time_limit=max(.1, min(2., remaining()*.2)))
        except Exception:
            qp = None

    def improve(y, delta, limit, nit=100, initial=.65):
        y = repair(y)
        end = min(STOP, time.monotonic()+limit)
        step = initial
        old = None
        for it in range(nit):
            if time.monotonic() >= end:
                break
            val, g = merit(y, delta, True)
            if old is not None:
                ds = y-old[0]
                dg = old[1]-g
                sy = np.dot(ds, dg)
                if sy > 1e-15:
                    step = np.clip(np.dot(D*ds, ds)/sy, .12, 6.)
                else:
                    step = min(5., step*1.4)
            if qp is not None:
                qp.update(q=-D*y-step*g)
                rr = qp.solve()
                if rr.x is None or not np.all(np.isfinite(rr.x)):
                    break
                target = repair(rr.x)
            else:
                res = lin(-g, A, rhs0, list(zip(yl, yu)), min(5., max(.1, end-time.monotonic())))
                if res.x is None:
                    break
                target = repair(res.x)
            dy = target-y
            pred = np.dot(dy, g)
            if np.max(np.abs(dy)) < 7e-7:
                break
            old = (y, g)
            alpha = 1.
            new = y
            for _ in range(19):
                test = y+alpha*dy
                if merit(test, delta) > val + max(2e-10, 1e-4*alpha*pred):
                    new = test
                    break
                alpha *= .5
            if new is y:
                if step > .15 and qp is not None:
                    old = None
                    step *= .25
                    continue
                break
            y = new
            if it % 12 == 0:
                save(y)
        save(y)
        return y

    # Construct the upper hull of the sampled profit over each allowed interval.
    # The LP adds only the supporting segments that are needed at its iterates.
    def hull_start(center, radius, seconds, weights=None):
        end = min(STOP, time.monotonic()+seconds)
        if radius is None:
            l, u = yl.copy(), yu.copy()
        else:
            l, u = np.maximum(yl, center-radius), np.minimum(yu, center+radius)
        if weights is None:
            weights = np.ones(n)
        gx = b[:, None]+l[:, None]+(u-l)[:, None]*np.linspace(0., 1., 33)
        vv = pl(gx, inds=ix[:, None])
        hx = np.empty_like(gx)
        hs = np.full_like(gx, -np.inf)
        hc = np.zeros_like(gx)
        cnt = np.empty(n, dtype=int)
        for i in range(n):
            yy = vv[i].tolist()
            st = []
            for k, v in enumerate(yy):
                while len(st) >= 2:
                    a, j = st[-2:]
                    if (yy[j]-yy[a])*(k-j) > (v-yy[j])*(j-a)+1e-13:
                        break
                    st.pop()
                st.append(k)
            q = len(st)-1
            xx = np.linspace(l[i], u[i], 33)[st]
            zz = vv[i, st]
            sl = np.diff(zz)/np.maximum(1e-15, np.diff(xx))
            hs[i, :q] = sl
            hc[i, :q] = zz[:-1]-sl*xx[:-1]
            hx[i, :q] = xx[1:]
            hx[i, q:] = np.inf
            cnt[i] = q
        base = sp.hstack([A, sp.csr_matrix((A.shape[0], n))], format='csr')
        take = np.zeros_like(hs, dtype=bool)
        for j in (0, 1, 2, 3):
            take[ix, ((cnt-1)*j)//3] = True
        mid = np.sum(hx < center[:, None], axis=1)
        take[ix, np.minimum(mid, cnt-1)] = True
        bounds = list(zip(l, u)) + list(zip(np.zeros(n), np.max(vv, axis=1)+1e-9))
        obj = np.r_[np.zeros(n), -weights]
        candidates = []
        for iteration in range(9):
            if end-time.monotonic() < .4:
                break
            ri, ci = np.nonzero(take)
            ar = np.arange(len(ri))
            cuts = sp.csr_matrix((np.r_[-hs[ri, ci], np.ones(len(ri))],
                                  (np.r_[ar, ar], np.r_[ri, ri+n])), shape=(len(ri), 2*n))
            sol = lin(obj, sp.vstack([base, cuts], format='csr'), np.r_[rhs0, hc[ri, ci]],
                      bounds, max(.1, end-time.monotonic()))
            if sol.x is None:
                break
            y = sol.x[:n]
            save(y)
            candidates.append((merit(y, 0.), y.copy()))
            k = np.minimum(np.sum(hx < y[:, None], axis=1), cnt-1)
            excess = sol.x[n:] - (hs[ix, k]*y + hc[ix, k])
            add = (excess > 2e-6) & ~take[ix, k]
            if not np.any(add):
                break
            take[ix[add], k[add]] = True
        candidates.sort(key=lambda z: z[0], reverse=True)
        result = [z[1] for z in candidates[:2]]
        if candidates and np.max(np.abs(candidates[-1][1]-candidates[0][1])) > .01:
            result.append(candidates[-1][1])
        return result

    # Start with smoothed profit to move markets through the zero-profit kink.
    if remaining() > 3:
        y = anchor.copy()
        for delta in (.11, .055, .022, .007, 0.):
            if remaining() < 2:
                break
            y = improve(y, delta, min(16., .12*remaining()), nit=60)
    if remaining() > 12:
        starts = hull_start(best_y, None, min(115., .22*remaining()))
        for y in starts:
            if remaining() < 4:
                break
            y = improve(y, .013, min(18., .09*remaining()), nit=65)
            improve(y, 0., min(30., .15*remaining()), nit=130)

    rng = np.random.default_rng(78951)
    radii = [.055, .12, .027, .20, .080, .035, .16, .05, .24, .018, .10, .032]
    stale = 0
    for trial, r in enumerate(radii):
        if remaining() < 9 or stale >= 6:
            break
        base_value = best_val
        center = best_y.copy()
        if trial % 3 == 1:
            # Different starting points expose profitable changes in activation.
            delta = min(.16, r*.75)
            y = improve(center, delta, min(25., remaining()*.09), nit=85, initial=1.4)
            y = improve(y, delta*.29, min(16., remaining()*.08), nit=65)
            improve(y, 0., min(26., remaining()*.09), nit=110)
        wt = None
        if trial >= 3 and trial % 3 != 2:
            wt = np.exp(rng.normal(0., .10 if trial < 8 else .19, n))
        for j, y in enumerate(hull_start(center, r, min(65., remaining()*.19), wt)):
            if remaining() < 4:
                break
            if j == 0 and trial % 2 == 0:
                y = improve(y, min(.013, r*.2), min(14., remaining()*.07), nit=55)
            improve(y, 0., min(30., remaining()*.10), nit=130)
        stale = stale+1 if best_val <= base_value+max(.01, abs(base_value)*1e-7) else 0

    if remaining() > 2:
        improve(best_y, 0., min(90., remaining()), nit=550, initial=.4)
    print('Objective: {:.12f}'.format(best_val), file=sys.stderr)


if __name__ == '__main__':
    main()
