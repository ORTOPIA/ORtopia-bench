import os
import sys
import time
import json
import io
import base64
from pathlib import Path

for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
            'BLIS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
import gurobipy as gp
from gurobipy import GRB


def main():
    start = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = start + max(1, seconds - min(40, max(7, seconds * .025)))
    path = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2])
    meta = json.loads(path.read_text(encoding='utf-8'))
    with np.load(path.parent / 'data.npz', allow_pickle=False) as data:
        allowed = data['allowed'].astype(np.int64)
        coords = data['bases'].copy()
        rate = data['rate'].copy()
        travel = (data['distance'] * rate[:, None] / meta['speed']).ravel()
        work = (data['service'] * rate[:, None]).ravel()
        t = data['stilde'].ravel().copy()
    n, s = allowed.shape
    J = len(coords)
    F, Q = int(meta['fleet']), int(meta['max_bases'])
    eps = float(meta['epsilon'])
    rmax = 1.0 - 1e-8
    rng = np.random.default_rng(meta['seed'])
    N = n * s
    jj = allowed.ravel()
    row = np.arange(n) * s
    ii = np.repeat(np.arange(n), s)
    aa = rate[ii]
    pp = aa * t
    bb = pp * t
    cc = pp * bb
    em = np.column_stack((aa, pp, bb, work))
    groups = [np.flatnonzero(jj == j) for j in range(J)]
    lix = np.zeros(N, dtype=np.int64)
    matrices = []
    for g in groups:
        lix[g] = np.arange(g.size)
        p = pp[g]
        # Only the earlier request supplies the duration in a cross term.
        k = 2.0 * (p[:, None] * p) * np.where(ii[g, None] < ii[g], t[g, None], t[g])
        np.fill_diagonal(k, 0.0)
        matrices.append(k)
    geo = np.linalg.norm(coords[:, None] - coords[None, :], axis=-1)
    near = np.exp(-np.minimum(40, (travel.reshape(n, s) / rate[:, None] -
                                      (travel.reshape(n, s) / rate[:, None]).min(axis=1)[:, None]) /
                                   max(.001, np.median(np.ptp(travel.reshape(n, s) / rate[:, None], axis=1)) * .19)))
    near = (near / near.sum(axis=1)[:, None]).ravel()
    pa = np.array([aa[g] @ near[g] for g in groups])
    pr = np.array([pp[g] @ near[g] for g in groups])
    pb = np.array([bb[g] @ near[g] for g in groups])
    ar0 = pa / np.maximum(pr, 1e-12)
    br0 = pb / np.maximum(pr, 1e-12)
    best = None
    elite = {}
    out.parent.mkdir(parents=True, exist_ok=True)

    def native(edges, drones):
        a = np.zeros(J)
        r = np.zeros(J)
        b = np.zeros(J)
        c = np.zeros(J)
        w = np.zeros(J)
        base = jj[edges]
        for j in range(J):
            e = edges[base == j]
            p = pp[e]
            pt = bb[e]
            a[j], r[j], b[j], w[j] = aa[e].sum(), p.sum(), pt.sum(), work[e].sum()
            c[j] = cc[e].sum() + 2.0 * p @ (np.cumsum(pt) - pt)
        if (w > drones - eps + 1e-9).any() or (r >= 1).any() or np.any(drones[base] == 0):
            return None
        u1 = b / (1 - r)
        u2 = c / (4 - r*r)
        val = float(travel[edges].sum() + .5 * a @ (u2 + (drones == 1)*u1))
        return val, u1, u2, a, r, b, c

    def remember(edges, drones):
        nonlocal best
        if (np.any(drones < 0) or np.any(drones > 2) or drones.sum() != F or
                np.count_nonzero(drones) > Q or np.any(edges // s != np.arange(n))):
            return None
        q = native(edges, drones)
        if q is None:
            return None
        val, u1, u2 = q[:3]
        entry = (val, edges.copy(), drones.copy())
        key = (drones > 0).tobytes()
        if key not in elite or val < elite[key][0] - 1e-10:
            elite[key] = entry
            if len(elite) > 24:
                del elite[max(elite, key=lambda k: elite[k][0])]
        if best is None or val < best[0] - 1e-10:
            best = entry
            f = io.BytesIO()
            np.savez_compressed(f, choice=jj[edges].astype(np.int64), opened=drones > 0,
                                drones=drones.astype(np.int64), native_u1=u1, native_u2=u2)
            doc = {'npz_base64': base64.b64encode(f.getvalue()).decode('ascii'),
                   'objective': val / float(rate.sum())}
            tmp = out.with_name(out.name + '.tmp')
            tmp.write_text(json.dumps(doc, separators=(',', ':'), allow_nan=False), encoding='utf-8')
            os.replace(tmp, out)
        return val

    def costs(m, c):
        a, r, b, w = np.moveaxis(m, -1, 0)
        r = np.maximum(0, r)
        h = .5 * np.maximum(a, 0) * np.maximum(c, 0) / (4 - np.minimum(r, 1)**2)
        h = np.where((r <= rmax + 1e-10) & (w <= 2 - eps + 1e-9), h, np.inf)
        z = .5 * np.maximum(a, 0) * np.maximum(b, 0) / np.maximum(1 - r, 1e-12)
        z = np.where(w <= 1 - eps + 1e-9, z, np.inf)
        return h, z

    def local(edges, drones, until, shake=0):
        e = edges.copy()
        on = drones > 0
        ones = 2 * int(on.sum()) - F
        hvec = np.zeros(N)
        m = np.zeros((J, 4))
        c = np.zeros(J)
        for j in np.flatnonzero(on):
            g = groups[j]
            cur = e[jj[e] == j]
            k = matrices[j]
            hvec[g] = k[:, lix[cur]].sum(axis=1)
            m[j] = em[cur].sum(axis=0)
            c[j] = cc[cur].sum() + .5 * hvec[cur].sum()
        js = np.arange(J)
        ei = np.arange(N)
        active = on[jj]

        def update(old, new):
            for sign, arr in ((-1, old), (1, new)):
                for edge in arr:
                    j = jj[edge]
                    c[j] += sign * (cc[edge] + hvec[edge])
                    m[j] += sign * em[edge]
                    hvec[groups[j]] += sign * matrices[j][lix[edge]]
            e[ii[new]] = new

        def order_cost(z):
            order = np.argsort(z, kind='stable')
            finite = int(np.isfinite(z).sum())
            pref = np.r_[0., np.cumsum(np.where(np.isfinite(z[order]), z[order], 0.))]
            rank = np.empty(J, dtype=np.int64)
            rank[order] = js
            left = np.minimum(rank[:, None], rank)
            right = np.maximum(rank[:, None], rank)
            zsafe = np.where(np.isfinite(z), z, 0.)
            table = []
            for k in (ones, ones-1, ones-2):
                if k < 0:
                    table.append(np.full((J, J), np.inf))
                    continue
                end = k + (left < k)
                end = end + (right < end)
                v = (pref[np.minimum(end, J)] - np.where(rank[:, None] < end, zsafe[:, None], 0.)
                     - np.where(rank < end, zsafe, 0.))
                table.append(np.where(end <= finite, v, np.inf))
            return order, pref[min(ones, J)], table

        def extra(j, k, znew, wnew, tables):
            zero, one, two = tables
            return np.minimum(np.minimum(zero[j, k], one[j, k] + np.minimum(znew, wnew)),
                              two[j, k] + znew + wnew)

        best_local = None
        step = 0
        while time.monotonic() < until:
            hb, zb = costs(m, c)
            zb[~on] = np.inf
            order, current_penalty, tables = order_cost(zb)
            if np.count_nonzero(np.isfinite(zb)) < ones or not np.isfinite(hb).all():
                break
            d = 2 * on.astype(np.int64)
            d[order[:ones]] = 1
            value = float(travel[e].sum() + hb.sum() + current_penalty)
            if best_local is None or value < best_local[0] - 1e-10:
                best_local = (value, e.copy(), d.copy())
            src = jj[e]
            hr, zr = costs(m[src] - em[e], c[src] - cc[e] - hvec[e])
            hd, zd = costs(m[jj] + em, c[jj] + cc + hvec)
            si = src[ii]
            dv = (travel - travel[e[ii]] + hr[ii] + hd - hb[si] - hb[jj] +
                  extra(si, jj, zr[ii], zd, tables) - current_penalty)
            ok = active & (si != jj)
            dv[~ok] = np.inf
            k = int(np.argmin(dv))
            if step < shake:
                good = np.flatnonzero(np.isfinite(dv))
                if good.size:
                    count = min(good.size, int(rng.integers(14, 80)))
                    top = good[np.argpartition(dv[good], count-1)[:count]]
                    k = int(rng.choice(top))
                    update(e[ii[k:k+1]].copy(), ei[k:k+1])
                    step += 1
                    continue
                step = shake
            if dv[k] < -1e-9:
                update(e[ii[k:k+1]].copy(), ei[k:k+1])
                step += 1
                continue

            # Check exchanges and two-request transfers between the same two bases.
            offers = np.flatnonzero(ok)
            codes = si[offers] * J + jj[offers]
            ix = np.argsort(codes, kind='stable')
            bounds = np.searchsorted(codes[ix], np.arange(J*J + 1))
            offers = offers[ix]
            chosen = None
            gain = -1e-9
            pairs = [(j, k) for j in np.flatnonzero(on) for k in np.flatnonzero(on) if j < k]
            rng.shuffle(pairs)
            for j, k in pairs:
                if time.monotonic() >= until:
                    break
                q1, q2 = j*J+k, k*J+j
                left = offers[bounds[q1]:bounds[q1+1]]
                right = offers[bounds[q2]:bounds[q2+1]]
                for typ, a, b in ((0, left, right), (1, left, left), (1, right, right)):
                    if not len(a) or not len(b) or (typ and len(a) < 2):
                        continue
                    jj0, kk0 = int(si[a[0]]), int(jj[a[0]])
                    if typ:
                        if len(a) > 38:
                            rough = (travel[a] - travel[e[ii[a]]] + hr[ii[a]] + hd[a]
                                     + .15 * np.minimum(zd[a], 1e3))
                            a = a[np.argsort(rough, kind='stable')[:38]]
                        x, y = np.triu_indices(len(a), 1)
                        a, b = a[x], a[y]
                    else:
                        a, b = a[:, None], b[None, :]
                    oa, ob = e[ii[a]], e[ii[b]]
                    ka, kb = matrices[jj0], matrices[kk0]
                    da, db = cc[a] + hvec[a], cc[b] + hvec[b]
                    doa, dob = cc[oa] + hvec[oa], cc[ob] + hvec[ob]
                    if typ:
                        v = em[oa] + em[ob]
                        u = em[a] + em[b]
                        hj, zj = costs(m[jj0] - v, c[jj0]-doa-dob+ka[lix[oa], lix[ob]])
                        hk, zk = costs(m[kk0] + u, c[kk0]+da+db+kb[lix[a], lix[b]])
                    else:
                        hj, zj = costs(m[jj0]-em[oa]+em[b], c[jj0]-doa+db-ka[lix[oa], lix[b]])
                        hk, zk = costs(m[kk0]-em[ob]+em[a], c[kk0]-dob+da-kb[lix[ob], lix[a]])
                    v = (travel[a]+travel[b]-travel[oa]-travel[ob]+hj+hk-hb[jj0]-hb[kk0]
                         + extra(jj0, kk0, zj, zk, tables)-current_penalty)
                    z = int(np.argmin(v))
                    if v.flat[z] < gain:
                        gain = float(v.flat[z])
                        if typ:
                            chosen = np.array([a[z], b[z]], dtype=np.int64)
                        else:
                            x, y = np.unravel_index(z, v.shape)
                            chosen = np.array([a[x, 0], b[0, y]], dtype=np.int64)
            if chosen is None:
                break
            update(e[ii[chosen]].copy(), chosen)
            step += 1
        if best_local is not None:
            remember(best_local[1], best_local[2])
            return best_local
        return None

    def solve(center, neighborhood, duration, variant=0, force=None):
        end = min(deadline, time.monotonic() + duration)
        if end - time.monotonic() < .65:
            return []
        model = gp.Model()
        model.Params.OutputFlag = 0
        model.Params.Threads = 2
        model.Params.MIPGap = .00012
        model.Params.Seed = int(rng.integers(1, 2000000000))
        model.Params.FeasibilityTol = 1e-8
        if center is None:
            model.Params.MIPFocus = 1
        if center is not None and neighborhood is not None:
            inside = np.isin(jj, neighborhood)
            movable = inside[center[1]]
            free = inside & movable[ii]
            lb = np.zeros(N)
            lb[center[1][~movable]] = 1
            ub = np.maximum(lb, free)
            fixed_bases = ~np.isin(np.arange(J), neighborhood)
        else:
            lb, ub = 0., 1.
            fixed_bases = np.zeros(J, dtype=bool)
        dl = np.zeros((2, J))
        du = np.ones((2, J))
        if center is not None:
            for typ in (1, 2):
                dl[typ-1, fixed_bases] = center[2][fixed_bases] == typ
                du[typ-1, fixed_bases] = dl[typ-1, fixed_bases]
        x = model.addMVar(N, lb=lb, ub=ub, vtype=GRB.BINARY)
        g = model.addMVar((2, J), lb=dl, ub=du, vtype=GRB.BINARY)
        rpart = model.addMVar((2, J), lb=0., ub=rmax)
        if variant != -1:
            qa = model.addMVar(J, lb=0.)
            qb = model.addMVar(J, lb=0.)
            a1 = model.addMVar(J, lb=0.)
            b1 = model.addMVar(J, lb=0.)
        model.addConstr(x.reshape((n, s)).sum(axis=1) == 1)
        model.addConstr(g.sum(axis=0) <= 1)
        model.addConstr(g.sum() <= Q)
        model.addConstr(g[0].sum() + 2 * g[1].sum() == F)
        model.addConstr(rpart <= rmax * g)
        if force is not None:
            j, state = force
            model.addConstr(g[:, j].sum() == state)
        ar, br = ar0.copy(), br0.copy()
        orient = np.ones(J)
        if center is not None:
            z = native(center[1], center[2])
            if z is not None:
                a, r, b, c = z[3:]
                k = r > .015
                blend = .9 if neighborhood is not None else .72
                ar[k] = (1-blend)*ar[k] + blend*a[k]/r[k]
                br[k] = (1-blend)*br[k] + blend*b[k]/r[k]
                orient[k] = np.clip(c[k] / np.maximum(1e-16, b[k]*r[k]), .65, 1.45)
        scale = 1.0
        if variant == 1:
            scale = float(np.exp(rng.uniform(-.22, .22)))
            jitter = np.exp(rng.normal(0, .075, J))
            ar *= jitter
        for j, ed in enumerate(groups):
            if not len(ed):
                continue
            X = x[ed]
            R = rpart[:, j].sum()
            model.addConstr(pp[ed] @ X == R)
            model.addConstr(work[ed] @ X <= g[0, j] + 2*g[1, j] - eps)
            model.addConstr(X <= g[:, j].sum())
            if variant == -1 or fixed_bases[j]:
                continue
            A, B = aa[ed] @ X, bb[ed] @ X
            tlo, thi = max(1e-10, t[ed].min()), max(1e-10, t[ed].max())
            AU = min(float(aa[ed].sum()), rmax/tlo)
            BU = min(float(bb[ed].sum()), rmax*thi)
            u, v, w = a1[j], b1[j], rpart[0, j]
            model.addConstr(u <= A)
            model.addConstr(v <= B)
            model.addConstr(u <= AU*g[0, j])
            model.addConstr(v <= BU*g[0, j])
            model.addConstr(A-u <= AU*g[1, j])
            model.addConstr(B-v <= BU*g[1, j])
            model.addConstr(u >= w/thi)
            model.addConstr(v >= w*tlo)
            model.addConstr(A-u >= rpart[1, j]/thi)
            model.addConstr(B-v >= rpart[1, j]*tlo)
            grid = np.r_[np.arange(.09, .901, .045), .923, .946, .964, .979, .990, .995]
            if center is not None and z is not None:
                grid = np.r_[grid, np.clip(z[4][j] + np.array([-.027, -.009, 0., .009, .027]), .015, .995)]
            for rr in grid:
                a, b = rr*ar[j], rr*br[j]
                h = 1-rr
                fa, fb, fr = .5*b/h, .5*a/h, .5*a*b/(h*h)
                const = -.5*a*b/h - fr*rr
                model.addConstr(qa[j] >= fa*u + fb*v + fr*w + const*g[0, j])
            for rr in np.r_[np.arange(.12, 1., .083), 1.0]:
                a, b = rr*ar[j], rr*br[j]
                den = 4-rr*rr
                h = .5*orient[j]
                fa, fb = h*b*rr/den, h*a*rr/den
                fr = h*a*b*(4+rr*rr)/(den*den)
                model.addConstr(qb[j] >= fa*A + fb*B + fr*R - h*a*b*rr/den - fr*rr)
        obj = travel @ x
        if variant != -1:
            obj += scale*(qa.sum()+qb.sum())
        model.setObjective(obj)
        if center is not None:
            init = np.zeros(N)
            init[center[1]] = 1
            x.Start = init
            g.Start = np.vstack((center[2] == 1, center[2] == 2)).astype(float)
        model.update()
        vx = x.tolist()
        vg = g.reshape(2*J).tolist()
        captured = {}
        last = -1e20

        def capture(edges, drones):
            val = remember(edges, drones)
            if val is not None:
                key = (drones > 0).tobytes()
                if key not in captured or val < captured[key][0]:
                    captured[key] = (val, edges.copy(), drones.copy())
                if len(captured) > 10:
                    del captured[max(captured, key=lambda k: captured[k][0])]

        def decode(v, d):
            edges = row + np.asarray(v).reshape((n, s)).argmax(axis=1)
            a = np.asarray(d).reshape(2, J) > .5
            return edges, a[0].astype(np.int64) + 2*a[1]

        def callback(md, where):
            nonlocal last
            if where == GRB.Callback.MIPSOL:
                now = time.monotonic()
                if now - last > .22:
                    last = now
                    capture(*decode(md.cbGetSolution(vx), md.cbGetSolution(vg)))
        model.Params.TimeLimit = max(.15, end - time.monotonic())
        model.optimize(callback)
        if model.SolCount:
            capture(*decode(x.X, g.X))
        model.dispose()
        return sorted(captured.values(), key=lambda x: x[0])

    total = max(1, deadline-start)
    first = solve(None, None, min(60., max(5., .16 * total)))
    if best is None and time.monotonic() < deadline - 1:
        first = solve(None, None, min(140., deadline-time.monotonic()), variant=-1)
    if best is None:
        raise RuntimeError('No feasible solution obtained')
    for rec in first[:6]:
        if time.monotonic() < deadline:
            local(rec[1], rec[2], min(deadline, time.monotonic()+7.))
    iteration = 0
    stale = 0
    while time.monotonic() < deadline - 1.1:
        iteration += 1
        old = best[0]
        chosen = best
        if iteration % 5 == 0 and len(elite) > 1:
            pool = sorted(elite.values(), key=lambda x: x[0])
            chosen = pool[int(rng.integers(0, min(7, len(pool))))]
        force = None
        if iteration in (1, 4) or iteration % 17 == 0:
            neighborhood = None
            dt = 65. if iteration == 1 else 45.
            variant = 0 if iteration == 1 else 1
        else:
            count = int(rng.choice([5, 7, 9, 11, 14], p=[.13, .24, .26, .24, .13]))
            opened = chosen[2] > 0
            closed = np.flatnonzero(~opened)
            if closed.size and iteration % 4 in (1, 2):
                j = int(rng.choice(closed))
                if iteration % 4 == 2:
                    force = (j, 1)
            else:
                j = int(rng.integers(J))
            dist = geo[j].copy()
            dist *= np.exp(rng.normal(0, .28, J))
            neighborhood = np.argsort(dist)[:count]
            if iteration % 9 == 0 and opened[j] and count >= 9:
                force = (j, 0)
            dt = 4.5 + 1.10*count + min(9., stale*.19)
            variant = int(iteration % 3 == 0)
        results = solve(chosen, neighborhood, min(dt, deadline-time.monotonic()), variant, force)
        if results:
            for rec in results[:(4 if neighborhood is None else 2)]:
                if time.monotonic() < deadline:
                    local(rec[1], rec[2], min(deadline, time.monotonic()+5.))
        if iteration % 3 == 0 and time.monotonic() < deadline:
            rec = best if rng.random() < .72 else chosen
            local(rec[1], rec[2], min(deadline, time.monotonic()+4.), int(rng.integers(4, 41)))
        stale = 0 if best[0] < old - 1e-9 else stale + 1


if __name__ == '__main__':
    main()
