import json
import math
import os
import sys
import time
from fractions import Fraction


SHA = '74510c567037219c27efd06a0ba850da2a769a9ab9cdcdf3004910ee4d715cc8'


def main():
    deadline = time.monotonic() + int(os.environ['ORTOPIA_SECONDS_LEFT'])
    for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
                'BLIS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
        os.environ[key] = '2'
    import numpy as np

    with open(sys.argv[1], encoding='utf-8') as f:
        data = json.load(f)
    d = np.asarray(data['vertices'], dtype=float)
    R, T = d.shape
    g = data['generators']
    assert len(g) == 2 and T == int(data['T'])
    unit = Fraction(str(data['unit_L']))
    scale = float(unit)

    def field(name):
        return np.array([a[name] for a in g], dtype=float)

    pmin, pmax, p0 = map(field, ('pmin', 'pmax', 'p0'))
    x0 = field('x0').astype(int)
    ru, rd, su, sd = map(field, ('RU', 'RD', 'SU', 'SD'))
    ut, dt = (field(k).astype(int) for k in ('UT', 'DT'))
    G, S, C = map(field, ('G', 'S', 'C'))
    alpha = np.asarray(data['alpha'], dtype=float)
    bp = np.asarray(data['Bp'], dtype=float)
    bd = np.asarray(data['Bd'], dtype=float)
    assert bd.shape[1] == 1
    gf = alpha @ bp
    df = (alpha @ bd)[:, 0]
    fmax = np.asarray(data['fmax'], dtype=float)

    # With balance eliminated, y is generator 1's output and d-y is
    # generator 0's output (generator indices are zero based).
    line_lo = np.full_like(d, -np.inf)
    line_hi = np.full_like(d, np.inf)
    for k, f in enumerate(fmax):
        a = gf[k, 1] - gf[k, 0]
        b = (gf[k, 0] - df[k]) * d
        if a == 0:
            assert np.all(np.abs(b) <= f)
        else:
            l, h = (-f - b) / a, (f - b) / a
            line_lo = np.maximum(line_lo, np.minimum(l, h))
            line_hi = np.minimum(line_hi, np.maximum(l, h))
    assert x0.tolist() == [1, 1]
    # Each period has a vertex that requires generator 0 to be on.
    assert np.all(np.max(d - np.minimum(pmax[1], line_hi), axis=0) > 0)
    on_lo = np.maximum(np.maximum(pmin[1], d - pmax[0]), line_lo)
    on_hi = np.minimum(np.minimum(pmax[1], d - pmin[0]), line_hi)
    off_ok = np.all((d >= pmin[0]) & (d <= pmax[0]) &
                    (line_lo <= 0) & (line_hi >= 0), axis=0)
    D = np.diff(d, axis=1, prepend=np.sum(p0))
    # During consecutive on periods, -fall <= y[t]-y[t-1] <= rise.
    rise = np.minimum(ru[1], D + rd[0])
    fall = np.minimum(rd[1], ru[0] - D)
    assert np.all(rise + fall >= 0)
    off_ramp = np.all((D <= ru[0]) & (D >= -rd[0]), axis=0)
    rise_sum = np.cumsum(rise, axis=1)

    center = d.mean(axis=0)
    width = np.maximum(1., np.max(np.abs(d - center), axis=0))
    hist = (d - center) / width
    basis = []
    cut = T
    for t in range(T):
        A = np.column_stack((np.ones(R), hist[:, :t+1]))
        Q, sv, Vh = np.linalg.svd(A, full_matrices=False)
        rank = int(np.count_nonzero(sv > 1e-12 * sv[0]))
        if rank == R and cut == T:
            cut = t
        inverse = (Vh[:rank].T / sv[:rank]) @ Q[:, :rank].T
        basis.append((Q[:, :rank], inverse))
    assert 0 < cut < T and not np.any(off_ok[:cut+1])
    assert C[1] < C[0]
    best = math.inf

    def publish(status, target):
        nonlocal best
        status = np.asarray(status, dtype=int)
        prev = np.column_stack((x0, status[:, :-1]))
        u = np.maximum(status - prev, 0)
        v = np.maximum(prev - status, 0)
        w = np.zeros((2, T))
        coeffs = [[], []]
        actual = np.zeros((2, R, T))
        for t in range(T):
            if not status[1, t]:
                b, c = 0., np.zeros(t+1)
            elif ((u[1, t] and su[1] == pmin[1]) or
                  (t+1 < T and v[1, t+1] and sd[1] == pmin[1])):
                b, c = float(pmin[1]), np.zeros(t+1)
            else:
                h = basis[t][1] @ target[:, t]
                c = h[1:] / width[:t+1]
                b = float(h[0] - c @ center[:t+1])
            c0 = -c.copy()
            c0[t] += 1.
            for i, b_i, c_i in ((0, -b, c0), (1, b, c)):
                w[i, t] = b_i
                coeffs[i].append(c_i.tolist())
                actual[i, :, t] = b_i + d[:, :t+1] @ c_i

        tol = 5e-7
        prev_y = np.concatenate((np.broadcast_to(p0[:, None, None], (2, R, 1)),
                                 actual[:, :, :-1]), axis=2)
        if (not np.all(np.isfinite(actual)) or
                np.max(np.abs(actual[1] - target)) > tol or
                np.max(np.abs(actual.sum(axis=0) - d)) > tol or
                np.any(actual < pmin[:, None, None] * status[:, None, :] - tol) or
                np.any(actual > pmax[:, None, None] * status[:, None, :] + tol) or
                np.any(actual - prev_y > (ru[:, None]*prev + su[:, None]*u)[:, None, :] + tol) or
                np.any(prev_y - actual > (rd[:, None]*status + sd[:, None]*v)[:, None, :] + tol)):
            return False
        for i in range(2):
            for t in range(T):
                if u[i, t] and not np.all(status[i, t:t+ut[i]] == 1):
                    return False
                if v[i, t] and np.any(status[i, t:t+dt[i]]):
                    return False
        for k, f in enumerate(fmax):
            flow = gf[k, 0]*actual[0] + gf[k, 1]*actual[1] - df[k]*d
            if np.max(np.abs(flow)) > f + tol:
                return False
        raw_z = float(np.max(np.einsum('i,irt->r', C, actual)))
        raw_commit = float(G @ status.sum(axis=1) + S @ u.sum(axis=1))
        obj = (raw_z + raw_commit) * scale
        if obj >= best - 1e-10:
            return True
        xx, uu, vv, ww = status.tolist(), u.tolist(), v.tolist(), w.tolist()
        decisions = {
            'x': xx, 'u': uu, 'v': vv, 'w': ww,
            'W': [[[row] for row in coeffs[i]] for i in range(2)],
            'W_indexing': 'W[g][t][j][s] multiplies the demand at node j in period s; all indices are zero based, j=0, and 0 <= s <= t.',
            'on': xx, 'startup': uu, 'shutdown': vv, 'intercepts': ww,
            'responses': coeffs,
            'response_indexing': 'responses[g][t][s] multiplies vertices[r][s], 0 <= s <= t',
            'units': 'Dispatch and demand use the input power units. z and objective are in converted fuel units.',
            'unit_L': str(unit), 'z': raw_z * scale, 'objective': obj,
            'worst_generation_cost_unscaled': raw_z,
            'commitment_cost_unscaled': raw_commit,
            'objective_unscaled': raw_z + raw_commit,
        }
        result = {'problem_id': 'P0168', 'instance_sha256': SHA,
                  'decisions': decisions, 'objective': obj}
        tmp = sys.argv[2] + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            json.dump(result, f, separators=(',', ':'), allow_nan=False)
        os.replace(tmp, sys.argv[2])
        best = obj
        return True

    warm = d - np.maximum(pmin[0], np.max(d - on_hi, axis=0))
    have_warm = publish(np.ones((2, T), dtype=int), warm)
    if have_warm and time.monotonic() > deadline - 3:
        return

    # Compute the componentwise maximal feasible dispatch for an on run.
    # Outside the initial run, all periods have full row rank, so these
    # vertex values can be used directly. Off runs have zero dispatch.
    def on_run(s, e):
        lo = on_lo[:, s:e].copy()
        hi = on_hi[:, s:e].copy()
        if s == 0:
            lo[:, 0] = np.maximum(lo[:, 0], p0[1] - fall[:, 0])
            hi[:, 0] = np.minimum(hi[:, 0], p0[1] + rise[:, 0])
        else:
            lo[:, 0] = np.maximum(lo[:, 0], D[:, s] - ru[0])
            hi[:, 0] = np.minimum(hi[:, 0], np.minimum(su[1], D[:, s] + rd[0]))
        if e < T:
            lo[:, -1] = np.maximum(lo[:, -1], -rd[0] - D[:, e])
            hi[:, -1] = np.minimum(hi[:, -1], np.minimum(sd[1], ru[0] - D[:, e]))
        if np.any(lo > hi):
            return None
        for j in range(1, e-s):
            hi[:, j] = np.minimum(hi[:, j], hi[:, j-1] + rise[:, s+j])
        for j in range(e-s-2, -1, -1):
            hi[:, j] = np.minimum(hi[:, j], hi[:, j+1] + fall[:, s+j+1])
        if np.any(lo > hi + 1e-10):
            return None
        return lo, hi

    # An arc (s,e,a) covers [s,e) at status a and switches state at e.
    # Build only arcs reachable from the supplied initial on status.
    source, sink = (0, 1), (T, 0)
    reachable = {source}
    buckets = [[] for _ in range(T)]
    for s in range(T):
        for a in (0, 1):
            if (s, a) not in reachable:
                continue
            for e in range(s+1, T+1):
                if not a and (not off_ok[e-1] or (e-1 > s and not off_ramp[e-1])):
                    break
                if e < T and ((a and s > 0 and e-s < ut[1]) or
                              (not a and e-s < dt[1])):
                    continue
                if a and e < T and not off_ok[e]:
                    continue
                if not a:
                    payload = None
                else:
                    run = on_run(s, e)
                    if run is None:
                        continue
                    lo, q = run
                    if s == 0:
                        cumulative = rise_sum[:, cut:e] - rise_sum[:, cut-1, None]
                        lower = np.max(lo[:, cut:] - cumulative, axis=1)
                        upper = q[:, cut] + fall[:, cut]
                        payload = (q[:, cut:].copy(), lower, upper, cumulative)
                    else:
                        payload = q
                end = sink if e == T else (e, 1-a)
                reachable.add(end)
                buckets[s].append((s, e, a, end, payload))

    live = {sink}
    arcs = []
    for s in range(T-1, -1, -1):
        for arc in buckets[s]:
            if arc[3] in live:
                arcs.append(arc)
                live.add((s, arc[2]))
    assert source in live
    del buckets
    if have_warm and time.monotonic() > deadline - 3:
        return

    import gurobipy as gp
    from gurobipy import GRB
    model = gp.Model('commitment_paths')
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    model.Params.FeasibilityTol = 1e-8
    model.Params.OptimalityTol = 1e-9
    model.Params.IntFeasTol = 1e-9
    model.Params.MIPGap = 1e-10
    model.Params.MIPGapAbs = 1e-8
    f = model.addVars(len(arcs), lb=0., ub=1., name='run')
    z = model.addVar(lb=-GRB.INFINITY, name='worst')
    y = model.addVars(R, cut, lb=-GRB.INFINITY, name='prefix')
    incoming = {n: [] for n in live}
    outgoing = {n: [] for n in live}
    off_cover = [[] for _ in range(T)]
    on_ids, first_ids, totals = [], [], {}
    for k, (s, e, a, end, payload) in enumerate(arcs):
        outgoing[s, a].append(f[k])
        incoming[end].append(f[k])
        if a:
            on_ids.append(k)
            if s == 0:
                first_ids.append(k)
                totals[k] = payload[0].sum(axis=1)
            else:
                totals[k] = payload.sum(axis=1)
        else:
            for t in range(s, e):
                off_cover[t].append(f[k])
    for node in live:
        model.addConstr(gp.quicksum(outgoing[node]) - gp.quicksum(incoming[node]) ==
                        (1 if node == source else -1 if node == sink else 0))
    # An integral status sequence identifies a unique path, so only these
    # statuses need be binary. The interval flows can remain continuous.
    for t, members in enumerate(off_cover):
        if members:
            off = model.addVar(vtype=GRB.BINARY, name=f'off_{t}')
            model.addConstr(off == gp.quicksum(members))
            if have_warm:
                off.Start = 0.
    if have_warm:
        for k, arc in enumerate(arcs):
            f[k].Start = float(arc[:3] == (0, T, 1))

    for t in range(cut):
        cols = [y[r, t] for r in range(R)]
        Q = basis[t][0]
        # Use an orthonormal complement for the causal restriction.
        null = np.linalg.qr(Q, mode='complete')[0][:, Q.shape[1]:]
        for j in range(null.shape[1]):
            model.addConstr(gp.LinExpr(null[:, j].tolist(), cols) == 0.)
        for r in range(R):
            cur = y[r, t]
            prev = y[r, t-1] if t else float(p0[1])
            model.addConstr(cur >= float(on_lo[r, t]))
            model.addConstr(cur <= float(on_hi[r, t]))
            model.addConstr(cur - prev <= float(rise[r, t]))
            model.addConstr(prev - cur <= float(fall[r, t]))
            if have_warm:
                cur.Start = float(warm[r, t])

    first_vars = [f[k] for k in first_ids]
    on_vars = [f[k] for k in on_ids]
    dc = float((C[1] - C[0]) * scale)
    for r in range(R):
        prev = y[r, cut-1]
        model.addConstr(prev >= gp.LinExpr([float(arcs[k][4][1][r]) for k in first_ids], first_vars))
        model.addConstr(prev <= gp.LinExpr([float(arcs[k][4][2][r]) for k in first_ids], first_vars))
        # Using y at the end of the prefix, the maximal suffix of the
        # initial run is min(q[t], y + cumulative rise[t]). The only
        # correction to the precalculated cost is this loss of output.
        correction = [[] for _ in range(T-cut)]
        for k in first_ids:
            q, _, _, cumulative = arcs[k][4]
            coeff = q[r] - cumulative[r]
            for j in np.flatnonzero(coeff > on_lo[r, cut-1]):
                correction[j].append((float(coeff[j] - on_lo[r, cut-1]), f[k]))
        loss = []
        for j, terms in enumerate(correction):
            if terms:
                a, b = zip(*terms)
                ell = model.addVar(lb=0., name=f'loss_{r}_{j}')
                model.addConstr(ell >= gp.LinExpr(list(a), list(b)) - prev + float(on_lo[r, cut-1]))
                loss.append(ell)
        production = gp.quicksum(y[r, t] for t in range(cut))
        production += gp.LinExpr([float(totals[k][r]) for k in on_ids], on_vars)
        production -= gp.quicksum(loss)
        model.addConstr(z >= float(C[0] * scale * d[r].sum()) + dc * production)

    cost = [float(scale * (G[1]*(arcs[k][1]-arcs[k][0]) + S[1]*(arcs[k][0] != 0)))
            for k in on_ids]
    model.setObjective(z + float(scale*G[0]*T) + gp.LinExpr(cost, on_vars), GRB.MINIMIZE)

    prefix_vars = [y[r, t] for r in range(R) for t in range(cut)]
    flow_vars = [f[k] for k in range(len(arcs))]

    def recover(flow, prefix):
        status = np.ones((2, T), dtype=int)
        status[1] = 0
        dispatch = np.zeros_like(d)
        dispatch[:, :cut] = np.asarray(prefix).reshape(R, cut)
        for k, value in enumerate(flow):
            if value < .5:
                continue
            s, e, a, _, payload = arcs[k]
            if not a:
                continue
            status[1, s:e] = 1
            if s:
                dispatch[:, s:e] = payload
            else:
                q, _, _, cumulative = payload
                dispatch[:, cut:e] = np.minimum(q, dispatch[:, cut-1, None] + cumulative)
        return publish(status, dispatch)

    callback_error = []

    def incumbent(m, where):
        if where == GRB.Callback.MIPSOL and not callback_error:
            if m.cbGet(GRB.Callback.MIPSOL_OBJ) < best - 1e-9:
                try:
                    recover(m.cbGetSolution(flow_vars), m.cbGetSolution(prefix_vars))
                except Exception as exc:
                    callback_error.append(exc)

    remaining = deadline - time.monotonic()
    model.Params.TimeLimit = max(.1, remaining - min(12., max(2., .1*remaining)))
    model.optimize(incumbent)
    if model.SolCount:
        flows = model.getAttr('X', flow_vars)
        valid = recover(flows, model.getAttr('X', prefix_vars))
        if not valid and time.monotonic() < deadline - 2:
            # Remove integer and path tolerances from the incumbent's LP.
            polish = model.fixed()
            polish.Params.FeasibilityTol = 1e-9
            polish.Params.TimeLimit = max(.1, deadline - time.monotonic() - 1.5)
            polish.optimize()
            if polish.SolCount:
                clean = [polish.getVarByName(var.VarName).X for var in prefix_vars]
                recover(flows, clean)
    if not math.isfinite(best):
        raise RuntimeError('No validated commitment and causal dispatch were found')


if __name__ == '__main__':
    main()
