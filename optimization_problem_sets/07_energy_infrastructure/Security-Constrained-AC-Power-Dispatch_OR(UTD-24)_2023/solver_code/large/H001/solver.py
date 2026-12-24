import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT']) if __name__ == '__main__' else 0
for thread_var in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[thread_var] = '1'

import base64
import io
import json
import warnings
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from scipy import sparse as sp
from scipy.sparse.linalg import splu
from scipy.optimize import linprog, minimize, OptimizeWarning

warnings.filterwarnings('ignore', category=OptimizeWarning)


class State:
    def __init__(self, grid, index):
        self.grid = grid
        self.index = index
        self.emask = np.arange(grid.ne) != grid.offline_branch[index]
        self.gmask = np.arange(grid.ng) != grid.offline_generator[index]
        self.gb = grid.generator_bus[self.gmask]
        self.eid = np.flatnonzero(self.emask)
        self.f, self.t = grid.f[self.emask], grid.t[self.emask]
        self.feature = np.r_[np.arange(2*grid.n), self.eid+2*grid.n,
                             self.eid+2*grid.n+grid.ne,
                             np.arange(2*grid.ng)+2*grid.n+2*grid.ne]
        self.af, self.bf = grid.af[self.emask], grid.bf[self.emask]
        self.at, self.bt = grid.at[self.emask], grid.bt[self.emask]
        self.rating = grid.rating[self.emask]
        self.isline = ~grid.transformer[self.emask]
        self.cap = grid.pcap[self.gmask]
        self.qlo, self.qhi = grid.qlo[self.gmask], grid.qhi[self.gmask]
        self.alpha = grid.alpha[self.gmask]
        bus_y = sp.csr_matrix((np.conj(np.r_[self.af, self.at, self.bf, self.bt]),
                               (np.r_[self.f, self.t, self.f, self.t],
                                np.r_[self.f, self.t, self.t, self.f])), shape=(grid.n, grid.n))
        self.ybus = bus_y
        self.yr = np.repeat(np.arange(grid.n), np.diff(bus_y.indptr))
        self.yc = bus_y.indices
        self.yconj = bus_y.data.conj()
        self.yr_ang = self.yr[self.yc != 0]
        self.yc_ang = self.yc[self.yc != 0] - 1
        self.bus = np.arange(grid.n)
        self.genid = np.flatnonzero(self.gmask)

    def power(self, angle, voltage):
        unit = np.exp(1j * angle)
        phasor = unit * voltage
        inj = phasor * np.conj(self.ybus @ phasor)
        return inj, phasor

    def jacobian(self, inj, phasor, voltage, pv, alpha):
        n = self.grid.n
        cross = phasor[self.yr] * self.yconj * phasor[self.yc].conj()
        va = -1j * cross[self.yc != 0]
        vv = cross / voltage[self.yc]
        ca = ~pv[self.yr_ang]
        cv = ~pv[self.yr]
        nonpv = self.bus[~pv]
        capv = nonpv[nonpv != 0]
        pvbus = self.bus[pv]
        d = 1j * inj
        e = inj / voltage
        row = np.r_[self.yr_ang, self.yr, self.bus[1:], self.bus, self.gb,
                    self.yr_ang[ca]+n, self.yr[cv]+n, capv+n, nonpv+n, pvbus+n]
        col = np.r_[self.yc_ang, self.yc+n-1, self.bus[1:]-1, self.bus+n-1,
                    np.full(len(self.gb), 2*n-1), self.yc_ang[ca], self.yc[cv]+n-1,
                    capv-1, nonpv+n-1, pvbus+n-1]
        val = np.r_[va.real, vv.real, d[1:].real, e.real, -alpha,
                    va.imag[ca], vv.imag[cv], d[capv].imag, e[nonpv].imag,
                    np.ones(len(pvbus))]
        return sp.csc_matrix((val, (row, col)), shape=(2*n, 2*n))

    def solve(self, pg_seed, vbase, guess=None, base_alpha=None, loose=False):
        grid = self.grid
        n = grid.n
        ps = pg_seed[self.gmask]
        setv = vbase[self.gb]
        alpha = self.alpha if base_alpha is None else base_alpha
        if guess is None:
            angle = np.zeros(n)
            voltage = np.full(n, setv.mean())
            delta = (grid.demand.sum()-ps.sum()) / alpha.sum()
            mode = np.zeros(len(self.gb), dtype=np.int8)
        else:
            angle, voltage, delta = guess.angle.copy(), guess.voltage.copy(), guess.delta
            mode = guess.mode[self.gmask].copy() if guess.mode.size == grid.ng else guess.mode.copy()
            if self.index == 0:
                delta = 0.
                mode.fill(0)
        if loose:
            mode.fill(0)
        lu = None
        lu_pv = lu_a = None
        if self.index and guess is not None and guess.mode.size == len(self.gmask):
            lu = getattr(guess, 'newton_lu', None)
            if lu is not None:
                lu_pv, lu_a = guess.newton_pv, guess.newton_a
        for retry in range(2 if self.index else 1):
            if retry:
                mode.fill(0)
            seen = set()
            for _ in range(24):
                pv = np.zeros(n, dtype=bool)
                pv[self.gb[mode == 0]] = True
                targetq = -grid.qload.copy()
                targetq[self.gb] += np.where(mode > 0, self.qhi, np.where(mode < 0, self.qlo, 0.))
                voltage[self.gb[mode == 0]] = setv[mode == 0]
                previous_gap = float('inf')
                for step in range(32):
                    inj, phasor = self.power(angle, voltage)
                    pre = ps + alpha * delta
                    if self.index:
                        pg = np.clip(pre, 0, self.cap)
                        a = alpha * ((pre >= 0) & (pre <= self.cap))
                    else:
                        pg, a = pre, alpha
                    targetp = -grid.demand.copy()
                    targetp[self.gb] += pg
                    rp = targetp - inj.real
                    rq = targetq - inj.imag
                    rq[pv] = 0.
                    gap = max(np.max(np.abs(rp)), np.max(np.abs(rq)))
                    if gap < 3e-13:
                        break
                    if (lu is None or not np.array_equal(lu_pv,pv) or not np.array_equal(lu_a,a)
                            or gap > .27*previous_gap or (step and step % 9 == 0)):
                        lu = splu(self.jacobian(inj, phasor, voltage, pv, a))
                        lu_pv, lu_a = pv.copy(), a.copy()
                    previous_gap = gap
                    direction = lu.solve(np.r_[rp, rq])
                    scale = min(1., .1/max(abs(direction[:2*n-1]).max(), .1))
                    angle[1:] += scale * direction[:n-1]
                    voltage += scale * direction[n-1:2*n-1]
                    voltage[self.gb[mode == 0]] = setv[mode == 0]
                    delta += scale * direction[-1]
                else:
                    raise RuntimeError(f'power flow failed {self.index}: {gap}')
                qg = inj.imag[self.gb] + grid.qload[self.gb]
                if not self.index or loose:
                    break
                dv = voltage[self.gb] - setv
                new_mode = mode.copy()
                new_mode[(mode == 0) & (qg > self.qhi + 1e-11)] = 1
                new_mode[(mode == 0) & (qg < self.qlo - 1e-11)] = -1
                new_mode[(mode > 0) & (dv > 1e-11)] = 0
                new_mode[(mode < 0) & (dv < -1e-11)] = 0
                if np.array_equal(mode, new_mode):
                    qg = np.where(mode > 0, self.qhi, np.where(mode < 0, self.qlo, qg))
                    break
                key = new_mode.tobytes()
                if key in seen:
                    diff = np.flatnonzero(new_mode != mode)
                    if diff.size > 1:
                        new_mode[diff[1:]] = mode[diff[1:]]
                seen.add(mode.tobytes())
                mode = new_mode
            else:
                continue
            break
        else:
            raise RuntimeError(f'PV/PQ switching failed {self.index}')
        fullmode = np.zeros(grid.ng, dtype=np.int8)
        fullmode[self.gmask] = mode
        flows = self.flows(phasor, voltage)
        return SimpleNamespace(angle=angle, voltage=voltage, delta=float(delta), mode=fullmode,
                               pg=pg, qg=qg, inj=inj, phasor=phasor, pv=pv, ad=a, flows=flows,
                               plin=(pre >= 0) & (pre <= self.cap) if self.index else np.ones(grid.ng, bool),
                               newton_lu=lu, newton_pv=lu_pv, newton_a=lu_a)

    def flows(self, phasor, voltage):
        z = phasor[self.f] * phasor[self.t].conj()
        sf = self.af * voltage[self.f]**2 + self.bf * z
        st = self.at * voltage[self.t]**2 + self.bt * z.conj()
        return z, sf, st

    def limits(self, sol):
        grid = self.grid
        voltage = sol.voltage
        _, sf, st = sol.flows
        self.viol = np.r_[grid.vlo-voltage, voltage-grid.vhi,
                          np.abs(sf)-self.rating*np.where(self.isline, voltage[self.f], 1.),
                          np.abs(st)-self.rating*np.where(self.isline, voltage[self.t], 1.),
                          (self.qlo-sol.qg if not self.index else []),
                          (sol.qg-self.qhi if not self.index else [])]
        return self.viol

    def cuts(self, sol, near, guard, fixed=None):
        grid = self.grid
        n, ng, ne = grid.n, grid.ng, len(self.f)
        viol = self.viol
        types = np.repeat(np.arange(6 if not self.index else 4), [n,n,ne,ne]+([ng,ng] if not self.index else []))
        numbers = np.concatenate([np.arange(n)]*2 + [np.arange(ne)]*2 + ([np.arange(ng)]*2 if not self.index else []))
        keep = np.where(types < 2, near[0], np.where(types < 4, near[1], near[2]))
        mask = viol > -keep
        mask[:n] &= ~sol.pv
        mask[n:2*n] &= ~sol.pv
        chosen = np.flatnonzero(mask) if fixed is None else fixed
        if self.index and not chosen.size:
            return None
        extra = int(not self.index)
        m = chosen.size + extra
        dest = np.zeros((2*n, m), order='F')
        if extra:
            dest[-1, -1] = 1.
        kind, ids = types[chosen], numbers[chosen]
        for key in range(6 if not self.index else 4):
            js = np.flatnonzero(kind == key)
            isel = ids[js]
            if key < 2:
                dest[n-1+isel, js] = -1. if key == 0 else 1.
            elif key < 4:
                z, sf, st = sol.flows
                fst = self.f[isel] if key == 2 else self.t[isel]
                snd = self.t[isel] if key == 2 else self.f[isel]
                v = sol.voltage
                if key == 2:
                    diag = self.af[isel] * v[fst]**2
                    cross = self.bf[isel] * z[isel]
                    sf = sf[isel]
                else:
                    diag = self.at[isel] * v[fst]**2
                    cross = self.bt[isel] * z[isel].conj()
                    sf = st[isel]
                unit = sf.conj() / np.maximum(np.abs(sf), 1e-20)
                a_der = (unit*1j*cross).real
                has = fst != 0
                dest[fst[has]-1, js[has]] += a_der[has]
                has = snd != 0
                dest[snd[has]-1, js[has]] -= a_der[has]
                dest[fst+n-1, js] += (unit*(2*diag+cross)).real/v[fst] - self.rating[isel]*self.isline[isel]
                dest[snd+n-1, js] += (unit*cross).real/v[snd]
            elif js.size:
                sign = -1. if key == 4 else 1.
                for gen, j in zip(isel, js):
                    bus = self.gb[gen]
                    start, end = self.ybus.indptr[bus:bus+2]
                    take = self.yc[start:end]
                    cross = sol.phasor[bus] * self.yconj[start:end] * sol.phasor[take].conj()
                    nonref = take != 0
                    dest[take[nonref]-1, j] += sign * (-1j*cross[nonref]).imag
                    dest[take+n-1, j] += sign * cross.imag / sol.voltage[take]
                    if bus:
                        dest[bus-1, j] += sign * sol.inj[bus].real
                    dest[bus+n-1, j] += sign * sol.inj[bus].imag / sol.voltage[bus]
        lu = getattr(sol, 'exact_lu', None)
        if lu is None:
            lu = splu(self.jacobian(sol.inj, sol.phasor, sol.voltage, sol.pv, sol.ad))
            if self.index:
                sol.exact_lu = lu
                sol.newton_lu, sol.newton_pv, sol.newton_a = lu, sol.pv, sol.ad
        adj = lu.solve(dest, trans='T').T
        coeff = np.zeros((m, 2*ng))
        coeff[:, self.genid] = adj[:, self.gb] * sol.plin
        coeff[:, ng+self.genid] = adj[:, n+self.gb] * sol.pv[self.gb]
        return coeff[:chosen.size], -guard-viol[chosen], self.feature[chosen], (coeff[-1] if extra else None)


class Grid:
    def __init__(self, path):
        self.spec = json.loads(path.read_text())
        with np.load(path.parent/self.spec['data_file'], allow_pickle=False) as archive:
            self.__dict__.update({key: archive[key] for key in archive.files})
        self.n, self.ns = self.spec['nodes'], self.spec['states']
        self.ng, self.ne = len(self.generator_bus), len(self.f)
        self.af = (self.y + .5j*self.bsh).conj() / np.abs(self.tap)**2
        self.at = (self.y + .5j*self.bsh).conj()
        self.bf = -self.y.conj() / self.tap
        self.bt = -self.y.conj() / self.tap.conj()
        self.states = [State(self, i) for i in range(self.ns)]

    def cost(self, pg):
        return self.c1*pg + (self.c2-self.c1)*np.maximum(0, pg-self.kink)

    def evaluate(self, ps, vs, previous=None):
        interior = np.maximum(0., np.minimum(ps, self.pcap-ps)-2e-5)
        kinkdist = np.minimum(abs(ps-self.kink), .06)
        weights = self.alpha*interior**2*kinkdist**2
        weights = weights/weights.sum() if weights.sum() else self.alpha
        base = self.states[0].solve(ps, vs, None if previous is None else previous[0], weights)
        results = [base]
        for i, state in enumerate(self.states[1:], 1):
            res = state.solve(base.pg, base.voltage, base if previous is None else previous[i])
            results.append(res)
        for state, res in zip(self.states, results):
            res.viol = state.limits(res)
        return results

    def metrics(self, results, guard):
        base = results[0]
        pc = np.r_[-base.pg, base.pg-self.pcap]
        grid_viol = [r.viol for r in results]
        worst = max(np.max(pc), max(np.max(gv) for gv in grid_viol))
        def penalized_limits(res):
            guarded = res.viol + guard
            guarded[:self.n][res.pv] -= guard
            guarded[self.n:2*self.n][res.pv] -= guard
            return guarded

        loss = np.maximum(pc, 0).sum() + np.maximum(penalized_limits(base), 0).sum()
        envelope = np.full(2*self.n+2*self.ne, -np.inf)
        for state, res in zip(self.states[1:], results[1:]):
            guarded = penalized_limits(res)
            feature = state.feature[:len(guarded)]
            envelope[feature] = np.maximum(envelope[feature], guarded)
        loss += .45 * np.maximum(envelope, 0).sum()
        return self.cost(base.pg).sum(), worst, loss

    def subproblem(self, results, pr, vr, near, guard, rho, time_left):
        ng = self.ng
        base = results[0]
        start = time.monotonic()
        blocks = []
        values = []
        groups = []
        priorities = []
        numfeatures = 2*self.n+2*self.ne+2*self.ng
        width = 2*self.n + 2*self.ne
        envelope = np.full((self.ns-1, width), -np.inf)
        rowmaps = []
        for state, res in zip(self.states[1:], results[1:]):
            feature = state.feature[:len(res.viol)]
            rowmaps.append(feature)
            score = res.viol.copy()
            score[:self.n][res.pv] = -np.inf
            score[self.n:2*self.n][res.pv] = -np.inf
            envelope[state.index-1, feature] = score
        largest = envelope.max(axis=0)
        rank = min(7, self.ns-2)
        threshold = np.partition(envelope, self.ns-2-rank, axis=0)[self.ns-2-rank]
        epsilon = np.r_[np.full(2*self.n, max(1e-5,.13*vr)),
                        np.full(2*self.ne, max(3e-5,.055*pr))]
        feature_near = np.r_[np.full(2*self.n, near[0]), np.full(2*self.ne, near[1])]
        for state, res in zip(self.states, results):
            state.viol = res.viol
            if state.index:
                feature = rowmaps[state.index-1]
                score = envelope[state.index-1, feature]
                chosen = (score > -feature_near[feature]) & ((score >= threshold[feature]) |
                    (score + epsilon[feature] >= largest[feature]))
                chosen = np.flatnonzero(chosen)
                if not chosen.size:
                    continue
                derivatives = state.cuts(res, near, guard, fixed=chosen)
            else:
                derivatives = state.cuts(res, near, guard)
            if derivatives is None:
                continue
            matrix, bounds, feature, eq = derivatives
            if not state.index:
                eq_row = eq
            if bounds.size:
                blocks.append(matrix)
                values.append(bounds)
                groups.append(feature + (numfeatures if state.index else 0))
                priorities.append(np.where(state.index, .45, 1.) * np.ones(bounds.size))
        if values:
            data = np.vstack(blocks)
            values = np.concatenate(values)
            groups, first, compact = np.unique(np.concatenate(groups), return_index=True, return_inverse=True)
            penalty = np.concatenate(priorities)[first]
        else:
            data = np.zeros((0, 2*ng))
            values = compact = penalty = np.zeros(0)
        count = len(penalty)
        cap_p = self.pcap
        vbase = base.voltage[self.generator_bus]
        le = np.r_[np.maximum(-pr, -base.pg), np.maximum(-vr, self.vlo[self.generator_bus]-vbase)]
        ue = np.r_[np.minimum(pr, cap_p-base.pg), np.minimum(vr, self.vhi[self.generator_bus]-vbase)]
        if np.any(le > ue):
            return None
        box = list(zip(le, ue)) + [(None,None)]*ng + [(0.,None)]*count
        pmat = sp.vstack([
            sp.hstack([sp.diags(self.c1), sp.csr_matrix((ng,ng)), -sp.eye(ng), sp.csr_matrix((ng,count))]),
            sp.hstack([sp.diags(self.c2), sp.csr_matrix((ng,ng)), -sp.eye(ng), sp.csr_matrix((ng,count))])],
            format='csr')
        pcost = np.r_[-self.c1*base.pg, -self.c2*base.pg+(self.c2-self.c1)*self.kink]
        eq = sp.csr_matrix(np.r_[eq_row, np.zeros(ng+count)].reshape(1, -1))
        obj = np.r_[np.zeros(2*ng), np.ones(ng), rho*penalty]
        selected = np.zeros(len(values), dtype=bool)
        row_ids = np.arange(len(values))
        residual = -values.copy()
        best = None
        try:
            import gurobipy as gp
            if not hasattr(self, '_lp_env'):
                self._lp_env = gp.Env(empty=True)
                self._lp_env.setParam('OutputFlag', 0)
                self._lp_env.start()
            model = gp.Model(env=self._lp_env)
            model.Params.Threads = 1
            model.Params.Method = 1
            model.Params.FeasibilityTol = 1e-9
            model.Params.OptimalityTol = 1e-9
            model.Params.SimplexPricing = 3
            lower, upper = map(np.array, zip(*[(a if a is not None else -gp.GRB.INFINITY,
                                                 b if b is not None else gp.GRB.INFINITY) for a,b in box]))
            variables = model.addMVar(len(obj), lb=lower, ub=upper, obj=obj)
            model.addMConstr(eq, variables, '=', np.zeros(1))
            model.addMConstr(pmat, variables, '<', pcost)
        except Exception:
            model = None
        for separation in range(9):
            previous = selected.copy()
            if len(values):
                candidate = ~selected & ((residual > 2e-8) if separation else True)
                order = np.lexsort((-residual[candidate], compact[candidate]))
                contenders = row_ids[candidate][order]
                labels = compact[contenders]
                if len(contenders):
                    first = np.r_[True, labels[1:] != labels[:-1]]
                    take = first | np.r_[False, first[:-1]]
                    selected[contenders[take & ((residual[contenders] > -4e-4) | first)]] = True
                elif separation:
                    break
                active = np.flatnonzero(selected & (~previous if model is not None else True))
                allowance = sp.coo_matrix((-np.ones(len(active)), (np.arange(len(active)), compact[active])),
                                          shape=(len(active), count))
                cmat = sp.hstack([sp.csr_matrix(data[active]), sp.csr_matrix((len(active),ng)), allowance])
                if model is not None:
                    model.addMConstr(cmat.tocsr(), variables, '<', values[active])
                else:
                    matrix = sp.vstack([cmat,pmat], format='csr')
                    rhs = np.r_[values[active], pcost]
            else:
                matrix, rhs = pmat, pcost
            remaining = time_left-(time.monotonic()-start)
            if remaining < .1:
                break
            if model is not None:
                model.Params.TimeLimit = max(.1, min(6., remaining))
                try:
                    model.optimize()
                except gp.GurobiError:
                    model.dispose()
                    model = None
                    selected.fill(False)
                    continue
                if not model.SolCount:
                    break
                answer = variables.X
            else:
                res = linprog(obj, A_ub=matrix, b_ub=rhs, A_eq=eq, b_eq=[0.], bounds=box, method='highs-ds',
                              options={'threads': 1, 'time_limit': max(.1, min(9., remaining)),
                                       'primal_feasibility_tolerance': 1e-9, 'dual_feasibility_tolerance': 1e-8})
                if res.x is None or not res.success:
                    break
                answer = res.x
            move = answer[:2*ng]
            all_viols = data @ move - values
            soft = np.zeros(count)
            if count:
                np.maximum.at(soft, compact, all_viols)
            predicted = self.cost(base.pg+move[:ng]).sum() + rho * (penalty @ soft)
            if best is None or predicted < best[2]:
                best = (move[:ng], move[ng:], predicted)
            residual = all_viols - answer[3*ng:][compact] if count else all_viols
            if not len(residual) or np.max(residual) < 2e-8:
                break
        if model is not None:
            model.dispose()
        return best

    def polish(self, results, stop):
        for _ in range(4):
            _, worst, _ = self.metrics(results, 0.)
            if worst < 2e-10:
                return results
            if time.monotonic()+3. > stop:
                break
            margin = min(.0008, max(8e-6, worst*.5))
            pr = min(.008, max(.0015, worst*.22))
            vr = max(.00022, min(.001, .25*worst))
            step = self.subproblem(results, pr, vr, (.002,.01,.025),
                                   margin, 1e5, stop-time.monotonic())
            if step is None:
                break
            dp, dv, _ = step
            gb = self.generator_bus
            ps = np.clip(results[0].pg+dp, 0., self.pcap)
            vs = results[0].voltage.copy()
            vs[gb] = np.clip(vs[gb]+dv, self.vlo[gb], self.vhi[gb])
            try:
                results = self.evaluate(ps, vs, results)
            except RuntimeError:
                break
        return results

    def refine(self, original, stop):
        ng, n = self.ng, self.n
        gb = self.generator_bus
        base = original[0]
        free = abs(base.pg-self.kink) > 2e-4
        pfix = np.where(free, base.pg, self.kink)
        if not np.any(free & (pfix > 1e-3) & (pfix < self.pcap-1e-3)):
            return original
        alpha = self.alpha * free * np.maximum(0., np.minimum(pfix, self.pcap-pfix)-1e-4)**2
        alpha /= alpha.sum()
        margin = 9e-8
        columns = np.r_[np.flatnonzero(free), np.arange(ng,2*ng)]
        npfree = free.sum()
        scale = np.r_[np.ones(npfree), np.full(ng, .1)]
        center = np.r_[pfix[free], base.voltage[gb]]
        below = np.r_[np.where(pfix[free] < self.kink[free], 0., self.kink[free]), self.vlo[gb]]
        above = np.r_[np.where(pfix[free] < self.kink[free], self.kink[free], self.pcap[free]), self.vhi[gb]]
        bounds = list(zip((below-center)/scale, (above-center)/scale))
        gradient = np.r_[np.where(pfix[free] < self.kink[free], self.c1[free], self.c2[free]), np.zeros(ng)] * scale
        anchor = np.zeros(len(columns))
        active = [set() for _ in self.states]
        best = original
        best_cost, best_worst, _ = self.metrics(original, 0.)
        if best_worst > 2e-10:
            best_cost = float('inf')
        checked = original

        def controls(x):
            ctrl = center+x*scale
            ps = pfix.copy()
            ps[free] = ctrl[:npfree]
            vs = base.voltage.copy()
            vs[gb] = ctrl[npfree:]
            return ps, vs

        class BudgetEnd(Exception):
            pass

        for round_id in range(8):
            if time.monotonic()+4. > stop:
                break
            candidates = []
            for index, (state, res) in enumerate(zip(self.states, checked)):
                scores = res.viol.copy()
                scores[:n][res.pv] = -np.inf
                scores[n:2*n][res.pv] = -np.inf
                cutoff = -.001 if index == 0 else (-.00060 if round_id == 0 else -max(2e-8, margin*.75))
                for row in np.flatnonzero(scores > cutoff):
                    if row not in active[index]:
                        candidates.append((scores[row], index, row))
            for _, index, row in sorted(candidates, reverse=True)[:26 if round_id == 0 else 18]:
                active[index].add(row)
            if round_id and not candidates and best_cost < float('inf'):
                break
            sparse_active = [(i, np.array(sorted(ids), dtype=int)) for i, ids in enumerate(active) if i == 0 or ids]
            cache = [None, None, None]
            guesses = {i: checked[i] for i, ids in sparse_active}

            def constraint_data(x, derivatives=False):
                if time.monotonic()+2. > stop:
                    raise BudgetEnd
                if cache[0] is None or not np.array_equal(cache[0], x):
                    ps, vs = controls(x)
                    sols = []
                    residuals = []
                    for index, rows in sparse_active:
                        state = self.states[index]
                        sol = state.solve(ps, vs, guesses[index], alpha if not index else None)
                        sol.viol = state.limits(sol)
                        sols.append(sol)
                        residuals.append(-margin-sol.viol[rows])
                    cache[:] = x.copy(), (sols[0].delta, np.concatenate(residuals), sols), None
                if not derivatives:
                    return cache[1]
                if cache[2] is None:
                    matrices = []
                    for (index, rows), sol in zip(sparse_active, cache[1][2]):
                        state = self.states[index]
                        state.viol = sol.viol
                        mat, _, _, eq = state.cuts(sol, (0.,0.,0.), margin, fixed=rows)
                        if index == 0:
                            eq_row = eq[columns]*scale
                        matrices.append(-mat[:, columns]*scale)
                    cache[2] = eq_row, np.vstack(matrices)
                return cache[2]

            constraints = [{'type':'eq', 'fun':lambda x: constraint_data(x)[0],
                            'jac':lambda x: constraint_data(x, True)[0]}]
            if sum(map(len, active)):
                constraints.append({'type':'ineq', 'fun':lambda x: constraint_data(x)[1],
                                    'jac':lambda x: constraint_data(x, True)[1]})
            try:
                res = minimize(lambda x: gradient @ x, anchor, jac=lambda x: gradient,
                               method='SLSQP', bounds=bounds, constraints=constraints,
                               options={'maxiter': 100 if round_id == 0 else 65, 'ftol': 3e-11})
                ps, vs = controls(res.x)
                checked = self.evaluate(ps, vs, checked)
                cost, worst, _ = self.metrics(checked, 0.)
                print(f'Refine {round_id}: cost {cost:.10f}, worst {worst:.3g}, '
                      f'rows {sum(map(len, active))}, iterations {res.nit}', flush=True)
            except (BudgetEnd, RuntimeError, ValueError):
                break
            if worst < 2e-10 and cost < best_cost:
                best, best_cost = checked, cost
            anchor = res.x
            if worst < 2e-10 and res.success:
                break
        return best

    def export(self, results, output, exact):
        real, imag, vv, ww, pbal, qbal = (np.empty((self.ns, self.n)) for _ in range(6))
        branch = {key: [] for key in ('wr','wi','pf','qf','pt','qt','sigma','cs')}
        gen = {key: [] for key in ('pg','qg')}
        base = results[0]
        base_v = np.clip(base.voltage, self.vlo, self.vhi)
        base_pg = np.clip(base.pg, 0., self.pcap)
        delta = np.empty(self.ns-1)
        for index, (state, res) in enumerate(zip(self.states, results)):
            voltage = np.clip(res.voltage, self.vlo, self.vhi)
            if index:
                delta[index-1] = res.delta
                pg = np.clip(base_pg[state.gmask]+state.alpha*res.delta, 0, state.cap)
                mode = res.mode[state.gmask]
                gb = state.gb
                voltage[gb] = np.where(mode == 0, base_v[gb],
                                       np.where(mode > 0, np.minimum(voltage[gb], base_v[gb]),
                                                np.maximum(voltage[gb], base_v[gb])))
            else:
                pg = base_pg
            phasor = voltage*np.exp(1j*res.angle)
            z, sf, st = state.flows(phasor, voltage)
            inj = phasor * (state.ybus @ phasor).conj()
            qg = np.clip(inj.imag[state.gb]+self.qload[state.gb], state.qlo, state.qhi)
            if index:
                qg = np.where(mode > 0, state.qhi, np.where(mode < 0, state.qlo, qg))
            real[index], imag[index], vv[index], ww[index] = phasor.real, phasor.imag, voltage, voltage**2
            pbal[index], qbal[index] = -self.demand-inj.real, -self.qload-inj.imag
            pbal[index,state.gb] += pg
            qbal[index,state.gb] += qg
            sigma = np.maximum(0., np.maximum(
                np.abs(sf)-state.rating*np.where(state.isline,voltage[state.f],1.),
                np.abs(st)-state.rating*np.where(state.isline,voltage[state.t],1.)))
            if exact:
                if max(np.max(np.abs(pbal[index])), np.max(np.abs(qbal[index])), sigma.max()) > 3e-9:
                    raise RuntimeError('export failed exact-residual verification')
                sigma[:] = 0.
            for key, arr in zip(branch, (z.real,z.imag,sf.real,sf.imag,st.real,st.imag,sigma,sigma)):
                branch[key].append(arr)
            gen['pg'].append(pg)
            gen['qg'].append(qg)
        if exact:
            pbal.fill(0.)
            qbal.fill(0.)
        cg = self.cost(base_pg)
        cp, cq = np.abs(pbal), np.abs(qbal)
        cs = np.array([x.sum() for x in branch['cs']])
        state_charge = cp.sum(axis=1)+cq.sum(axis=1)+cs
        objective = cg.sum()+state_charge[0]+state_charge[1:].mean()
        decisions = dict(real=real, imag=imag, v=vv, w=ww, delta=delta, pbal=pbal, qbal=qbal, cp=cp, cq=cq, cg=cg)
        decisions.update({key: np.concatenate(val) for key,val in (branch | gen).items()})
        stream = io.BytesIO()
        np.savez_compressed(stream, **decisions)
        temp = output.with_name(output.name+'.tmp')
        with temp.open('w') as handle:
            json.dump({'npz_base64': base64.b64encode(stream.getvalue()).decode('ascii'), 'objective': float(objective)}, handle)
        os.replace(temp, output)
        print(f'Export objective={objective:.10f} zero-slack={exact}', flush=True)


def main():
    stop = START + SECONDS - min(12., max(2., SECONDS*.08))
    grid = Grid(Path(sys.argv[1]))
    output = Path(sys.argv[2])
    gb = grid.generator_bus
    ps = grid.kink.copy()
    vs = np.clip(np.full(grid.n, 1.018), grid.vlo, grid.vhi)
    try:
        results = grid.evaluate(ps, vs)
    except RuntimeError:
        ps = grid.demand[gb].copy()
        spare = grid.pcap-ps
        ps += (grid.demand.sum()+1.5-ps.sum()) * spare / spare.sum()
        results = grid.evaluate(ps, vs)
    pr, vr = .052, .0035
    rho = 55.
    guard = 4e-7
    cost, worst, penalty = grid.metrics(results, guard)
    best = (not (worst < 2e-10), penalty if worst >= 2e-10 else 0., cost)
    grid.export(results, output, exact=not best[0])
    last = time.monotonic()
    best_sol = results
    stuck = 0
    last_polish = -10
    last_refine = -100
    for iteration in range(1500):
        if time.monotonic() + 1. < stop:
            step = grid.subproblem(results, pr, vr, (max(.00012,vr*.58), max(.001,pr*.36), max(.002,vr*6.0)),
                                   guard, rho, stop-time.monotonic())
        else:
            break
        if step is None:
            pr *= .45
            vr *= .45
            if pr < 1e-7:
                break
            continue
        dp, dv, predicted = step
        merit = cost+rho*penalty
        vset = results[0].voltage.copy()
        vset[gb] = np.clip(vset[gb]+dv, grid.vlo[gb], grid.vhi[gb])
        try:
            trial = grid.evaluate(np.clip(results[0].pg+dp, 0, grid.pcap), vset, results)
        except (RuntimeError, ValueError):
            trial = None
        if trial:
            tc, tw, tl = grid.metrics(trial, guard)
            key = (not (tw < 2e-10), tl if tw >= 2e-10 else 0., tc)
            if key < best:
                best, best_sol = key, trial
                if (not best[0] and (last + 18. < time.monotonic() or not getattr(main,'exact',False))) or last+45. < time.monotonic():
                    grid.export(best_sol, output, exact=not best[0])
                    last = time.monotonic()
                    main.exact = not best[0]
            gain = merit-(tc+rho*tl)
        else:
            tc, tw, tl, gain = 1e10, 1e10, 1e10, -1e10
        model_gain = merit-predicted
        if gain >= max(1e-10, .055*model_gain):
            ratio = gain/max(model_gain, 1e-10)
            results, cost, worst, penalty = trial, tc, tw, tl
            if ratio > .75:
                pr, vr = min(.18,pr*1.36), min(.012,vr*1.36)
            elif ratio < .30:
                pr, vr = pr*.74, vr*.74
            stuck = stuck+1 if gain < 1e-7 else 0
            if iteration < 20 or iteration % 10 == 0:
                print(f'{iteration:4d} cost {cost:.9f} worst {worst:.4g} loss {penalty:.3g} trust {pr:.3g} ratio {ratio:.3g}', flush=True)
        else:
            pr, vr = pr*.48, vr*.48
            stuck += 1
            if iteration < 20 or iteration % 10 == 0:
                print(f'{iteration:4d} rejected c {tc:.8f} worst {tw:.4g} loss {tl:.3g} trust {pr:.3g} gain {gain:.3g}/{model_gain:.3g}', flush=True)
        if (0. < worst < .002 and iteration >= last_polish+9
                and (best[0] or cost < best[2]-.0001) and time.monotonic()+12. < stop):
            last_polish = iteration
            clean = grid.polish(results, stop)
            cc, cw, cl = grid.metrics(clean, guard)
            clean_key = (cw >= 2e-10, cl if cw >= 2e-10 else 0., cc)
            if clean_key < best:
                best, best_sol = clean_key, clean
                grid.export(best_sol, output, exact=not best[0])
                last = time.monotonic()
                main.exact = not best[0]
        if (not best[0] and iteration >= 7 and (iteration >= last_refine+20)
                and time.monotonic()+28. < stop):
            last_refine = iteration
            polished = grid.refine(best_sol, min(stop-3., time.monotonic()+57.))
            cc, cw, cl = grid.metrics(polished, guard)
            if cw < 2e-10 and cc < best[2]:
                best, best_sol = (False, 0., cc), polished
                grid.export(best_sol, output, exact=True)
                last = time.monotonic()
                main.exact = True
                if cc < cost:
                    results, cost, worst, penalty = polished, cc, cw, cl
                    pr, vr, stuck = .012, .002, 0
        if pr < 2e-6 or stuck > 14:
            if rho >= 1.e5 or (not best[0] and penalty < 1.e-12):
                break
            rho *= 4.
            pr, vr, stuck = .014, .002, 0
            if not best[0]:
                results = best_sol
                cost, worst, penalty = grid.metrics(results, guard)
            print(f'New penalty weight {rho:g}', flush=True)
    if not best[0] and time.monotonic()+15. < stop:
        polished = grid.refine(best_sol, stop-2.)
        cc, cw, _ = grid.metrics(polished, guard)
        if cw < 2e-10 and cc < best[2]:
            best, best_sol = (False, 0., cc), polished
    grid.export(best_sol, output, exact=not best[0])


if __name__ == '__main__':
    main()
