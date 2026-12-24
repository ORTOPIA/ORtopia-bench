import os
import sys
import time
import json
import math
import base64
import io
import itertools
from pathlib import Path
import warnings

for variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import gurobipy as gp
from gurobipy import GRB


class Instance:
    def __init__(self, filename, output):
        path = Path(filename)
        cfg = json.loads(path.read_text())
        with np.load(path.parent / cfg['data_file'], allow_pickle=False) as data:
            self.sites = data['site']
            self.xy = data['customer']
            self.q = data['demand']
            self.radius = data['radius']
            self.cap = data['capacity']
            self.fixed = data['fixed'] * float(cfg.get('facility_weight', 1.0))
        self.payload = float(cfg['payload'])
        self.limit = float(cfg['length_limit'])
        self.aw = float(cfg['direct_weight'])
        self.rw = float(cfg['route_weight'])
        self.m, self.n = len(self.sites), len(self.xy)
        self.dist = np.linalg.norm(self.sites[:, None] - self.xy, axis=2)
        self.edge = np.linalg.norm(self.xy[:, None] - self.xy, axis=2)
        self.eligible = self.dist <= self.radius[:, None]
        self.minfleet = int(math.ceil(self.q[~self.eligible.any(axis=0)].sum() / self.payload))
        self.maxk = min(self.n, int(self.payload // self.q.min()))
        self.out = Path(output)
        self.best = math.inf
        self.selected = None
        self._arcid = None

    def export(self, column_set, selected):
        homes = column_set.home[selected]
        load = np.bincount(homes % self.m, weights=column_set.load[selected], minlength=self.m)
        modules = np.where(load > 0, np.maximum(1, np.ceil(load / self.cap)), 0).astype(np.int64)
        value = float(column_set.cost[selected].sum() + self.fixed @ modules)
        if value >= self.best - 1e-7:
            return False
        paths = column_set.path[selected]
        flat = paths[paths >= 0]
        if len(flat) != self.n or not np.all(np.bincount(flat, minlength=self.n) == 1):
            raise ValueError('not exact cover')
        if np.count_nonzero(homes < self.m) < self.minfleet:
            raise ValueError('fleet bound')
        direct, served, first, last = (np.zeros((self.m, self.n), dtype=np.bool_) for _ in range(4))
        arcs = []
        objective = float(self.fixed @ modules)
        for home, row in zip(homes, paths):
            customers = row[row >= 0]
            if home >= self.m:
                depot = home - self.m
                assert len(customers) == 1 and self.eligible[depot, customers[0]]
                direct[depot, customers[0]] = True
                objective += self.aw * self.dist[depot, customers[0]]
            else:
                depot = home
                length = self.dist[depot, customers[0]] + self.dist[depot, customers[-1]]
                assert self.q[customers].sum() <= self.payload
                if len(customers) > 1:
                    length += self.edge[customers[:-1], customers[1:]].sum()
                    if self._arcid is None:
                        legs = self.dist[:, :, None] + self.edge + self.dist[:, None, :]
                        allowed = (legs <= self.limit) & (self.q[:, None] + self.q <= self.payload)
                        allowed[:, np.arange(self.n), np.arange(self.n)] = False
                        self._arcid = np.full(allowed.shape, -1, dtype=np.int32)
                        self._arcid[allowed] = np.arange(np.count_nonzero(allowed), dtype=np.int32)
                    arc_ids = self._arcid[depot, customers[:-1], customers[1:]]
                    assert np.all(arc_ids >= 0)
                    arcs.extend(arc_ids.tolist())
                assert length <= self.limit + 1e-9
                objective += self.rw * length
                served[depot, customers] = True
                first[depot, customers[0]] = True
                last[depot, customers[-1]] = True
        assert abs(objective - value) < 1e-5
        stream = io.BytesIO()
        np.savez_compressed(stream, modules=modules, direct=direct, served=served, first=first,
                            last=last, active_arcs=np.array(sorted(arcs), dtype=np.int64))
        temporary = self.out.with_name(self.out.name + '.tmp')
        temporary.write_text(json.dumps({'npz_base64': base64.b64encode(stream.getvalue()).decode(),
                                         'objective': objective}, separators=(',', ':')))
        os.replace(temporary, self.out)
        self.best = objective
        self.selected = np.array(selected, dtype=np.int32)
        print(f'Incumbent {objective:.6f}, modules {modules.tolist()}, '
              f'routes {first.sum()}, direct {direct.sum()}', flush=True)
        return True


class Pool:
    def __init__(self, inst):
        self.inst = inst
        self.pieces = []
        self.home = self.path = self.cost = self.load = None

    def append(self, path, home, cost, load):
        if len(home):
            pad = np.full((len(home), self.inst.maxk), -1, dtype=np.int16)
            pad[:, :path.shape[1]] = path
            self.pieces.append((pad, np.asarray(home, dtype=np.int8), np.asarray(cost, dtype=np.float64),
                                np.asarray(load, dtype=np.int16)))

    def flush(self):
        if not self.pieces:
            return
        if self.home is not None:
            self.pieces.insert(0, (self.path, self.home, self.cost, self.load))
        self.path, self.home, self.cost, self.load = map(np.concatenate, zip(*self.pieces))
        self.pieces.clear()

    def singles(self):
        inst = self.inst
        home, cust = np.nonzero(inst.eligible)
        self.append(cust[:, None], home + inst.m, inst.aw * inst.dist[home, cust], inst.q[cust])
        home, cust = np.nonzero((2 * inst.dist <= inst.limit) & (inst.q <= inst.payload))
        self.append(cust[:, None], home, 2 * inst.rw * inst.dist[home, cust], inst.q[cust])
        self.flush()
        self.ns = len(self.home)
        order = np.lexsort((self.cost, self.path[:, 0]))
        simple = order[np.r_[True, np.diff(self.path[order, 0]) != 0]]
        if len(simple) == inst.n and np.count_nonzero(self.home[simple] < inst.m) < inst.minfleet:
            replace = np.full(inst.n, -1, dtype=int)
            for idx in np.argsort(self.cost[:self.ns])[::-1]:
                if self.home[idx] < inst.m:
                    replace[self.path[idx, 0]] = idx
            candidates = np.flatnonzero((replace >= 0) & (self.home[simple] >= inst.m))
            ranked = candidates[np.argsort(self.cost[replace[candidates]] - self.cost[simple[candidates]])]
            need = inst.minfleet - np.count_nonzero(self.home[simple] < inst.m)
            simple[ranked[:need]] = replace[ranked[:need]]
        inst.export(self, simple)

    def columns(self, group, depot_slack, dual=None, rclimit=math.inf):
        inst = self.inst
        length, order = shortest_routes(inst, group)
        loads = inst.q[group].sum(axis=1)
        cost = inst.rw * length
        best = np.argmin(cost, axis=0)
        toler = np.minimum(depot_slack, inst.fixed[best] * np.ceil(loads / inst.cap[best]))
        valid = (length <= inst.limit) & (cost <= np.min(cost, axis=0) + toler + 1e-8)
        if dual is not None:
            reduced = cost - dual[:inst.n][group].sum(axis=1) - dual[-1] - dual[inst.n:-1, None] * loads
            valid &= reduced <= rclimit
        home, row = np.nonzero(valid)
        self.append(order[home, row], home, cost[home, row], loads[row])


def shortest_routes(inst, group):
    count, size = group.shape
    m = inst.m
    ii = np.arange(count)[None, :]
    dd = np.arange(m)[:, None]
    radial = inst.dist[:, group]
    edge = inst.edge[group[:, :, None], group[:, None, :]]
    if size <= 4:
        best = np.full((m, count), np.inf)
        order = np.empty((m, count, size), dtype=np.int16)
        for perm in itertools.permutations(range(size)):
            if perm[0] > perm[-1]:
                continue
            internal = sum(edge[:, left, right] for left, right in zip(perm[:-1], perm[1:]))
            trial = radial[:, :, perm[0]] + radial[:, :, perm[-1]] + internal
            improve = trial < best
            np.minimum(best, trial, out=best)
            home, idx = np.nonzero(improve)
            order[home, idx] = group[idx[:, None], perm]
        return best, order
    full = (1 << size) - 1
    states = [None] * (full + 1)
    pred = np.empty((full + 1, size, m, count), dtype=np.int8)
    for end in range(size):
        states[1 << end] = {end: radial[:, :, end]}
    for mask in range(1, full + 1):
        if states[mask] is not None:
            continue
        state = {}
        for end in range(size):
            if not mask >> end & 1:
                continue
            earlier = states[mask ^ (1 << end)]
            best = None
            for last, part in earlier.items():
                trial = part + edge[None, :, last, end]
                if best is None:
                    best = trial
                    pred[mask, end].fill(last)
                else:
                    better = trial < best
                    np.minimum(best, trial, out=best)
                    pred[mask, end][better] = last
            state[end] = best
        states[mask] = state
    finals = np.stack([states[full][end] + radial[:, :, end] for end in range(size)])
    end = np.argmin(finals, axis=0)
    cost = finals[end, dd, ii]
    mask = np.full((m, count), full, dtype=np.int16)
    order = np.empty((m, count, size), dtype=np.int16)
    for pos in range(size - 1, -1, -1):
        order[:, :, pos] = group[ii, end]
        if pos:
            old = end
            end = pred[mask, end, dd, ii]
            mask ^= 1 << old
    return cost, order


def clique_groups(inst, graph, old=None, diameter=None):
    max_forward = max(map(np.count_nonzero, np.triu(graph, 1)))
    adjacency = np.full((inst.n, max_forward), -1, dtype=np.int16)
    for cust, possible in enumerate(np.triu(graph, 1)):
        neighbors = np.flatnonzero(possible)
        adjacency[cust, :len(neighbors)] = neighbors
    state = np.arange(inst.n, dtype=np.int16)[:, None]
    load = inst.q.copy()
    for size in range(2, inst.maxk + 1):
        next_state, next_load = [], []
        for offset in range(0, len(state), 10000):
            part = state[offset:offset + 10000]
            neighbors = adjacency[part[:, -1]]
            total = load[offset:offset + len(part), None] + inst.q[neighbors]
            valid = (neighbors >= 0) & (total <= inst.payload)
            for pos in range(size - 2):
                valid &= graph[part[:, pos, None], neighbors]
            if diameter is not None:
                for pos in range(size - 1):
                    valid &= inst.edge[part[:, pos, None], neighbors] <= diameter[part[:, pos, None], neighbors]
            row, col = np.nonzero(valid)
            if len(row):
                new = np.column_stack((part[row], neighbors[row, col]))
                next_state.append(new)
                next_load.append(total[row, col])
                if old is not None:
                    keep = np.zeros(len(new), dtype=bool)
                    for left in range(size - 1):
                        for right in range(left + 1, size):
                            keep |= ~old[new[:, left], new[:, right]]
                    new = new[keep]
                if len(new):
                    yield size, new
        if not next_state:
            break
        state, load = np.concatenate(next_state), np.concatenate(next_load)


def generate(pool, graph, stop, old=None, dual=None, slack=30., gate=math.inf):
    start = time.monotonic()
    counts = np.zeros(pool.inst.maxk + 1, dtype=int)
    for size, groups in clique_groups(pool.inst, graph, old):
        counts[size] += len(groups)
        batch = 1800 if size <= 5 else 600
        for offset in range(0, len(groups), batch):
            if time.monotonic() >= stop:
                pool.flush()
                return False
            pool.columns(groups[offset:offset + batch], slack, dual, gate)
    pool.flush()
    print(f'Generated {counts.tolist()} sets; pool {len(pool.home)} in {time.monotonic()-start:.1f}s', flush=True)
    return True


def pricing(pool, dual, threshold, stop):
    inst = pool.inst
    n = inst.n
    ix = np.arange(n)
    cap = int(inst.payload)
    gates = threshold + dual[-1]
    edge = inst.rw * inst.edge.copy()
    edge[ix,ix] = np.inf
    sizes = np.arange(cap+1)[:,None] - inst.q[None,:]
    sizes = np.maximum(0, sizes)
    for h in range(inst.m):
        base = inst.rw * inst.dist[h]
        gain = dual[:n] + dual[n+h] * inst.q
        steps = edge - gain[None,:]
        best = np.empty((cap+1,n))
        second = np.empty((cap+1,n))
        next1 = np.full((cap+1,n),-1,dtype=np.int16)
        best[0] = second[0] = base
        for r in range(1,cap+1):
            v = best[sizes[r],ix][None,:] + np.where(next1[sizes[r],ix][None,:] == ix[:,None], second[sizes[r],ix][None,:] - best[sizes[r],ix][None,:], 0.)
            v += steps
            v[:,inst.q>r] = np.inf
            chosen = np.argmin(v,axis=1)
            next1[r] = chosen
            best[r] = v[ix,chosen]
            v[ix,chosen] = np.inf
            second[r] = np.minimum(base, v.min(axis=1))
            next1[r,best[r] >= base] = -1
            best[r] = np.minimum(best[r],base)
        states = [(ix[:,None].astype(np.int16),base-gain,cap-inst.q,base)]
        result = []
        for length in range(1,inst.maxk):
            later = []
            for data in states:
                rows, red, rem, dist = data
                for offset in range(0,len(rows),1200):
                    if time.monotonic() > stop:
                        yield from result
                        return
                    path, cost, avail, traveled = [r[offset:offset+1200] for r in data]
                    last = path[:,-1]
                    r = avail[:,None] - inst.q
                    b = best[r,ix]
                    lb = np.where(next1[r,ix] != last[:,None], b, second[r,ix])
                    partial = cost[:,None] + steps[last]
                    valid = (r>=0)&(partial+lb<=gates+1e-8)
                    for j in range(length-1):
                        valid[np.arange(len(path)),path[:,j]]=False
                    r0, node = np.nonzero(valid)
                    if not len(node):
                        continue
                    remn = r[r0,node]
                    redn = partial[r0,node]
                    pathn = np.column_stack((path[r0],node.astype(np.int16)))
                    dn = traveled[r0]+inst.edge[last[r0],node]
                    finish = dn + inst.dist[h,node]
                    ok = finish<=inst.limit
                    collect = ok & (node>pathn[:,0]) & (redn+base[node]<=gates+1e-8)
                    later.append((pathn[ok],redn[ok],remn[ok],dn[ok]))
                    if np.any(collect):
                        result.append((h,pathn[collect],finish[collect]))
            if later:
                states = [tuple(np.concatenate(a) for a in zip(*later))]
            else:
                states = []
        yield from result
        result.clear()

def route_key(path, home):
    combined = np.ascontiguousarray(np.column_stack((home.astype(np.int16), np.sort(path, axis=1))))
    return combined.view(np.dtype((np.void, combined.dtype.itemsize * combined.shape[1]))).ravel()


def add_priced(pool, dual, threshold, stop):
    if dual is None:
        return 0
    started = time.monotonic()
    old = len(pool.home)
    old_keys = route_key(pool.path, pool.home)
    old_order = np.argsort(old_keys)
    old_keys = old_keys[old_order]
    grouped = {}
    for depot, path, distance in pricing(pool, dual, threshold, stop):
        grouped.setdefault(depot, []).append((path, distance))
    for depot, pieces in grouped.items():
        rows = sum(len(path) for path, _ in pieces)
        pad = np.full((rows, pool.inst.maxk), -1, dtype=np.int16)
        distance = np.concatenate([distance for _, distance in pieces])
        home = np.full(rows, depot, dtype=np.int8)
        offset = 0
        for path, _ in pieces:
            pad[offset:offset+len(path), :path.shape[1]] = path
            offset += len(path)
        keys = route_key(pad, home)
        cost = pool.inst.rw * distance
        order = np.lexsort((cost, keys))
        keys = keys[order]
        unique = np.r_[True, keys[1:] != keys[:-1]]
        order, keys = order[unique], keys[unique]
        present = np.minimum(np.searchsorted(old_keys, keys), len(old_keys) - 1)
        cold = (old_keys[present] != keys) | (pool.cost[old_order[present]] - cost[order] > 1e-8)
        order = order[cold]
        paths = pad[order]
        loads = np.where(paths >= 0, pool.inst.q[paths], 0).sum(axis=1)
        pool.append(paths, home[order], cost[order], loads)
    pool.flush()
    added = len(pool.home) - old
    print(f'Pricing at {threshold:g}: {added} new columns in {time.monotonic()-started:.1f}s', flush=True)
    return added


def matrix(pool, indices):
    inst = pool.inst
    path = pool.path[indices]
    home = pool.home[indices]
    route = home < inst.m
    node_x, node_y = np.nonzero(path.T >= 0)
    cols = np.concatenate((node_y, np.arange(len(indices)), np.flatnonzero(route), len(indices) + np.arange(inst.m)))
    rows = np.concatenate((path[node_y, node_x], inst.n + home.astype(np.int32) % inst.m,
                           np.full(route.sum(), inst.n + inst.m), inst.n + np.arange(inst.m)))
    values = np.concatenate((np.ones(len(node_y)), pool.load[indices], np.ones(route.sum()), -inst.cap))
    return sp.csc_matrix((values, (rows, cols)), shape=(inst.n + inst.m + 1, len(indices) + inst.m))


def build_model(env, pool, indices, integer=False, fixed=None):
    inst = pool.inst
    mod = gp.Model(env=env)
    mod.Params.Threads = 2
    coeff = np.concatenate((pool.cost[indices], inst.fixed))
    ub = np.concatenate((np.ones(len(indices)) if integer else np.full(len(indices), np.inf),
                         np.ceil(inst.q.sum() / inst.cap)))
    x = mod.addMVar(len(coeff), ub=ub, obj=coeff)
    if integer:
        x[:len(indices)].vtype = GRB.BINARY
        x[len(indices):].vtype = GRB.INTEGER
    mat = matrix(pool, indices)
    rhs = np.r_[np.ones(inst.n), np.zeros(inst.m), inst.minfleet]
    if fixed is not None and len(fixed):
        rhs -= mat.dtype.type(1) * np.asarray(matrix(pool, fixed)[:, :len(fixed)].sum(axis=1)).ravel()
    sense = np.array(['='] * inst.n + ['<'] * inst.m + ['>'])
    constraints = mod.addMConstr(mat, x, sense, rhs)
    mod.update()
    return mod, x, constraints


def lp_relaxation(env, pool, stop):
    start = time.monotonic()
    inst = pool.inst
    indices = np.arange(len(pool.home))
    mat = matrix(pool, indices)
    objective = np.r_[pool.cost, inst.fixed]
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        result = linprog(objective, A_ub=sp.vstack((mat[inst.n:-1], -mat[-1])),
                         b_ub=np.r_[np.zeros(inst.m), -inst.minfleet],
                         A_eq=mat[:inst.n], b_eq=np.ones(inst.n), bounds=(0, None),
                         method='highs-ipm', options={'time_limit': max(.1, stop - time.monotonic()), 'threads': 2})
    if result.success:
        dual = np.r_[result.eqlin.marginals, result.ineqlin.marginals[:-1], -result.ineqlin.marginals[-1]]
        primal = result.x[:-inst.m]
        reduced = objective[:-inst.m] - mat[:, :-inst.m].T @ dual
        print(f'LP {result.fun:.6f} after {time.monotonic()-start:.1f}s', flush=True)
        return dual, primal, reduced
    print(f'LP status {result.message} after {time.monotonic()-start:.1f}s', flush=True)
    fallback = np.minimum(inst.aw * np.where(inst.eligible, inst.dist, np.inf).min(axis=0), 2.0 * inst.dist.min(axis=0))
    return None, np.zeros(len(indices)), pool.cost - np.where(pool.path >= 0, fallback[pool.path], 0.0).sum(axis=1)


def priorities(pool, primal, reduced):
    points = np.count_nonzero(pool.path >= 0, axis=1)
    order = np.argsort(reduced / np.sqrt(points) - 4 * np.minimum(primal, .5), kind='stable')
    return order.astype(np.int32)


def optimize(env, pool, indices, stop, fixed=None, focus=1, seed=0, incumbent_callback=True, forced=None, quiet=False, anchor=None, perturb=0.):
    inst = pool.inst
    start = time.monotonic()
    if stop - start < .15 or len(indices) == 0:
        return
    if fixed is None:
        fixed = np.empty(0, dtype=np.int32)
    chosen = inst.selected if anchor is None else anchor
    needs = chosen[~np.isin(chosen, fixed)]
    count = 2000 - inst.m - len(needs)
    indices = np.union1d(indices[~np.isin(indices, needs)][:count], needs).astype(np.int32)
    mod, x, _ = build_model(env, pool, indices, integer=True, fixed=fixed)
    mod.Params.MIPFocus = focus
    mod.Params.Seed = seed
    if perturb:
        generator = np.random.default_rng(seed * 137 + 1712)
        shift = generator.normal(0., perturb, len(indices))
        shift[np.searchsorted(indices, needs)] += .45 * perturb
        x[:len(indices)].obj = pool.cost[indices] + shift
    mod.Params.Heuristics = .25 if focus == 1 else .07
    if forced is not None:
        x[len(indices):].lb = forced
        x[len(indices):].ub = forced
    flag = np.zeros(len(indices), dtype=float)
    flag[np.searchsorted(indices, needs)] = 1
    loads = np.bincount(pool.home[chosen] % inst.m, weights=pool.load[chosen], minlength=inst.m)
    modub = np.maximum(loads > 0, np.ceil(loads / inst.cap))
    if forced is None or np.all(modub <= forced):
        x.Start = np.r_[flag, modub if forced is None else forced]
    mod.Params.TimeLimit = max(.05, stop - time.monotonic())
    mod.Params.MIPGap = 0.00001

    def callback(model, where):
        if where == GRB.Callback.MIPSOL:
            solution = model.cbGetSolution(x)
            use = indices[solution[:len(indices)] > .5]
            obj = solution[-inst.m:] @ inst.fixed + pool.cost[use].sum() + pool.cost[fixed].sum()
            if obj >= inst.best - 1e-6:
                return
            try:
                inst.export(pool, np.concatenate((fixed, use)))
            except (ValueError, AssertionError) as err:
                print('Rejected incumbent:', err, file=sys.stderr)

    mod.optimize(callback if incumbent_callback else None)
    result = chosen
    if mod.SolCount:
        result = np.concatenate((fixed, indices[x.X[:len(indices)] > .5]))
        inst.export(pool, result)
    if not quiet:
        print(f'MIP {len(indices)} ({len(fixed)} fixed), {time.monotonic()-start:.1f}s, '
              f'bound {mod.ObjBound + pool.cost[fixed].sum():.4f}', flush=True)
    mod.dispose()
    return result


def optimize_wide(pool, indices, stop, locked=None, forced=None, seed=0):
    from scipy.optimize._highspy import _core as highspy

    inst = pool.inst
    started = time.monotonic()
    if stop - started < .6:
        return
    if locked is None:
        locked = np.empty(0, dtype=np.int32)
    chosen = inst.selected
    needs = chosen[~np.isin(chosen, locked)]
    indices = np.union1d(indices, needs)
    count = len(indices)
    mat = matrix(pool, indices)
    rhs = np.r_[np.ones(inst.n), np.zeros(inst.m), inst.minfleet]
    if len(locked):
        rhs -= np.asarray(matrix(pool, locked)[:, :len(locked)].sum(axis=1)).ravel()
    minrow = rhs.copy()
    maxrow = rhs.copy()
    minrow[inst.n:-1] = -np.inf
    maxrow[-1] = np.inf
    modlower = np.zeros(inst.m) if forced is None else np.array(forced, dtype=float)
    modupper = np.ceil(inst.q.sum() / inst.cap) if forced is None else np.array(forced, dtype=float)
    lp = highspy.HighsLp()
    lp.num_col_ = count + inst.m
    lp.num_row_ = mat.shape[0]
    lp.col_cost_ = np.r_[pool.cost[indices], inst.fixed]
    lp.col_lower_ = np.r_[np.zeros(count), modlower]
    lp.col_upper_ = np.r_[np.ones(count), modupper]
    lp.row_lower_ = minrow
    lp.row_upper_ = maxrow
    lp.integrality_ = [highspy.HighsVarType.kInteger] * lp.num_col_
    sparse = highspy.HighsSparseMatrix()
    sparse.format_ = highspy.MatrixFormat.kColwise
    sparse.num_col_, sparse.num_row_ = lp.num_col_, lp.num_row_
    sparse.start_, sparse.index_, sparse.value_ = mat.indptr, mat.indices, mat.data
    lp.a_matrix_ = sparse
    solver = highspy._Highs()
    for key, val in {'time_limit': max(.1, stop-time.monotonic()), 'threads': 2,
                     'output_flag': bool(int(os.environ.get('WIDE_LOG', '0'))),
                     'random_seed': seed, 'mip_heuristic_effort': .20, 'mip_rel_gap': 1e-5}.items():
        solver.setOptionValue(key, val)
    assert solver.passModel(lp) == highspy.HighsStatus.kOk
    vec = np.zeros(lp.num_col_, dtype=np.float64)
    vec[np.searchsorted(indices, needs)] = 1
    loads = np.bincount(pool.home[chosen] % inst.m, weights=pool.load[chosen], minlength=inst.m)
    vec[-inst.m:] = np.ceil(loads / inst.cap) if forced is None else forced
    solver.setSolution(lp.num_col_, np.arange(lp.num_col_, dtype=np.int32), vec)

    def save(solution):
        vals = np.asarray(solution)
        if vals.shape != (lp.num_col_,):
            return
        columns = indices[vals[:count] > .5]
        try:
            inst.export(pool, np.concatenate((locked, columns)))
        except (ValueError, AssertionError) as error:
            print(f'Rejected HiGHS solution: {error}', file=sys.stderr)

    solver.run()
    sol = solver.getSolution()
    if sol.value_valid:
        save(sol.col_value)
    info = solver.getInfo()
    print(f'Wide MIP {count} ({len(locked)} locked) in {time.monotonic()-started:.1f}s, '
          f'nodes {info.mip_node_count}, bound {info.mip_dual_bound+pool.cost[locked].sum():.4f}', flush=True)


def knn_graph(score, k):
    nearest = np.argsort(score, axis=1)[:, 1:k + 1]
    graph = np.zeros(score.shape, dtype=bool)
    graph[np.arange(len(graph))[:, None], nearest] = True
    return graph | graph.T


def greedy(pool, stop):
    inst = pool.inst
    incumbent = inst.selected
    rng = np.random.default_rng(4025)
    basecost = np.zeros(inst.n + 1)
    basecost[pool.path[incumbent, 0]] = pool.cost[incumbent]
    saving = basecost[pool.path].sum(axis=1) - pool.cost
    counts = np.sum(pool.path >= 0, axis=1)
    potential = np.flatnonzero((counts > 1) & (saving > 0))
    saving = saving[potential]
    paths = pool.path[potential]
    trial = 0
    while time.monotonic() < stop:
        power = rng.uniform(.1, 1.8) if trial else .8
        score = saving / counts[potential] ** power
        if trial:
            score *= rng.uniform(1 - trial % 6 * .09, 1 + trial % 6 * .09, len(score))
        order = np.argsort(-score)
        free = [True] * inst.n + [True]
        selected = []
        for i in order:
            row = paths[i]
            if all(free[j] for j in row):
                selected.append(potential[i])
                for j in row:
                    if j >= 0:
                        free[j] = False
        selected.extend(incumbent[np.asarray(free)[pool.path[incumbent, 0]]].tolist())
        if np.count_nonzero(pool.home[selected] < inst.m) >= inst.minfleet:
            inst.export(pool, np.asarray(selected, dtype=np.int32))
        trial += 1


def LP_neighborhood(pool, options, locked, modules, stop, rng, noisy):
    inst = pool.inst
    if len(options) <= 2000 - inst.m or stop - time.monotonic() < .25:
        return options
    mat = matrix(pool, options)[:, :len(options)]
    closed = pool.path[locked]
    rhs = np.ones(inst.n, dtype=np.float64)
    rhs[closed[closed >= 0]] = 0
    occupied = np.bincount(pool.home[locked] % inst.m, weights=pool.load[locked], minlength=inst.m)
    upper = np.floor(inst.cap * modules + 1e-9) - occupied
    fleet = max(0, inst.minfleet - np.count_nonzero(pool.home[locked] < inst.m))
    route = mat[-1] if fleet else None
    lhs = mat[inst.n:-1] if route is None else sp.vstack((mat[inst.n:-1], -route))
    lim = upper if route is None else np.r_[upper, -fleet]
    scaled_costs = pool.cost[options]
    if noisy:
        scaled_costs = scaled_costs + rng.normal(0, noisy, len(options))
    opened = np.flatnonzero(rhs)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        lp = linprog(scaled_costs, A_eq=mat[opened], b_eq=rhs[opened],
                     A_ub=lhs, b_ub=lim, method='highs-ds',
                     options={'threads': 2, 'time_limit': min(1.6, max(.1, stop-time.monotonic()))})
    if not lp.success:
        return options
    sizes = np.count_nonzero(pool.path[options] >= 0, axis=1)
    score = lp.lower.marginals / np.sqrt(sizes) - 3 * np.minimum(lp.x, 1.)
    return options[np.argsort(score, kind='stable')]


def choose_region(pool, chosen, rng, trial, target, score, anchors):
    inst = pool.inst
    path = pool.path[chosen]
    lengths = np.maximum(1, np.count_nonzero(path >= 0, axis=1))
    sum_rc = np.maximum(0, score[chosen])
    h = trial % 12
    if anchors:
        center = anchors.pop(0)
    elif h in (5, 8, 10):
        prob = (1.3 + np.minimum(10, sum_rc)) ** 1.6
        pivot = rng.choice(len(chosen), p=prob/prob.sum())
        center = rng.choice(path[pivot, :lengths[pivot]])
    else:
        center = rng.integers(inst.n)
    if h in (2, 3, 10, 11):
        angle = rng.uniform(0, np.pi)
        coord = inst.xy - inst.xy[center]
        projection = coord @ [np.cos(angle), np.sin(angle)]
        distance = np.hypot(projection, rng.uniform(.25,.7) * (coord @ [-np.sin(angle), np.cos(angle)]))
    elif h in (6, 7):
        depot = rng.integers(inst.m)
        distance = inst.edge[center] + rng.uniform(.1,.4) * inst.dist[depot]
    else:
        distance = inst.edge[center]
    metric = np.min(np.where(path >= 0, distance[path], np.inf), axis=1)
    if h in (0, 8, 11):
        metric = metric - rng.uniform(.2,.7) * np.minimum(8,sum_rc) + rng.uniform(0,2.5,len(metric))
    rank = np.argsort(metric)
    open_route = np.zeros(len(chosen), dtype=bool)
    open_route[rank[:np.searchsorted(lengths[rank].cumsum(), target)+1]] = True
    return open_route


def neighborhood_search(env, pool, order, reduced, stop, budget, phase=0):
    inst = pool.inst
    rng = np.random.default_rng(90823 + phase * 2111)
    options = order[:min(100000, len(order))]
    path = pool.path[options]
    stale = 0
    anchor = None
    kick_left = 0
    anchors = [int(np.argmin(inst.dist[i])) for i in range(inst.m)]
    xy = inst.xy
    for row in np.linspace(xy[:,1].min(), xy[:,1].max(), 5)[1:-1]:
        for col in np.linspace(xy[:,0].min(), xy[:,0].max(), 5)[1:-1]:
            anchors.append(int(np.argmin(np.sum((xy-[col,row])**2,axis=1))))
    rng.shuffle(anchors)
    for trial in range(25000):
        remaining = stop-time.monotonic()
        if remaining < .55:
            break
        chosen = inst.selected if anchor is None else anchor
        be = inst.best
        if trial < 20:
            target = (130, 190, 115, 165, 90)[trial%5]
            subtime = (2.5, 5., 1.8, 4., 1.4)[trial%5]
        else:
            target = (195, 153, 240, 175, 130, 275, 95, 210)[trial % 8]
            subtime = (6, 4, 12, 6, 3, 13, 2, 8)[trial % 8]
        if stale >= 20 and target >= 195 and remaining > 15:
            target += (stale % 5) * 17
            subtime *= 1.7
        kick = budget >= 200 and stale >= 12 and stale % 14 == 12 and anchor is None and (phase or trial > 35)
        perturbation = rng.uniform(.43, 1.0) if kick else 0.
        if kick:
            target = (110, 150, 180)[(trial // 10) % 3]
            subtime = 3.5
        do_wide = phase > 0 and budget > 360 and trial > 15 and trial % 19 == 13 and remaining > 26 and anchor is None
        if do_wide:
            target = (300, 340, 390)[(trial // 19) % 3]
            subtime = min(32., 0.08 * budget)
        opened = choose_region(pool, chosen, rng, trial, target, reduced, anchors)
        used = np.zeros(inst.n+1, dtype=bool)
        opened_paths = pool.path[chosen[opened]]
        used[opened_paths[opened_paths >= 0]] = True
        used[-1] = True
        local = options[np.all(used[path], axis=1)]
        if len(local) > 14500:
            local = local[:14500]
        locked = chosen[~opened]
        occupancies = np.bincount(pool.home[chosen] % inst.m, weights=pool.load[chosen], minlength=inst.m)
        modules = np.ceil(occupancies / inst.cap).astype(np.int64)
        subend = min(stop, time.monotonic() + subtime)
        if do_wide:
            subset = local[:min(len(local), 9000)]
            try:
                optimize_wide(pool, subset, subend, locked=locked, forced=modules, seed=trial+phase)
            except (AttributeError, ImportError, RuntimeError, ValueError) as error:
                print(f'Wide neighborhood unavailable: {error}', file=sys.stderr)
        elif trial % 7 != 0:
            noise = (0., 0., 0.08, 0.16, 0., .30)[trial%6] if stale >= 6 else 0.
            local = np.union1d(local, chosen[opened]) if len(local) > 1995 else local
            local = LP_neighborhood(pool, local, locked, modules, subend, rng, noise)
        if not do_wide:
            result = optimize(env, pool, local, subend, fixed=locked, seed=trial+1+phase*100,
                              forced=modules if trial % 7 != 0 else None, quiet=True,
                              anchor=anchor, perturb=perturbation)
            if kick and result is not None and not np.array_equal(np.sort(result), np.sort(chosen)):
                anchor = result
                kick_left = 9
            elif anchor is not None:
                kick_left -= 1
                anchor = result if kick_left > 0 else None
        if inst.best < be-1e-7:
            anchor = None
            stale = 0
        else:
            stale += 1
        if trial % 20 == 19:
            print(f'LNS iteration {trial+1}: {inst.best:.6f}', flush=True)


def main():
    start = time.monotonic()
    budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    reserve = min(35., max(2., budget * .045))
    end = start + max(1., budget - reserve)
    inst = Instance(*sys.argv[1:3])
    pool = Pool(inst)
    pool.singles()
    if end - time.monotonic() < 2:
        return
    env = gp.Env(empty=True)
    env.setParam('OutputFlag', int(os.environ.get('SOLVER_LOG', '0')))
    env.setParam('Threads', 2)
    env.start()
    graph = knn_graph(inst.edge, 12 if budget >= 60 else 8)
    generate(pool, graph, min(end, start + max(3, .15 * budget)), slack=14.)
    greedy(pool, min(end, time.monotonic() + min(3., .05 * budget)))
    dual, primal, reduced = lp_relaxation(env, pool, min(end, time.monotonic() + max(4, .1 * budget)))
    order = priorities(pool, primal, reduced)
    active = order[:5000]
    optimize(env, pool, active, min(end, time.monotonic() + max(5, min(60, .30 * budget))))
    if end - time.monotonic() >= 8:
        graph2 = knn_graph(inst.edge, 21 if budget >= 95 else 16)
        generate(pool, graph2, min(end - 5, time.monotonic() + max(5, min(120, .22 * budget))),
                 old=graph, dual=dual, slack=20., gate=5.)
        dual, primal, reduced = lp_relaxation(env, pool, min(end - 2, time.monotonic() + max(5, .12 * budget)))
        if end - time.monotonic() >= 10 and dual is not None:
            for gate in (3.5, 5.2, -1e-6):
                if end - time.monotonic() < 7:
                    break
                if add_priced(pool, dual, gate, min(end - 5, time.monotonic() + 25)) == 0:
                    if gate > 0:
                        continue
                    break
                dual, primal, reduced = lp_relaxation(env, pool, min(end - 3, time.monotonic() + max(5, .11 * budget)))
                if dual is None:
                    break
        order = priorities(pool, primal, reduced)
        active = order[:7000]
        optimize(env, pool, active, min(end, time.monotonic() + max(5, min(120, .28 * budget))))
    if budget >= 230 and end - time.monotonic() > 80:
        first_stop = min(end - 45, time.monotonic() + min(130, .29 * budget))
        neighborhood_search(env, pool, order, reduced, first_stop, budget)
        limit = min(10000, max(5500, int(13 * budget)))
        try:
            optimize_wide(pool, order[:limit], min(end - 20, time.monotonic() + min(135., .21 * budget)))
        except (AttributeError, ImportError, RuntimeError, ValueError) as error:
            print(f'Wide search unavailable: {error}', file=sys.stderr)
    neighborhood_search(env, pool, order, reduced, end, budget, phase=int(budget >= 230))
    env.dispose()


if __name__ == '__main__':
    main()
