import os
import time

DEADLINE = time.monotonic() + int(os.environ['ORTOPIA_SECONDS_LEFT'])
for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
            'NUMEXPR_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[key] = '2'

import sys
import json
import math
import warnings
from collections import deque
from fractions import Fraction
from itertools import chain, repeat


class DSU:
    def __init__(self, n):
        self.p = list(range(n))
        self.size = [1] * n

    def find(self, i):
        while self.p[i] != i:
            self.p[i] = self.p[self.p[i]]
            i = self.p[i]
        return i

    def join(self, i, j):
        i, j = self.find(i), self.find(j)
        if i == j:
            return False
        if self.size[i] < self.size[j]:
            i, j = j, i
        self.p[j] = i
        self.size[i] += self.size[j]
        return True


class Solver:
    def __init__(self, data, output):
        self.output = output
        self.s = list(map(int, data['parked']))
        self.cap = list(map(int, data['parking_limit']))
        self.n = len(self.s)
        self.fleet = sum(self.s)
        self.active = [v for v, c in enumerate(self.cap) if c]
        self.dist = data['metres']
        if self.dist and not isinstance(self.dist[0], list):
            self.dist = [self.dist[k:k+self.n] for k in range(0, len(self.dist), self.n)]
        self.b = self.s[:]
        self.loaded = {}
        self.release = []
        for task, (i, j, weight, release) in enumerate(data['tasks']):
            self.b[i] -= 1
            self.b[j] += 1
            self.loaded.setdefault((i, j), []).append(task)
            self.release.append(12 * Fraction(str(release)))
        self.fixed = math.fsum(self.dist[i][j] * len(ts) for (i, j), ts in self.loaded.items())
        self.reserve = max(8, min(75, 6 + len(self.release) / 7000))
        self.best, self.incumbent = math.inf, {}
        levels = [data] + [v for v in data.values() if isinstance(v, dict)]

        def param(names, default, speed=False):
            for name in names:
                for level in levels:
                    if name in level:
                        try:
                            value = Fraction(str(level[name]))
                            if value > 0 or (not speed and value == 0):
                                return value
                        except (ValueError, ZeroDivisionError):
                            pass
            if speed:
                for level in levels:
                    for name, value in level.items():
                        name = name.lower()
                        if isinstance(value, (int, float)) and value > 0:
                            if ('mps' in name or 'speed' in name) and not any(
                                    k in name for k in ('kmh', 'kmph', 'wind')):
                                return Fraction(str(value))
            return Fraction(default)

        self.load = 12 * param(('load_seconds', 'loading_seconds', 'handling_seconds'), 0)
        self.speed = param(('speed_mps', 'flight_speed_mps', 'fly_speed_mps', 'v_fly_mps',
                            'v_mps', 'fly_mps', 'metres_per_second', 'meters_per_second',
                            'speed_metres_per_second', 'v_fly', 'fly_speed', 'flight_speed',
                            'drone_speed', 'speed'), 12, True)
        base = DSU(self.n)
        for i, j in self.loaded:
            base.join(i, j)
        self.loaded_labels = [base.find(i) for i in range(self.n)]
        self.terminals = {self.loaded_labels[i] for i, j in self.loaded}
        self.seeded = {self.loaded_labels[i] for i, s in enumerate(self.s) if s}

    def budget(self):
        return DEADLINE - time.monotonic() - self.reserve

    def components(self, x):
        d = DSU(self.n)
        for i, label in enumerate(self.loaded_labels):
            d.join(i, label)
        for i, j in x:
            d.join(i, j)
        seeded = {d.find(i) for i in self.seeded}
        needed = {d.find(i) for i in self.terminals}
        dry = {r: [] for r in needed - seeded}
        for v in range(self.n):
            group = dry.get(d.find(v))
            if group is not None:
                group.append(v)
        return d, seeded, needed, [tuple(s) for s in dry.values()]

    def repair(self, x):
        d, seeded, needed, dry = self.components(x)
        keep = seeded | needed
        x = {a: q for a, q in x.items() if d.find(a[0]) in keep}
        if not dry:
            return x
        vertices = [i for i in self.active if d.find(i) in keep]
        root = next(iter(seeded))
        for r in seeded:
            d.join(root, r)
        label = [d.find(i) for i in range(self.n)]
        links = {}
        for k, i in enumerate(vertices):
            for j in vertices[:k]:
                a, b = label[i], label[j]
                if a == b:
                    continue
                key = (min(a, b), max(a, b))
                option = (self.dist[i][j] + self.dist[j][i], i, j)
                if key not in links or links[key] > option:
                    links[key] = option
        left = len(dry)
        for _, i, j in sorted(links.values()):
            if d.join(i, j):
                x[i, j] = x.get((i, j), 0) + 1
                x[j, i] = x.get((j, i), 0) + 1
                left -= 1
                if not left:
                    return x
        raise RuntimeError('Could not connect all task components')

    def baseline(self):
        f = [min(c, max(0, b)) for c, b in zip(self.cap, self.b)]
        remaining = self.fleet - sum(f)
        for i in self.active:
            if not remaining:
                break
            q = min(remaining, self.cap[i] - f[i]) if remaining > 0 else -min(-remaining, f[i])
            f[i] += q
            remaining -= q
        bal = [b - k for b, k in zip(self.b, f)]
        src = [i for i, q in enumerate(bal) if q > 0]
        dst = [i for i, q in enumerate(bal) if q < 0]
        x = {}
        for _, i, j in sorted((self.dist[i][j], i, j) for i in src for j in dst):
            q = min(bal[i], -bal[j])
            if q:
                x[i, j] = q
                bal[i] -= q
                bal[j] += q
        assert not any(bal)
        return self.repair(x)

    def schedule(self, x):
        n, cap = self.n, self.cap
        arcs = list(self.loaded) + [a for a in x if a not in self.loaded]
        m = len(arcs)
        ids = [self.loaded.get(a, ()) for a in arcs]
        total = [len(ts) + x.get(a, 0) for a, ts in zip(arcs, ids)]
        rem = total[:]
        out, inc = [[] for _ in range(n)], [[] for _ in range(n)]
        for e, (i, j) in enumerate(arcs):
            out[i].append(e)
            inc[j].append(e)
        p = self.s[:]
        queue, queued = deque(), bytearray(m)

        def offer(e):
            if rem[e] and not queued[e]:
                i, j = arcs[e]
                if p[i] and (i == j or p[j] < cap[j]):
                    queued[e] = 1
                    queue.append(e)

        for e in range(m):
            offer(e)
        base = []
        while queue:
            e = queue.popleft()
            queued[e] = 0
            i, j = arcs[e]
            if not p[i] or (i != j and p[j] == cap[j]):
                continue
            rem[e] -= 1
            base.append(e)
            if i != j:
                p[i] -= 1
                p[j] += 1
                if p[i] == cap[i] - 1:
                    for a in inc[i]:
                        offer(a)
                if p[j] == 1:
                    for a in out[j]:
                        offer(a)
            offer(e)

        # A maximal serial prefix leaves balanced residual arcs: arcs cannot enter
        # an empty site or leave a full site except inside their respective groups.
        cycles, touch = [], [set() for _ in range(n)]
        for start in range(n):
            path, edges, pos = [start], [], {start: 0}
            while True:
                u = path[-1]
                while out[u] and not rem[out[u][-1]]:
                    out[u].pop()
                if not out[u]:
                    assert not edges
                    break
                e = out[u][-1]
                v = arcs[e][1]
                if v not in pos:
                    pos[v] = len(path)
                    path.append(v)
                    edges.append(e)
                    continue
                k = pos[v]
                es, vs = edges[k:] + [e], path[k:]
                q = min(rem[a] for a in es)
                for a in es:
                    rem[a] -= q
                h = len(cycles)
                cycles.append((es, vs, q))
                for w in vs:
                    touch[w].add(h)
                for w in path[k+1:]:
                    del pos[w]
                del path[k+1:]
                del edges[k:]

        fly = [12 * Fraction(str(self.dist[i][j])) / self.speed for i, j in arcs]
        unit = self.load.denominator
        for v in chain(self.release, fly):
            unit = math.lcm(unit, v.denominator)

        def ticks(v):
            return v.numerator * (unit // v.denominator)

        release = list(map(ticks, self.release))
        fly = list(map(ticks, fly))
        load = ticks(self.load)
        pools, p, drone = [], self.s[:], 0
        for q in p:
            pools.append(list(range(drone, drone + q)))
            drone += q
        C, rows, used = 0, [], [0] * m
        pending = bytearray([1]) * len(cycles)

        def next_task(e):
            k = used[e]
            used[e] += 1
            if k < len(ids[e]):
                t = ids[e][k]
                return t, release[t], load
            return -1, 0, 0

        def record(dr, task, i, j, a, d, b, c):
            if unit == 1:
                rows.append([dr, task, i, j, a, d, b, c])
            else:
                rows.append([dr, task, i, j, a/unit, d/unit, b/unit, c/unit])

        def emit(e):
            nonlocal C
            i, j = arcs[e]
            assert p[i] and (i == j or p[j] < cap[j])
            t, r, l = next_task(e)
            dr = pools[i].pop()
            a = max(C, r)
            d = a + l
            b = d + fly[e]
            C = b + l
            record(dr, t, i, j, a, d, b, C)
            pools[j].append(dr)
            p[i] -= 1
            p[j] += 1

        def detach(k):
            pending[k] = 0
            for v in cycles[k][1]:
                touch[v].remove(k)

        def mixed(k):
            vs = cycles[k][1]
            if len(vs) == 1:
                return p[vs[0]] > 0
            return any(p[v] for v in vs) and any(p[v] < cap[v] for v in vs)

        def order(k):
            es, vs, _ = cycles[k]
            size = len(es)
            if size == 1:
                return es
            after, degree = [[] for _ in es], [0] * size
            for h, v in enumerate(vs):
                j = (h - 1) % size
                if not p[v]:
                    after[j].append(h)
                    degree[h] += 1
                elif p[v] == cap[v]:
                    after[h].append(j)
                    degree[j] += 1
            ready = [h for h, deg in enumerate(degree) if not deg]
            seq = []
            while ready:
                h = ready.pop()
                seq.append(es[h])
                for a in after[h]:
                    degree[a] -= 1
                    if not degree[a]:
                        ready.append(a)
            assert len(seq) == size
            return seq

        def execute(actions):
            stack = [iter(actions)]
            while stack:
                a = next(stack[-1], None)
                if a is None:
                    stack.pop()
                elif a < 0:
                    emit(-a-1)
                elif a >= m:
                    k = a - m
                    stack.append(chain.from_iterable(repeat(order(k), cycles[k][2])))
                else:
                    i, j = arcs[a]
                    if i == j or not (touch[i] or touch[j]):
                        emit(a)
                        continue
                    pre, post = [], []
                    for k in sorted(touch[i] | touch[j]):
                        (pre if mixed(k) else post).append(m+k)
                        detach(k)
                    stack.append(iter(pre + [-a-1] + post))

        execute(base)
        for k in range(len(cycles)):
            if pending[k] and mixed(k):
                detach(k)
                execute([m+k])

        # A wholly full residual cycle can free its destination spaces together.
        for k, (es, vs, q) in enumerate(cycles):
            if not pending[k]:
                continue
            assert all(0 < p[v] == cap[v] for v in vs)
            for _ in range(q):
                batch, D = [], C
                for e in es:
                    i, j = arcs[e]
                    t, r, l = next_task(e)
                    D = max(D, max(C, r) + l)
                    batch.append((l, e, i, j, pools[i].pop(), t))
                for l, e, i, j, dr, t in sorted(batch, reverse=True):
                    A = D + fly[e]
                    C = max(C, A + l)
                    record(dr, t, i, j, D-l, D, A, A+l)
                    pools[j].append(dr)
        assert used == total
        assert [len(pool) for pool in pools] == p
        return rows

    def publish(self, x):
        z = math.fsum(self.dist[i][j] * q for (i, j), q in x.items())
        if z >= self.best:
            return False
        final = self.b[:]
        for (i, j), q in x.items():
            if i == j or q <= 0:
                return False
            final[i] -= q
            final[j] += q
        if any(not 0 <= v <= c for v, c in zip(final, self.cap)) or self.components(x)[3]:
            return False
        rows = self.schedule(x)
        ans = dict(problem_id='P0408', schema_version='benchmark.template.v1',
                   instance_sha256='c92d12aef34e069d6094b9ab312f374a6e2d096bdcdedb4b6c1313f79113aac0',
                   decisions=dict(empty_counts=[[i, j, q] for (i, j), q in sorted(x.items())],
                                  schedule=rows, z_E=z/1000, z_total=(z+self.fixed)/1000))
        with open(self.output + '.tmp', 'w', encoding='utf-8') as f:
            json.dump(ans, f, separators=(',', ':'), allow_nan=False)
        os.replace(self.output + '.tmp', self.output)
        self.best, self.incumbent = z, dict(x)
        return True

    def mincost(self, ii, jj, cost, np):
        from ortools.graph.python import min_cost_flow
        if not np.all(cost == np.rint(cost)):
            return None
        flow = min_cost_flow.SimpleMinCostFlow()
        m = len(ii)
        flow.add_arcs_with_capacity_and_unit_cost(
            ii, jj, np.full(m, max(1, sum(max(0, b) for b in self.b)), dtype=np.int64),
            cost.astype(np.int64))
        for v in range(self.n):
            flow.add_arc_with_capacity_and_unit_cost(v, self.n, self.cap[v], 0)
            flow.set_node_supply(v, self.b[v])
        flow.set_node_supply(self.n, -self.fleet)
        if flow.solve() == flow.OPTIMAL:
            q = flow.flows(np.arange(m, dtype=np.int32))
            return {(int(ii[k]), int(jj[k])): int(q[k]) for k in np.flatnonzero(q)}
        return None

    def fractional_cuts(self, ii, jj, vals):
        # Contract loaded components and identify all seeded components with a root.
        groups = {r: [] for r in self.loaded_labels if r not in self.seeded}
        for v, r in enumerate(self.loaded_labels):
            if r in groups:
                groups[r].append(v)
        targets = sorted(self.terminals - self.seeded)
        if not targets:
            return set()
        adj = {r: {} for r in groups}
        adj[-1] = {}
        for i, j, q in zip(ii, jj, vals):
            if q <= 1e-8:
                continue
            a, b = self.loaded_labels[i], self.loaded_labels[j]
            a = -1 if a in self.seeded else a
            b = -1 if b in self.seeded else b
            if a == b:
                continue
            adj[a][b] = adj[a].get(b, 0.0) + q
            adj[b].setdefault(a, 0.0)
        short = {tuple(groups[t]) for t in targets if sum(adj[u][t] for u in adj[t]) < 1-1e-6}
        if short:
            return short
        cuts = set()
        for target in targets:
            if self.budget() <= 1:
                break
            if any(groups[target][0] in S for S in cuts):
                continue
            residual = {r: edges.copy() for r, edges in adj.items()}
            value = 0.0
            while value < 1-1e-6:
                prev = {-1: -1}
                queue = deque([-1])
                while queue and target not in prev:
                    a = queue.popleft()
                    for b, q in residual[a].items():
                        if q > 1e-9 and b not in prev:
                            prev[b] = a
                            queue.append(b)
                if target not in prev:
                    cuts.add(tuple(sorted(v for r, vs in groups.items() if r not in prev for v in vs)))
                    break
                b, delta = target, 1.0 - value
                while b != -1:
                    a = prev[b]
                    delta = min(delta, residual[a][b])
                    b = a
                b = target
                while b != -1:
                    a = prev[b]
                    residual[a][b] -= delta
                    residual[b][a] += delta
                    b = a
                value += delta
        return cuts

    def optimize(self):
        if self.best == 0 or self.budget() <= 1:
            return
        import numpy as np
        n = self.n
        a = np.asarray(self.active, dtype=np.int32)
        ii, jj = np.repeat(a, len(a)), np.tile(a, len(a))
        off = ii != jj
        ii, jj = ii[off], jj[off]
        m = len(ii)
        if not m:
            return
        dist = np.asarray(self.dist, dtype=float)
        cost = dist[ii, jj]
        integer_cost = bool(np.all(cost == np.rint(cost)))
        mincost = float(cost.min())
        known = set()
        try:
            x = self.mincost(ii, jj, cost, np)
        except (ImportError, RuntimeError, AttributeError, TypeError, OverflowError):
            x = None
        if x is not None:
            dry = self.components(x)[3]
            if not dry:
                self.publish(x)
                return
            self.publish(self.repair(x))
            known.update(dry)
            lower_bound = math.fsum(self.dist[i][j]*q for (i, j), q in x.items())
        else:
            lower_bound = 0
        if self.budget() <= 1:
            return
        from scipy import sparse
        from scipy.optimize import linprog, milp, Bounds, LinearConstraint

        idx = np.arange(m, dtype=np.int32)
        A = sparse.coo_matrix((np.r_[np.ones(m), -np.ones(m)],
                               (np.r_[ii, jj], np.r_[idx, idx])), shape=(n, m)).tocsc()
        identity = sparse.eye(n, format='csc')
        index = np.full((n, n), -1, dtype=np.int32)
        index[ii, jj] = idx
        picked = np.zeros(m, dtype=bool)
        for v in self.active:
            nearest = a[np.argsort(dist[v, a])[:min(len(a), 28)]]
            nearest = nearest[nearest != v]
            picked[index[v, nearest]] = True
            picked[index[nearest, v]] = True
        rhs, caps = np.asarray(self.b, dtype=float), np.asarray(self.cap, dtype=float)
        cuts, members = set(), []

        def decode(cols, values):
            x = values[:len(cols)]
            q = np.rint(x)
            if not np.all(np.abs(x-q) < 1e-5):
                return None
            nz = np.flatnonzero(q > 0)
            return {(int(ii[cols[k]]), int(jj[cols[k]])): int(q[k]) for k in nz}

        def matrices(cols):
            eq = sparse.hstack((A[:, cols], identity), format='csc')
            if not members:
                return eq, None
            ai, aj = ii[cols], jj[cols]
            parts = [np.flatnonzero(~S[ai] & S[aj]) for S in members]
            sizes = [len(part) for part in parts]
            cut = sparse.coo_matrix((np.ones(sum(sizes)),
                                     (np.repeat(np.arange(len(parts)), sizes), np.concatenate(parts))),
                                    shape=(len(parts), len(cols)+n)).tocsc()
            return eq, cut

        def target():
            return math.ceil(self.best)-1 if integer_cost else self.best

        def mip(cols, limit):
            eq, cut = matrices(cols)
            constraints = [LinearConstraint(eq, rhs, rhs)]
            if cut is not None:
                constraints.append(LinearConstraint(cut, 1, np.inf))
            c = np.r_[cost[cols], np.zeros(n)]
            constraints.append(LinearConstraint(sparse.csr_matrix(c.reshape(1, -1)), -np.inf, target()))
            ub = np.full(len(cols), np.inf)
            positive = cost[cols] > 0
            ub[positive] = np.floor((target()+1e-7) / cost[cols][positive])
            return milp(c, integrality=np.ones(len(c), dtype=np.uint8),
                        bounds=Bounds(0, np.r_[ub, caps]), constraints=constraints,
                        options=dict(time_limit=limit, threads=2, mip_rel_gap=0.0))

        while self.budget() > 1:
            if lower_bound > target() + 1e-6:
                return
            for s in sorted(known - cuts):
                S = np.zeros(n, dtype=bool)
                S[list(s)] = True
                cuts.add(s)
                members.append(S)
            for i, j in self.incumbent:
                picked[index[i, j]] = True
            fresh = False
            while self.budget() > 1:
                cols = np.flatnonzero(picked)
                eq, cut = matrices(cols)
                res = linprog(np.r_[cost[cols], np.zeros(n)], A_eq=eq, b_eq=rhs,
                              A_ub=None if cut is None else -cut,
                              b_ub=None if cut is None else -np.ones(len(members)),
                              bounds=np.column_stack((np.zeros(len(cols)+n),
                                                      np.r_[np.full(len(cols), np.inf), caps])),
                              method='highs-ds', options=dict(time_limit=self.budget(), threads=2))
                if res.status != 0:
                    return
                x = decode(cols, res.x)
                if x is not None:
                    dry = set(self.components(x)[3])
                    self.publish(x if not dry else self.repair(x))
                    if dry - known:
                        known.update(dry)
                        fresh = True
                        break
                y = res.eqlin.marginals
                mu = np.minimum(res.ineqlin.marginals, 0)
                rc = cost - y[ii] + y[jj]
                for S, q in zip(members, mu):
                    if q:
                        rc[~S[ii] & S[jj]] += q
                add = np.flatnonzero((rc < -1e-7) & ~picked)
                if not len(add):
                    if x is None:
                        novel = self.fractional_cuts(ii[cols], jj[cols], res.x[:len(cols)]) - known
                        if novel:
                            known.update(novel)
                            fresh = True
                    break
                if len(add) > 24000:
                    add = add[np.argpartition(rc[add], 23999)[:24000]]
                picked[add] = True
            if fresh:
                continue
            if self.budget() <= 1:
                return
            if x is not None and not dry and float(rc.min()) >= -1e-8:
                if integer_cost or (res.fun <= self.best + 1e-8 and self.best <= res.fun + 1e-7):
                    return
            lb = float(rhs @ y - mu.sum() + caps @ np.minimum(0, -y))
            allowed = cost <= target()+1e-6
            if mincost > 0:
                # Price every arc, including those excluded from the restricted LP.
                shift = max(0.0, -float(rc.min())) + 1e-8
                lb -= shift * (self.best / mincost) + 1e-6
                lower_bound = max(lower_bound, lb)
                if lower_bound > target() + 1e-6:
                    return
                allowed &= lb + np.maximum(0, rc+shift) <= target()+1e-6
            full = np.flatnonzero(allowed)
            small = np.flatnonzero(allowed & picked)
            modes = []
            if len(full) > max(3500, 2*len(small)) and self.budget() > 12:
                modes.append((small, min(45, self.budget()/6), False))
            if self.budget() > 220 and (members or not integer_cost):
                modes.append((full, min(120, self.budget()/4), True))
            modes.append((full, math.inf, True))
            for use, limit, exact in modes:
                if self.budget() <= 1:
                    return
                ans = mip(use, min(limit, self.budget()))
                if ans.x is not None:
                    x = decode(use, ans.x)
                    if x is not None:
                        dry = set(self.components(x)[3])
                        self.publish(x if not dry else self.repair(x))
                        if dry - known:
                            known.update(dry)
                            fresh = True
                            break
                if exact and (ans.status in (0, 2) or limit == math.inf):
                    return
            if not fresh:
                return


def main():
    with open(sys.argv[1], encoding='utf-8') as f:
        solver = Solver(json.load(f), sys.argv[2])
    solver.publish(solver.baseline())
    try:
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore', message='Unrecognized options detected.*')
            solver.optimize()
    except ImportError:
        pass


if __name__ == '__main__':
    main()
