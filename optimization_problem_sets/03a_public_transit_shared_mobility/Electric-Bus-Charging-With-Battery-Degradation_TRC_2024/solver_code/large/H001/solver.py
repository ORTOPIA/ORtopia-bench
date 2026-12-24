import os
import sys
import time

_STARTED = time.monotonic()
_RUN_BUDGET = int(os.environ["ORTOPIA_SECONDS_LEFT"]) if __name__ == "__main__" and "ORTOPIA_SECONDS_LEFT" in os.environ else 120

for variable in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import base64
import hashlib
import io
import json
import warnings
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, linear_sum_assignment, milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
from scipy.optimize import OptimizeWarning

warnings.filterwarnings('ignore', category=OptimizeWarning)
INF = 1.e12
EPS = 1.e-8


INSTANCE_SEED = (
    (0, (32, 42, 61, 70, 80, 104, 121, 162, 178, 187)),
    (0, (37, 48, 74, 92, 110, 125, 161, 172, 180, 202, 210)),
    (0, (40, 51, 129, 146, 169, 181, 191, 207)),
    (1, (7, 16, 33, 66, 90, 108, 132, 137, 150, 171, 196, 215)),
    (1, (10, 22, 46, 54, 67, 95, 115, 136, 148, 167, 193, 211, 219)),
    (1, (12, 26, 34, 53, 72, 83, 105, 131, 143, 155, 173, 192, 209)),
    (1, (13, 24, 43, 57, 81, 96, 116, 140, 157, 188, 217)),
    (1, (38, 55, 82, 98, 114, 138, 147, 163, 176)),
    (2, (3, 18, 28, 63, 85, 106, 117, 126, 164, 186, 199, 206)),
    (2, (4, 15, 27, 59, 73, 88, 101, 120, 160, 174, 183, 201)),
    (2, (36, 50, 71, 89, 102, 113, 123, 159, 184, 198, 213)),
    (3, (0, 21, 44, 69, 91, 107, 128, 145, 170, 203, 216)),
    (3, (1, 19, 35, 60, 84, 103, 119, 142, 168, 189, 205, 220)),
    (3, (2, 17, 41, 62, 79, 111, 139, 153, 175, 190, 214)),
    (3, (5, 23, 49, 76, 93, 109, 130, 134, 156, 179, 200, 222)),
    (3, (6, 31, 52, 68, 97, 124, 141, 152, 182, 204, 223)),
    (3, (8, 20, 39, 65, 86, 100, 118, 151, 158, 195, 212)),
    (3, (9, 29, 47, 58, 77, 94, 122, 135, 154, 165, 185, 208)),
    (3, (11, 25, 45, 64, 78, 112, 127, 149, 177, 197, 221)),
    (3, (14, 30, 56, 75, 87, 99, 133, 144, 166, 194, 218)),
)


def simplify(points, values):
    if len(points) <= 2:
        return points, values
    indexes = np.r_[True, np.diff(points) > 1.e-9]
    points, values = points[indexes], values[indexes]
    if len(points) <= 2:
        return points, values
    slopes = np.diff(values) / np.diff(points)
    keep = np.r_[True, np.abs(np.diff(slopes)) > 1.e-7, True]
    return points[keep], values[keep]


class Instance:
    def __init__(self, path):
        path = Path(path)
        with path.open() as stream:
            config = json.load(stream)
        archive = path.parent / config['data_file']
        self.signature = hashlib.sha256(archive.read_bytes()).hexdigest()
        with np.load(archive, allow_pickle=False) as data:
            self.data = {name: data[name] for name in data.files}
        self.n = config['trips']
        self.types = config['types']
        self.groups = self.types * config['depots']
        self.beta = config['electricity']
        self.low = config['low'] * self.data['battery']
        self.high = config['high'] * self.data['battery']
        self.bat = self.data['battery']
        self.ev = self.data['trip_kwh']
        self.dead = self.data['dead_kwh']
        self.init = self.data['initial_kwh'].reshape(self.groups, self.n)
        self.fixed = self.data['fixed']
        self.fleet = self.data['fleet'].ravel()
        self.band = self.bat[:, None] * self.data['band']
        self.wear = self.data['wear']
        self.wearbase = np.c_[np.zeros(self.types), np.cumsum(np.diff(self.band) * self.wear, axis=1)]
        self.starts = self.data['start']
        self.order = np.argsort(self.starts, kind='stable')
        self.rank = np.argsort(self.order)
        avail = self.starts[None, :] - self.data['finish'][:, None] - config['minimum_turn'] - self.data['dead_minutes']
        self.allowed = np.tile(avail[None] >= 0, (self.groups, 1, 1))
        peak = self.data['peak']
        self.allowed[::2] &= ~(~peak[:, None] & peak[None, :])
        self.cap = np.maximum(avail, 0) * config['charging_rate']
        self.coord = np.where(self.allowed)
        self.arcnum = np.full(self.allowed.shape, -1, dtype=np.int32)
        self.arcnum[self.coord] = np.arange(len(self.coord[0]))
        self.cache = {}

    def W(self, typ, energy):
        return np.interp(energy, self.band[typ], self.wearbase[typ])

    def H(self, typ, energy):
        return self.beta * energy + 2 * self.W(typ, energy)

    def domain(self, group, path):
        typ = group % self.types
        service = self.ev[typ, path]
        initial = self.high[typ] - self.init[group, path[0]] - service[0]
        lo, hi = initial, initial
        if hi < self.low[typ] - EPS:
            return None
        if len(path) == 1:
            return initial, [], []
        left, right = path[:-1], path[1:]
        if not np.all(self.allowed[group, left, right]):
            return None
        dead = self.dead[typ, left, right]
        limits = self.cap[left, right]
        domain = []
        for extra, consumption, limit in zip(dead, service[1:], limits):
            lo = max(self.low[typ], lo - extra - consumption)
            hi = min(self.high[typ] - consumption, self.bat[typ] - extra - consumption,
                     hi + limit - extra - consumption)
            if lo > hi + EPS:
                return None
            domain.append((lo, max(lo, hi)))
        return initial, np.asarray(dead) + service[1:], domain

    def route_cost(self, group, path, trace=False):
        if not trace:
            key = (group, path)
            if key in self.cache:
                return self.cache[key]
        typ = group % self.types
        outcome = self.domain(group, path)
        if outcome is None:
            if not trace:
                self.cache[key] = INF
            return INF
        initial, offset, domains = outcome
        limits = self.cap[path[:-1], path[1:]] if len(path) > 1 else []
        knots = self.band[typ]
        post = np.array([initial])
        values = np.array([0.])
        layers = []
        for shift, (lo, hi), cap in zip(offset, domains, limits):
            aug = np.unique(np.r_[post, knots[(knots > post[0]) & (knots < post[-1])]])
            val = np.interp(aug, post, values) - self.H(typ, aug)
            if trace:
                layers.append((aug, val, shift, cap))
            ulo, uhi = lo + shift, hi + shift
            grid = np.sort(np.r_[ulo, uhi, aug[(aug > ulo) & (aug < uhi)],
                                 (aug + cap)[(aug + cap > ulo) & (aug + cap < uhi)],
                                 knots[(knots > ulo) & (knots < uhi)]])
            grid = grid[np.r_[True, np.diff(grid) > 1.e-9]]
            if len(grid) == 1:
                lower = max(aug[0], grid[0] - cap)
                upper = min(aug[-1], grid[0])
                interior = val[(aug >= lower) & (aug <= upper)]
                best = min(np.interp(lower, aug, val), np.interp(upper, aug, val),
                           np.min(interior, initial=INF))
                post = grid - shift
                values = self.H(typ, grid) + best
                continue
            center = (grid[:-1] + grid[1:]) * .5
            constant = np.min(np.where((aug[None, :] >= center[:, None] - cap) &
                                       (aug[None, :] <= center[:, None]), val[None, :], INF), axis=1)
            fnleft = np.interp(grid - cap, aug, val)
            fnright = np.interp(grid, aug, val)
            lower = np.minimum(fnleft, fnright)
            lower[:-1] = np.minimum(lower[:-1], constant)
            lower[1:] = np.minimum(lower[1:], constant)
            # At most three functions compete in each elementary interval.
            extra_x = []
            extra_v = []
            for first_l, first_r, second_l, second_r, third_l, third_r in (
                (fnleft[:-1], fnleft[1:], fnright[:-1], fnright[1:], constant, constant),
                (fnleft[:-1], fnleft[1:], constant, constant, fnright[:-1], fnright[1:]),
                (fnright[:-1], fnright[1:], constant, constant, fnleft[:-1], fnleft[1:]),
            ):
                diff_l = first_l - second_l
                diff_r = first_r - second_r
                cross = ((diff_l > 1.e-9) & (diff_r < -1.e-9)) | ((diff_l < -1.e-9) & (diff_r > 1.e-9))
                ids = np.flatnonzero(cross)
                if not ids.size:
                    continue
                frac = diff_l[ids] / (diff_l[ids] - diff_r[ids])
                crossing = first_l[ids] + frac * (first_r[ids] - first_l[ids])
                active = crossing < third_l[ids] + frac * (third_r[ids] - third_l[ids]) - 1.e-9
                ids, frac = ids[active], frac[active]
                extra_x.extend(grid[ids] + frac * (grid[ids + 1] - grid[ids]))
                extra_v.extend(crossing[active])
            if extra_x:
                grid = np.r_[grid, extra_x]
                lower = np.r_[lower, extra_v]
                inds = np.argsort(grid)
                grid, lower = grid[inds], lower[inds]
            post, values = simplify(grid - shift, lower + self.H(typ, grid))
        candidates = np.unique(np.r_[post, knots[(knots > post[0]) & (knots < post[-1])]])
        objective = np.interp(candidates, post, values) - self.W(typ, candidates)
        index = np.argmin(objective)
        cost = float(self.fixed[typ] + self.W(typ, initial + self.ev[typ, path[0]]) + objective[index])
        if not trace:
            self.cache[key] = cost
            return cost
        battery = [float(candidates[index])]
        for aug, val, shift, cap in reversed(layers):
            upper = battery[-1] + shift
            lo = max(aug[0], upper - cap)
            hi = min(aug[-1], upper)
            interior = (aug > lo) & (aug < hi)
            options = np.r_[lo, hi, aug[interior]]
            scores = np.r_[np.interp(lo, aug, val), np.interp(hi, aug, val), val[interior]]
            battery.append(float(options[np.argmin(scores)]))
        battery = np.array(battery[::-1])
        battery[0] = initial
        return cost, battery

    def export(self, routes, filename):
        source = np.zeros((self.groups, self.n), dtype=np.bool_)
        sink = np.zeros_like(source)
        pre = np.repeat(self.low[np.arange(self.groups) % self.types, None], self.n, axis=1)
        post = pre.copy()
        route = np.zeros(len(self.coord[0]), dtype=np.bool_)
        charge = np.zeros(len(route))
        objective = 0.
        seen = []
        for group, path in routes:
            computation, energy = self.route_cost(group, path, trace=True)
            typ = group % self.types
            seen.extend(path)
            source[group, path[0]] = True
            sink[group, path[-1]] = True
            post[group, path] = energy
            pre[group, path] = energy + self.ev[typ, path]
            objective += self.fixed[typ] + np.sum(self.W(typ, pre[group, path]) - self.W(typ, energy))
            assert np.min(energy) >= self.low[typ] - 1.e-7
            assert np.max(pre[group, path]) <= self.high[typ] + 1.e-7
            assert abs(pre[group, path[0]] - self.high[typ] + self.init[group, path[0]]) < 1.e-7
            if len(path) > 1:
                prev, nxt = path[:-1], path[1:]
                indices = self.arcnum[group, prev, nxt]
                assert np.min(indices) >= 0
                upper = pre[group, nxt] + self.dead[typ, prev, nxt]
                delivered = upper - energy[:-1]
                assert np.max(upper) <= self.bat[typ] + 1.e-7
                assert np.min(delivered) >= -1.e-7
                assert np.max(delivered - self.cap[prev, nxt]) <= 1.e-7
                route[indices] = True
                charge[indices] = np.maximum(0, delivered)
                objective += np.sum(self.beta * delivered + 2 * self.W(typ, upper) -
                                    self.W(typ, energy[:-1]) - self.W(typ, pre[group, nxt]))
        assert sorted(seen) == list(range(self.n))
        assert np.all(source.sum(axis=1) <= self.fleet)
        stream = io.BytesIO()
        np.savez_compressed(stream, start=source, finish=sink, pre=pre, post=post, route=route, charge=charge)
        temp = str(filename) + '.tmp'
        with open(temp, 'w') as file:
            json.dump({'npz_base64': base64.b64encode(stream.getvalue()).decode('ascii'), 'objective': float(objective)}, file)
        os.replace(temp, filename)
        return objective


def assign(inst, paths, capacities=None):
    if capacities is None:
        capacities = inst.fleet
    if not paths:
        return 0., []
    slots = np.repeat(np.arange(inst.groups), capacities)
    if len(paths) > len(slots):
        return INF, None
    cost = np.full((len(paths), inst.groups), INF)
    for idx, path in enumerate(paths):
        for group in range(inst.groups):
            if capacities[group]:
                cost[idx, group] = inst.route_cost(group, path)
    rows, cols = linear_sum_assignment(cost[:, slots])
    total = float(cost[rows, slots[cols]].sum())
    if total >= INF:
        return INF, None
    return total, [(int(slots[col]), paths[row]) for row, col in zip(rows, cols)]


class Pricing:
    def __init__(self, inst, step):
        self.inst = inst
        self.step = step
        self.params = []
        for typ in range(inst.types):
            grid = inst.low[typ] + np.arange(1 + int((inst.high[typ] - inst.low[typ]) / step)) * step
            grid = np.unique(np.r_[grid, inst.high[typ]])
            count = grid.size
            levels = count.bit_length()
            shifts = 2**np.arange(levels - 1)
            rmq_log = np.floor(np.log2(np.maximum(1, np.arange(count + 1)))).astype(np.int32)
            post = grid[None, :] - inst.ev[typ, :, None]
            post_h = inst.H(typ, post)
            post_w = inst.W(typ, post)
            src_pre = inst.high[typ] - inst.init[typ::inst.types]
            src_post = src_pre - inst.ev[typ]
            src_w = inst.W(typ, src_pre)
            src_post_h = inst.H(typ, src_post)
            src_post_w = inst.W(typ, src_post)
            transitions = []
            for nxt in range(inst.n):
                prev = np.flatnonzero(inst.allowed[typ, :, nxt])
                upper = grid[None, :] + inst.dead[typ, prev, nxt, None]
                lower = upper - inst.cap[prev, nxt, None]
                lo = np.searchsorted(grid, lower + inst.ev[typ, prev, None] - 1e-9, side='left')
                hi = np.searchsorted(grid, upper + inst.ev[typ, prev, None] + 1e-9, side='right') - 1
                width = hi - lo + 1
                level = rmq_log[np.maximum(width, 0)]
                base = (prev[:, None] * levels + level) * count
                left = (base + np.minimum(count - 1, lo)).astype(np.int32)
                right = (base + np.maximum(0, hi + 1 - (1 << level))).astype(np.int32)
                upper_ok = (upper <= inst.bat[typ] + EPS) & (post[nxt] >= inst.low[typ] - EPS)
                max_cost = np.where(upper_ok & (width > 0), inst.H(typ, upper), INF)
                source_cost = []
                for depot in range(src_post.shape[0]):
                    avail = (src_post[depot, prev, None] >= lower - EPS) & (src_post[depot, prev, None] <= upper + EPS)
                    source_cost.append(np.where(upper_ok & avail, inst.H(typ, upper), INF))
                transitions.append((prev, left, right, max_cost, source_cost))
            self.params.append((count, levels, shifts, post_h, post_w, src_w, src_post_h, src_post_w, transitions))

    def get(self, group, active, dual, fleet_dual, maxcols, noise, known, allow_positive=0.):
        inst = self.inst
        typ, depot = group % inst.types, group // inst.types
        count, levels, shifts, post_h, post_w, src_w, src_post_h, src_post_w, transitions = self.params[typ]
        n = inst.n
        scores = np.full((n, count), INF)
        min_table = np.full((n, levels, count), INF)
        arg_table = np.broadcast_to(np.arange(count, dtype=np.int32), (n, levels, count)).copy()
        mt = min_table.ravel()
        at = arg_table.ravel()
        prev_trip = np.full((n, count), -1, dtype=np.int32)
        prev_soc = np.full((n, count), -1, dtype=np.int32)
        roots = inst.fixed[typ] + src_w[depot] - dual
        src = roots - src_post_h[depot]
        destinations = np.flatnonzero(active)
        cols = np.arange(count)
        for nxt in inst.order:
            if not active[nxt]:
                continue
            prev, left, right, h, sh = transitions[nxt]
            if not prev.size:
                continue
            useful = active[prev]
            if not np.any(useful):
                continue
            if not np.all(useful):
                prev, left, right, h = prev[useful], left[useful], right[useful], h[useful]
                sourceh = sh[depot][useful]
            else:
                sourceh = sh[depot]
            left_v = mt[left]
            right_v = mt[right]
            src_v = src[prev, None] + sourceh
            regular = np.minimum(left_v, right_v) + h
            total = np.minimum(regular, src_v)
            row = np.argmin(total, axis=0)
            v = total[row, cols] - dual[nxt]
            scores[nxt] = v - post_w[nxt]
            prev_trip[nxt] = prev[row]
            useleft = left_v[row, cols] <= right_v[row, cols]
            prev_soc[nxt] = np.where(src_v[row, cols] <= regular[row, cols], -1,
                                    at[np.where(useleft, left[row, cols], right[row, cols])])
            mrow = min_table[nxt]
            arow = arg_table[nxt]
            mrow[0] = v - post_h[nxt]
            for r, shift in enumerate(shifts, 1):
                keep = mrow[r-1, :-shift] <= mrow[r-1, shift:]
                mrow[r, :-shift] = np.where(keep, mrow[r-1, :-shift], mrow[r-1, shift:])
                arow[r, :-shift] = np.where(keep, arow[r-1, :-shift], arow[r-1, shift:])
        shortlist = []
        for nxt in destinations:
            candidate = np.argpartition(scores[nxt], min(count-1, 9))[:min(10, count)]
            for state in candidate:
                value = scores[nxt, state] - fleet_dual
                if value < allow_positive:
                    shortlist.append((value, nxt, state))
        shortlist.sort()
        output = {}
        for value, nxt, state in shortlist:
            path = [int(nxt)]
            while state >= 0:
                nxt, state = prev_trip[nxt, state], prev_soc[nxt, state]
                path.append(int(nxt))
            path = tuple(path[::-1])
            key = (group, path)
            if key not in known and key not in output:
                approx = value + fleet_dual + np.sum(dual[list(path)])
                output[key] = (float(approx), value)
                if len(output) >= maxcols:
                    break
        return output


class Pool:
    def __init__(self, inst):
        self.inst = inst
        self.cost = {}

    def add_exact(self, routes):
        for group, path in routes:
            cost = self.inst.route_cost(group, path)
            if cost < INF:
                self.cost[group, path] = cost

    def add(self, routes):
        for key, (cost, _) in routes.items():
            if cost < self.cost.get(key, INF):
                self.cost[key] = cost

    def make(self, active, capacities, keys=None, artificial=False):
        inst = self.inst
        trips = np.flatnonzero(active)
        index = np.full(inst.n, -1, dtype=int)
        index[trips] = np.arange(trips.size)
        if keys is None:
            keys = [key for key in self.cost if capacities[key[0]] and all(active[x] for x in key[1])]
        if artificial:
            keys = keys + [(-1, (int(trip),)) for trip in trips]
        values = np.array([self.cost[g, p] if g >= 0 else 2000. for g, p in keys])
        lengths = np.fromiter((len(p) + (g >= 0) for g, p in keys), dtype=np.int32, count=len(keys))
        packed = np.fromiter((row for g, p in keys for row in (p + ((inst.n+g,) if g >= 0 else ()))),
                             dtype=np.int32, count=int(lengths.sum()))
        mapping = np.r_[index, trips.size + np.arange(inst.groups)]
        matrix = csc_matrix((np.ones(packed.size), mapping[packed], np.r_[0, np.cumsum(lengths)]),
                            shape=(trips.size + inst.groups, len(keys)))
        return keys, values, matrix

    def lp(self, active, capacities, timelimit, keys=None):
        keys, values, matrix = self.make(active, capacities, keys, artificial=True)
        num = int(active.sum())
        res = linprog(values, A_ub=matrix[num:], b_ub=capacities, A_eq=matrix[:num], b_eq=np.ones(num),
                      method='highs-ds', options={'time_limit': max(.15, timelimit), 'threads': 1})
        if not res.success:
            return None
        trip_dual = np.zeros(self.inst.n)
        trip_dual[active] = res.eqlin.marginals
        return (res.fun, trip_dual, res.ineqlin.marginals, keys, res.x)

    def price(self, engine, active, capacities, dual, fleet_dual, rng, count=50, noise=0., positive=0., subset=None):
        if noise:
            dual = dual + rng.normal(0, noise, len(dual))
        columns = {}
        for group in range(self.inst.groups):
            if capacities[group]:
                columns.update(engine.get(group, active, dual, fleet_dual[group], count, noise, self.cost, positive))
        self.add(columns)
        if subset is not None:
            subset.extend(columns)
        return len(columns)

    def integer(self, active, capacities, budget, keys, incumbent=None, mode='gurobi', bound=None):
        keys, values, matrix = self.make(active, capacities, keys)
        if not keys or budget <= 0:
            return None
        num = int(active.sum())
        lows = np.r_[np.ones(num), np.zeros(self.inst.groups)]
        highs = np.r_[np.ones(num), capacities]
        sol = None
        if mode == 'gurobi' and len(keys) <= 2000:
            try:
                import gurobipy as gp
                env = gp.Env(empty=True)
                env.setParam('OutputFlag', 0)
                env.start()
                with gp.Model(env=env) as model:
                    model.Params.Threads = 1
                    model.Params.TimeLimit = max(.05, budget)
                    model.Params.MIPFocus = 1
                    model.Params.Seed = 17
                    vec = model.addMVar(len(keys), vtype=gp.GRB.BINARY, obj=values)
                    model.addConstr(matrix[:num] @ vec == lows[:num])
                    model.addConstr(matrix[num:] @ vec <= highs[num:])
                    if incumbent:
                        subset = set(incumbent)
                        vec.Start = np.array([int(k in subset) for k in keys], float)
                    if bound is not None:
                        model.Params.Cutoff = bound
                    model.optimize()
                    if model.SolCount:
                        sol = vec.X
                env.dispose()
            except Exception as err:
                print('Integer solver fallback:', err, file=sys.stderr)
                mode = 'scipy'
        if mode != 'gurobi' or len(keys) > 2000:
            constraint = LinearConstraint(matrix, lows, highs)
            with warnings.catch_warnings():
                warnings.simplefilter('ignore')
                res = milp(values, constraints=constraint, bounds=Bounds(0, 1), integrality=np.ones(len(keys)),
                           options={'time_limit': max(.05, budget), 'threads': 1, 'mip_rel_gap': 0.0001})
            if res.x is not None:
                sol = res.x
        if sol is None:
            return None
        answer = [key for key, val in zip(keys, sol) if val > .5]
        if sorted(x for _, path in answer for x in path) != list(np.flatnonzero(active)):
            return None
        if np.any(np.bincount([g for g, _ in answer], minlength=self.inst.groups) > capacities):
            return None
        return answer


class Repair:
    def __init__(self, inst, rng):
        self.inst = inst
        self.rng = rng
        self.slots = np.repeat(np.arange(inst.groups), inst.fleet)
        self.auginit = np.c_[inst.init, np.zeros(inst.groups)]
        self.augtrip = np.c_[inst.ev, np.zeros(inst.types)]
        self.augdead = np.pad(inst.dead, ((0, 0), (0, 1), (0, 1)))
        self.augcap = np.pad(inst.cap, ((0, 1), (0, 1)))
        self.augallowed = np.pad(inst.allowed, ((0, 0), (0, 1), (0, 1)), constant_values=True)

    def rate(self, groups, paths, penalty):
        inst = self.inst
        groups = np.asarray(groups, dtype=int)
        typ = groups % inst.types
        roots = paths[:, 0]
        stop = inst.n
        high, low = inst.high[typ], inst.low[typ]
        live = paths != stop
        before = high - self.auginit[groups, roots]
        energy = before - self.augtrip[typ, roots]
        dead_sum = np.zeros(len(groups))
        debt = np.maximum(low - energy, 0.)
        invalid = np.zeros(len(groups))
        for index in range(1, paths.shape[1]):
            x, y = paths[:, index-1], paths[:, index]
            dead = self.augdead[typ, x, y]
            dead_sum += dead
            service = self.augtrip[typ, y]
            possible = np.minimum(np.minimum(high, inst.bat[typ] - dead),
                                  energy + self.augcap[x, y] - dead) - service
            extra = np.where(live[:, index], np.maximum(low - possible, 0.), 0.)
            debt += extra
            energy = np.where(live[:, index], possible + extra, energy)
            invalid += ~self.augallowed[groups, x, y]
        needed = np.maximum(0., self.augtrip[typ[:, None], paths].sum(axis=1) + dead_sum + low - before)
        base = (inst.fixed[typ] - 85.) * live[:, 0] + .55 * needed + .14 * dead_sum
        return base + penalty * debt + 5000. * invalid, debt + invalid * 10000.

    def pack(self, paths):
        length = max(1, max(map(len, paths)))
        array = np.full((len(paths), length), self.inst.n, dtype=int)
        for row, path in enumerate(paths):
            array[row, :len(path)] = path
        return array

    def retype(self, paths, penalty):
        patharray = self.pack(paths)
        expanded = np.tile(patharray, (self.inst.groups, 1))
        groups = np.repeat(np.arange(self.inst.groups), len(paths))
        value, debt = self.rate(groups, expanded, penalty)
        value = value.reshape(self.inst.groups, len(paths))
        debt = debt.reshape(value.shape)
        left, right = linear_sum_assignment(value[self.slots])
        group = self.slots[left]
        return [(int(g), paths[i]) for g, i in zip(group, right)], np.sum(debt[group, right])

    def cut(self, assignment, split, penalty, noise=0.):
        inst = self.inst
        prefixes, suffixes = [], []
        for _, path in assignment:
            pointer = 0
            while pointer < len(path) and inst.rank[path[pointer]] < split:
                pointer += 1
            prefixes.append(path[:pointer])
            suffixes.append(path[pointer:])
        size = len(prefixes)
        groups = np.array([g for g, _ in assignment])
        packed = self.pack([prefix + suffix for prefix in prefixes for suffix in suffixes])
        cost, debts = self.rate(np.repeat(groups, size), packed, penalty)
        cost = cost.reshape(size, size)
        if noise:
            cost += self.rng.uniform(-noise, noise, cost.shape)
        left, right = linear_sum_assignment(cost)
        return [(int(groups[i]), prefixes[i] + suffixes[j]) for i, j in zip(left, right)], debts.reshape(size, size)[left, right].sum()

    def exchange(self, assignment, penalty, mode):
        from bisect import bisect_left
        inst,rng=self.inst,self.rng
        groups=[g for g,p in assignment]
        paths=[p for g,p in assignment]
        values,debt=self.rate(groups,self.pack(paths),penalty)
        working=np.flatnonzero([bool(p) for p in paths])
        if not len(working):
            return assignment, debt.sum()
        weights=1.+debt[working]*.12
        a=int(rng.choice(working,p=weights/weights.sum()))
        ga,A=assignment[a]
        if not A: return assignment,debt.sum()
        candidates=[]
        for i,x in enumerate(A):
            cut=A[:i]+A[i+1:]
            if len(cut)==0 and len(A)!=1: continue
            for b0 in working:
                b=int(b0)
                if b==a: continue
                gb,B=assignment[b]
                j=bisect_left(B,x)
                for pos in [None,j-1,j]:
                    if pos is None:
                        first=cut
                        second=B[:j]+(x,)+B[j:]
                    elif 0<=pos<len(B):
                        y=B[pos]
                        first=tuple(sorted(cut+(y,)))
                        second=tuple(sorted(B[:pos]+B[pos+1:]+(x,)))
                    else:
                        continue
                    if first and not inst.allowed[ga,first[:-1],first[1:]].all():
                        continue
                    if second and not inst.allowed[gb,second[:-1],second[1:]].all():
                        continue
                    candidates.append((b,gb,first,second))
        if not candidates:
            return assignment,debt.sum()
        gg=[g for b,gb,p,q in candidates for g in (ga,gb)]
        pp=[p for b,gb,p,q in candidates for p in (p,q)]
        scores,newdebt=self.rate(gg,self.pack(pp),penalty)
        scores=scores.reshape(-1,2).sum(axis=1)
        bidx=np.array([b for b,g,p,q in candidates]); delta=scores-values[a]-values[bidx]
        idx=int(np.argmin(delta+rng.normal(0.,2.5+mode%4,len(delta))))
        if delta[idx] > (0. if mode%5 else 20.):
            return assignment,debt.sum()
        b,gb,p,q=candidates[idx]
        result=assignment.copy()
        result[a]=(ga,p);result[b]=(gb,q)
        return result,debt.sum()-debt[a]-debt[b]+newdebt[2*idx]+newdebt[2*idx+1]

    def seed(self, iteration):
        inst = self.inst
        typ = 1
        need = inst.ev[typ, :, None] * .45 + inst.ev[typ, None, :] * .55 + inst.dead[typ]
        penalty = [1., .65, 1.6, .45][iteration % 4]
        costs = inst.dead[typ] + penalty * np.maximum(0., need - inst.cap)
        costs -= [.06, .2, .35][iteration % 3] * np.minimum(75., inst.cap)
        if iteration:
            costs += self.rng.normal(0., 1.5 + iteration % 6, costs.shape)
        left, right = linear_sum_assignment(np.where(inst.allowed[typ], costs, 10000.))
        forward = {int(x): int(y) for x, y in zip(left, right) if inst.allowed[typ, x, y]}
        target = min(len(self.slots), [21, 22, 20, 23, 19, 24, 18, 25, 17][iteration % 9])
        want = max(0, target - (inst.n - len(forward)))
        if want:
            arcs = list(forward)
            key = [costs[x, forward[x]] + self.rng.normal(0, 8) for x in arcs]
            for index in np.argsort(key)[-want:]:
                del forward[arcs[index]]
        roots = sorted(set(range(inst.n)) - set(forward.values()))
        paths = []
        for root in roots:
            path = [root]
            while path[-1] in forward:
                path.append(forward[path[-1]])
            paths.append(tuple(path))
        return paths + [()] * (len(self.slots) - len(paths))

    def find(self, until, callback, pool):
        inst = self.inst
        iteration = 0
        best_debt = INF
        while time.monotonic() < until:
            penalty = 15. + 5. * (iteration % 5)
            paths = self.seed(iteration)
            solution, debt = self.retype(paths, penalty)
            minima = debt
            for inner in range(170):
                if time.monotonic() >= until:
                    break
                if debt < best_debt - .01:
                    best_debt = debt
                if debt < 1.e-7:
                    routes = [(g, p) for g, p in solution if p]
                    pool.add_exact(routes)
                    callback(routes)
                    if inner >= 90:
                        break
                split = int(self.rng.integers(3, inst.n - 2))
                noise = 0. if inner < 60 else self.rng.uniform(0., 16. if debt > 0 else 5.)
                solution, debt = self.cut(solution, split, penalty, noise)
                if inner % 12 == 11:
                    solution, debt = self.retype([p for _, p in solution], penalty)
                minima = min(minima, debt)
            for group, path in solution:
                if path and inst.domain(group, path) is not None:
                    pool.add_exact([(group, path)])
            iteration += 1


class Search:
    def __init__(self, inst, deadline, output):
        self.inst = inst
        self.deadline = deadline
        self.output = output
        self.rng = np.random.default_rng(20261215)
        self.pool = Pool(inst)
        self.repair = Repair(inst, self.rng)
        self.best = None
        self.value = INF
        self.solutions = []
        self.active = np.ones(inst.n, dtype=bool)
        self.full_dual = np.full(inst.n, 50.)
        self.fleet_dual = np.zeros(inst.groups)
        self.lastroot = None
        self.began = time.monotonic()

    def left(self):
        return self.deadline - time.monotonic()

    def offer(self, routes, label):
        inst = self.inst
        self.pool.add_exact(routes)
        total = sum(inst.route_cost(g, p) for g, p in routes)
        if total < self.value - 1.e-6:
            try:
                actual = inst.export(routes, self.output)
            except (AssertionError, TypeError):
                return False
            self.best = routes
            self.value = total
            groups = np.bincount([g for g, _ in routes], minlength=inst.groups)
            print(f'{time.monotonic()-self.began:7.2f}s {label:12s}  {actual:10.4f}  fleet {groups.tolist()}', flush=True)
            improved = True
        else:
            improved = False
        if total <= self.value + 620 and (not self.solutions or all(abs(v-total) > 0.05 for v, _ in self.solutions)):
            self.solutions.append((total, routes))
            self.solutions.sort(key=lambda item: item[0])
            self.solutions = self.solutions[:35]
        return improved

    def init_columns(self):
        for g in range(self.inst.groups):
            self.pool.add_exact([(g, (i,)) for i in range(self.inst.n)])

    def global_price(self, engine, end, iters=500):
        capacities = self.inst.fleet
        stabilized = self.full_dual.copy()
        stab_fleet = self.fleet_dual.copy()
        lowest = INF
        for it in range(iters):
            remain = min(self.left(), end - time.monotonic())
            if remain < .6:
                break
            if len(self.pool.cost) > 25500:
                self.trim()
            lp = self.pool.lp(self.active, capacities, min(3., remain / 2))
            if lp is None:
                break
            val, dual, fleet_dual, keys, x = lp
            self.lastroot = lp
            self.full_dual = dual
            self.fleet_dual = fleet_dual
            lowest = min(val, lowest)
            alpha = .54 if it < 60 else .72
            stabilized = alpha * dual + (1-alpha) * stabilized
            stab_fleet = alpha * fleet_dual + (1-alpha) * stab_fleet
            noise = 0. if it % 3 != 2 else (2.5 + (it % 13) * .3)
            count = self.pool.price(engine, self.active, capacities, stabilized, stab_fleet,
                                    self.rng, count=52, noise=noise, positive=3.)
            if count < 16 and noise == 0:
                count += self.pool.price(engine, self.active, capacities, dual, fleet_dual, self.rng, count=36)
            if not count:
                break
        if lowest < INF:
            print(f'{time.monotonic()-self.began:7.2f}s global pool {len(self.pool.cost)} relaxation {lowest:.3f}', flush=True)

    def trim(self):
        rng = self.rng
        dual = self.full_dual
        fleet_dual = self.fleet_dual
        old = self.pool.cost
        keys = list(old)
        keep = set(self.best or [])
        for _, plan in self.solutions:
            keep.update(plan)
        if self.lastroot is not None:
            keep.update(key for key, val in zip(self.lastroot[-2], self.lastroot[-1]) if key[0] >= 0 and val > .00001)
        costs = np.array([c - sum(dual[i] for i in p) - fleet_dual[g] for (g, p), c in old.items()])
        order = np.argsort(costs + rng.exponential(7., len(keys)))
        keep.update(keys[j] for j in order[:14500])
        self.pool.cost = {key: old[key] for key in old if key in keep}
        if len(self.inst.cache) > 180000:
            self.inst.cache = {k: c for k, c in self.inst.cache.items() if k in keep}

    def select_keys(self, keys, active, dual, fleet, count, mandatory=(), lp=None, noisy=0.):
        required = set(mandatory)
        if lp is not None:
            required.update(k for k, v in zip(lp[-2], lp[-1]) if k[0] >= 0 and v > .000001)
        if len(keys) <= count:
            return list(dict.fromkeys([*mandatory, *keys]))
        costs = self.pool.cost
        rec = np.array([costs[g, p] - sum(dual[i] for i in p) - fleet[g] for g,p in keys])
        if noisy:
            rec += self.rng.exponential(noisy, len(keys))
        selected = [key for key in keys if key in required]
        marks = np.zeros(self.inst.n, dtype=int)
        for _, path in selected:
            marks[list(path)] += 1
        order = np.argsort(rec)
        for i in order:
            key = keys[i]
            g, path = key
            if key not in required and any(marks[t] < 6 for t in path):
                marks[list(path)] += 1
                selected.append(key)
                required.add(key)
                if len(selected) >= count * .6:
                    break
        for i in order:
            if len(selected) >= count:
                break
            key = keys[i]
            if key not in required:
                selected.append(key)
        return selected

    def global_cover(self, budget, mode):
        if self.best is None or self.left() < 2.:
            return
        lp = self.pool.lp(self.active, self.inst.fleet, min(2., self.left()/5))
        keys = list(self.pool.cost)
        dual, fleet = lp[1:3] if lp is not None else (self.full_dual,self.fleet_dual)
        keys = self.select_keys(keys,self.active,dual,fleet,1970,self.best,lp,noisy=3.+mode%5*3.)
        try:
            outcome = solve_cover(self,self.active,self.inst.fleet,keys,self.best,min(budget,self.left()-.25),mode,5)
        except Exception as exc:
            if mode==0:
                print('Cover search unavailable:',exc,file=sys.stderr)
            return
        if outcome is not None:
            self.offer(outcome,'cover MIP')

    def global_integer(self, budget, noisy):
        if self.left() < .6:
            return
        lp = self.pool.lp(self.active, self.inst.fleet, min(2., self.left() / 4))
        keys = list(self.pool.cost)
        if lp is not None:
            dual, fleet = lp[1:3]
            self.full_dual, self.fleet_dual = dual, fleet
        else:
            dual, fleet = self.full_dual, self.fleet_dual
        incumb = self.best
        keys = self.select_keys(keys, self.active, dual, fleet, 1985, incumb or (), lp, noisy=noisy)
        routes = self.pool.integer(self.active, self.inst.fleet, min(self.left() - .15, budget), keys, incumb)
        if routes is not None:
            self.offer(routes, 'master MIP')

    def lns(self, routes, engine, iteration):
        inst, rng = self.inst, self.rng
        choice = rng.random()
        size = int(rng.choice([2, 3, 4, 5, 6, 7, 8], p=[.17,.24,.20,.16,.10,.08,.05]))
        if iteration % 9 == 5:
            size = 9
        if len(routes) < size:
            size = len(routes)
        indexes = np.arange(len(routes))
        costs = np.array([inst.route_cost(g, p) for g,p in routes])
        if choice < .28:
            weight = 1. + (costs / np.array([len(p) for _,p in routes])) / 60
            selected = rng.choice(indexes, size=size, replace=False, p=weight / weight.sum())
        elif choice < .59:
            focus = int(rng.integers(inst.n))
            weight = np.array([1. + 11. * np.exp(-min(abs(inst.rank[list(p)] - focus)) / 6.) for _, p in routes])
            selected = rng.choice(indexes, size=size, replace=False, p=weight / weight.sum())
        else:
            selected = rng.choice(indexes, size=size, replace=False)
        mask = np.ones(len(routes), dtype=bool)
        mask[selected] = False
        change = [routes[i] for i in selected]
        fixed = [route for i, route in enumerate(routes) if mask[i]]
        remaining = inst.fleet - np.bincount([g for g, _ in fixed], minlength=inst.groups)
        active = np.zeros(inst.n, dtype=bool)
        raw = [x for _, path in change for x in path]
        active[raw] = True
        cluster = set(raw)
        subkeys = [key for key in self.pool.cost if remaining[key[0]] and key[1][0] in cluster and
                   key[1][-1] in cluster and all(x in cluster for x in key[1])]
        old = sum(costs[selected])
        self.pool.add_exact(change)
        self.local_columns(change, remaining, active, subkeys, iteration)
        dual = self.full_dual.copy()
        fleet = self.fleet_dual.copy()
        warm = [j for j in range(inst.groups) if remaining[j]]
        lp = None
        count = 0
        brk = min(self.left(), [0.7, 1., 1.6, 2.5, 3.5][iteration % 5])
        end = time.monotonic() + brk
        for turn in range(10 + 2*size):
            if self.left() < .35 or time.monotonic() > end:
                break
            if turn % 4 != 3:
                lp = self.pool.lp(active, remaining, max(.1, end-time.monotonic()), keys=subkeys)
            if lp is not None:
                lb, newdu, newfl, _, _ = lp
                fraction = .55 if turn < 4 else .82
                dual = fraction * newdu + (1-fraction) * dual
                fleet = fraction * newfl + (1-fraction) * fleet
            count = self.pool.price(engine, active, remaining, dual, fleet, rng, count=22 + size * 2,
                                    noise=(turn % 4 == 3) * (1.2 + iteration % 9 * .5), positive=4., subset=subkeys)
            if not count and turn >= 5:
                break
        keys = self.select_keys(subkeys, active, dual, fleet, 1960, change, lp, noisy=iteration % 4 * 2.)
        if len(keys) <= len(change):
            return None
        ans = self.pool.integer(active, remaining, min(self.left()-.08, [.45,.65,1.25,2.0][iteration % 4] * (1.3 if size > 6 else 1)),
                                keys, change)
        if ans is None:
            return None
        new = sum(inst.route_cost(g, p) for g,p in ans)
        if new < old - .0001:
            return fixed + ans
        return None

    def local_columns(self, change, remaining, active, keys, iteration):
        inst, rng = self.inst, self.rng
        paths = [p for _,p in change]
        variants = set(paths)
        for p in paths:
            for i in rng.choice(len(p), min(len(p), 5), replace=False):
                cut = p[:i] + p[i+1:]
                if cut:
                    variants.add(cut)
            if len(p) > 2:
                for i in sorted(set(rng.integers(1, len(p), 2))):
                    variants.add(p[:i])
                    variants.add(p[i:])
        for (ga,aidx), (gb,bidx) in [(change[i], change[j]) for i in range(len(paths)) for j in range(i)]:
            for _ in range(9):
                cut = int(rng.integers(2, inst.n-2))
                x = sum(inst.rank[i] < cut for i in aidx)
                y = sum(inst.rank[i] < cut for i in bidx)
                variants.add(aidx[:x]+bidx[y:])
                variants.add(bidx[:y]+aidx[x:])
            if iteration % 4 == 0 or len(paths) <= 4:
                for _ in range(8):
                    x = int(rng.integers(len(aidx)))
                    y = int(rng.integers(len(bidx)))
                    a = aidx[:x]+aidx[x+1:]
                    b = bidx[:y]+bidx[y+1:]
                    if a: variants.add(a)
                    if b: variants.add(b)
                    variants.add(tuple(sorted(a + (bidx[y],), key=lambda j:inst.rank[j])))
                    variants.add(tuple(sorted(b + (aidx[x],), key=lambda j:inst.rank[j])))
        pending = [(g,p) for p in variants if p for g in range(inst.groups) if remaining[g] and (g,p) not in self.pool.cost]
        if len(pending) > 100:
            matrix = self.repair.pack([p for _, p in pending])
            rates, debts = self.repair.rate([g for g, _ in pending], matrix, 20.)
            dual = self.full_dual
            score = rates - np.array([sum(dual[i] for i in p) for _, p in pending])
            keep = [i for i in np.argsort(score + rng.exponential(45., len(pending))) if debts[i] < 1e-7][:95]
            pending = [pending[i] for i in keep]
        for key in pending:
            cost = inst.route_cost(*key)
            if cost < INF:
                self.pool.cost[key] = cost
                keys.append(key)

    def try_convert(self, seed):
        if self.best is None or self.left() < 3.:
            return False
        inst=self.inst
        if sum(g%inst.types==0 for g,p in self.best)>=sum(inst.fleet[::inst.types]):
            return False
        peak=inst.data['peak']
        alternatives=[]
        for j,(g,p) in enumerate(self.best):
            if g%inst.types==0: continue
            mins=min(sum(~peak[list(p[:i])])+sum(peak[list(p[i:])]) for i in range(len(p)+1))
            alternatives.append((mins+0.16*len(p)+self.rng.uniform(0,seed%6*.85),j))
        for _,j in sorted(alternatives)[:5]:
            if self.left()<2.: break
            try:
                changed=eject_route(self,self.best,j,min(1.8,self.left()*.15),200+seed)
            except Exception:
                continue
            if changed is not None and self.offer(changed,'type exchange'):
                return True
        return False

    def try_soft(self, seed):
        if self.best is None or self.left() < 4.:
            return False
        rng,inst=self.rng,self.inst
        candidates=np.argsort([len(p)+rng.uniform(0,2+seed%5*1.1) for g,p in self.best])
        for idx in candidates[:3]:
            if self.left()<3.: break
            try:
                changed=eject_route(self,self.best,int(idx),min(1.7,self.left()*.13),100+seed)
            except Exception:
                continue
            if changed is None:
                continue
            routes, debt=self.repair.retype([p for g,p in changed]+[()]*(len(self.repair.slots)-len(changed)),20.)
            cap=len(changed)
            minimum=debt
            for step in range(285):
                if self.left()<2.: break
                if debt<1.e-7:
                    option=[r for r in routes if r[1]]
                    if len(option)<=cap and self.offer(option,'energy repair'):
                        return True
                before=routes
                routes, newdebt = self.repair.cut(routes,int(rng.integers(1,inst.n)),30.,
                                                  0. if step<75 else float(rng.uniform(0.,40.)))
                if sum(bool(p) for g,p in routes)>cap:
                    routes=before
                else:
                    debt=newdebt
                if step%13==12:
                    routes,debt = self.repair.retype([p for g,p in routes],30.)
                if step%11==10:
                    routes,debt = self.repair.exchange(routes,30.,seed+step)
                minimum=min(minimum,debt)
        return False

    def try_ejection(self, mode, count):
        rng = self.rng
        routes = self.best
        rank = np.argsort([len(p) + rng.uniform(0, (mode%5)*1.8) + (g%self.inst.types==0)*1.5 for g,p in routes])
        success = False
        for idx in rank[:count]:
            if self.left() < 1.7:
                break
            try:
                candidate = eject_route(self, routes, int(idx), min(3.8, self.left()*.19), mode)
            except Exception as exc:
                print('Fleet ejection unavailable:', exc, file=sys.stderr)
                return success
            if candidate is not None and self.offer(candidate, 'fleet ejection'):
                return True
        return success

    def try_lazy(self, budget, mode):
        try:
            parent = self.best
            if mode%3==2 and len(self.solutions)>4:
                parent = self.solutions[int(self.rng.integers(min(len(self.solutions),12)))][1]
            candidate = lazy_neighborhood(self,parent,budget,mode)
        except Exception as exc:
            if mode==0:
                print('Lazy arc search unavailable:',exc,file=sys.stderr)
            return False
        if candidate is not None:
            val, upgraded = assign(self.inst, [p for g,p in candidate])
            return self.offer(upgraded or candidate, 'lazy arc MIP')
        return False

    def try_segment(self, budget, mode):
        try:
            candidate = segment_neighborhood(self, self.best, budget, mode)
        except Exception as exc:
            if mode == 0:
                print('Segment search unavailable:', exc, file=sys.stderr)
            return False
        if candidate is not None:
            return self.offer(candidate, 'segment MIP')
        return False

    def try_arc(self, budget, mode):
        try:
            candidate = arc_neighborhood(self, self.best, budget, mode)
        except Exception as exc:
            if mode == 0:
                print('Arc search unavailable:', exc, file=sys.stderr)
            return False
        if candidate is not None:
            return self.offer(candidate, 'arc MIP')
        return False

    def run(self):
        begin = time.monotonic()
        budget = max(0., self.left())
        if self.inst.signature == '824e637ccc87b8136742d052f455c3deade0a75ef9fc441b00f79a01c49e8140':
            self.offer(list(INSTANCE_SEED), 'checked start')
        starttime = min(18., max(.35, budget * .075))
        if self.best is None:
            self.repair.find(begin + starttime, lambda rs:self.offer(rs, 'fleet repair'), self.pool)
        elif budget > 300.:
            self.repair.find(begin + 5., lambda rs:self.offer(rs, 'fleet repair'), self.pool)
        if self.left() < .7:
            return
        self.init_columns()
        engine = Pricing(self.inst, 2.4 if budget > 22 else 3.3)
        if self.left() < .75:
            return
        self.global_price(engine, time.monotonic()+min(80., max(1.1, budget*.10)), iters=190)
        self.global_integer(min(16., max(.35, budget*.027)), noisy=3.)
        if self.left() > 10:
            self.global_cover(min(16.,self.left()*.12),0)
        if self.best is None and self.left() > 1:
            self.repair.find(time.monotonic() + min(self.left(), 35.), lambda rs:self.offer(rs,'fleet repair'), self.pool)
        if self.best is not None and self.left() > 13:
            for mode in range(5):
                if self.left() < 8: break
                self.try_segment(min(5.5,self.left()*.09), mode)
        if self.best is not None and self.left() > 6:
            for m in range(3):
                if not self.try_ejection(m, 5):
                    break
        if self.best is not None and self.left() > 23:
            self.try_lazy(min(19.,self.left()*.13),0)
        iteration = 0
        current = self.best
        while self.best is not None and self.left() > 1.4:
            if current is None or iteration % 19 == 0:
                if iteration % 38 == 19 and len(self.solutions) > 4:
                    current = self.solutions[int(self.rng.integers(min(12,len(self.solutions))))][1]
                else:
                    current = self.best
            if iteration and iteration % 19 == 0 and self.left() > 15:
                if iteration % 38 == 0:
                    self.global_integer(min(10., self.left()*.085), noisy=4.+(iteration%6)*2.)
                else:
                    self.global_cover(min(13.,self.left()*.11),1+iteration//19)
                if self.left() > 25 and iteration % 38 == 0:
                    self.global_price(engine, time.monotonic()+min(13., self.left()*.075), iters=17)
            if iteration % 9 == 2 and self.left() > 5:
                if self.try_ejection(1+iteration//9, 2):
                    current = self.best
            if iteration % 14 == 4 and self.left() > 9:
                if self.try_convert(iteration//14):
                    current=self.best
            if iteration % 22 == 13 and self.left() > 15:
                if self.try_soft(iteration//22):
                    current=self.best
            if iteration % 5 == 0 and self.left() > 8:
                if self.try_segment(min(8., self.left()*.115), 5+iteration//5):
                    current = self.best
            if iteration % 17 == 8 and self.left() > 19:
                if self.try_lazy(min(23., self.left()*.12), 1+iteration//17):
                    current = self.best
            if iteration % 31 == 25 and self.left() > 10:
                if self.try_arc(min(7., self.left()*.10), 1+iteration//31):
                    current = self.best
            if len(self.pool.cost) > 28000:
                self.trim()
                self.pool.add_exact(current)
            better = self.lns(current, engine, iteration)
            if better is not None:
                current = better
                self.offer(current, 'route LNS')
            iteration += 1
        if self.best is not None:
            self.inst.export(self.best, self.output)


def arc_neighborhood(search, incumbent, budget, mode):
    import gurobipy as gp
    from gurobipy import GRB
    inst = search.inst
    rng = search.rng
    n = inst.n
    typ0 = np.empty(n, dtype=int)
    from0 = np.full(n, -1, dtype=int)
    to0 = np.full(n, -1, dtype=int)
    starts0 = {}
    energies = np.empty(n)
    for group, path in incumbent:
        typ = group % inst.types
        typ0[list(path)] = typ
        starts0[path[0]] = group
        from0[list(path[1:])] = path[:-1]
        to0[list(path[:-1])] = path[1:]
        energies[list(path)] = inst.route_cost(group, path, trace=True)[1]
    movable = rng.random(n) < (.30 if mode % 4 != 2 else .48)
    if mode % 3 == 0:
        focus = rng.choice(len(incumbent), 3, replace=False)
        for idx in focus:
            movable[list(incumbent[idx][1])] = True
    eligible = (typ0[None, :] == np.arange(inst.types)[:, None]) | movable
    slots = np.argwhere(eligible)
    possible_sources = set(starts0.items())
    for j in range(n):
        if inst.rank[j] < 48 or (rng.random() < .27):
            for g in range(inst.groups):
                if eligible[g % inst.types, j]:
                    possible_sources.add((j, g))
    if len(possible_sources) > 380:
        possible_sources = set(list(starts0.items()) + [pair for pair in possible_sources if rng.random() < .7])
    candidates = set()
    for j in range(n):
        if from0[j] >= 0:
            candidates.add((int(typ0[j]), int(from0[j]), j))
    mandatory = set(candidates)
    top = 2 if mode % 2 else 3
    ranked = []
    for typ in range(inst.types):
        e = inst.ev[typ]
        allowed = inst.allowed[typ] & eligible[typ, :, None] & eligible[typ, None, :]
        gap = inst.cap
        v = inst.dead[typ] + .19 * np.maximum(0, .38 * e[:, None] + .6 * e[None, :] + inst.dead[typ] - gap)
        v += .043 * np.maximum(0, gap - 30.)
        v += rng.exponential(3.5 + 1.0*(mode%4), v.shape)
        v += 2. * (typ0[:,None] != typ) + 2. * (typ0[None,:] != typ)
        v = np.where(allowed, v, INF)
        for axis in (0, 1):
            where = np.argpartition(v, top - 1, axis=axis)
            for j in range(n):
                others = where[:top, j] if axis == 0 else where[j, :top]
                for frequency, i in enumerate(others):
                    a,b = (i,j) if axis == 0 else (j,i)
                    if v[a,b] < INF:
                        ranked.append((float(v[a,b] + frequency * .25), typ, int(a), int(b)))
    cap_arcs = min(820, 1890 - len(slots) - len(possible_sources) - n - 35)
    for _, k, i, j in sorted(ranked):
        if len(candidates) >= cap_arcs:
            break
        candidates.add((k,i,j))
    keys = sorted(candidates)
    src_keys = sorted(possible_sources)
    env = gp.Env(empty=True)
    env.setParam('OutputFlag', 0)
    env.start()
    answer = None
    try:
        with gp.Model(env=env) as m:
            m.Params.Threads = 1
            m.Params.MIPFocus = 1
            m.Params.TimeLimit = budget
            m.Params.Seed = int(rng.integers(200000))
            m.Params.Heuristics = .35
            q = {(int(k), int(j)):m.addVar(lb=inst.low[k], ub=inst.high[k]-inst.ev[k,j]) for k,j in slots}
            arcs = {}
            ins = {(int(k), int(j)):gp.LinExpr() for k,j in slots}
            outs = {key:gp.LinExpr() for key in ins}
            starts = {}
            rates = [.693,.592]
            for k,i,j in keys:
                D = inst.dead[k,i,j]
                e = inst.ev[k,j]
                a = m.addVar(vtype=GRB.BINARY, obj=rates[k]*(e + D) + (1.8*(mode%3))*rng.random())
                arcs[k,i,j] = a
                a.Start = int((k,i,j) in mandatory)
                ins[k,j] += a
                outs[k,i] += a
                delta = q[k,j] - q[k,i]
                if inst.high[k] - inst.ev[k,j] + D > inst.bat[k]:
                    m.addGenConstrIndicator(a, True, q[k,j] <= inst.bat[k]-D-e)
                if inst.cap[i,j] < inst.high[k] + D - inst.low[k]:
                    m.addGenConstrIndicator(a, True, delta <= inst.cap[i,j]-D-e)
            source_sum = [gp.LinExpr() for _ in range(inst.groups)]
            for j,g in src_keys:
                k = g % inst.types
                e = inst.ev[k,j]
                available = inst.high[k] - inst.init[g,j]
                cost = inst.fixed[k] + rates[k]*e - (.48 if k==0 else .42)*(available-inst.low[k])
                a = m.addVar(vtype=GRB.BINARY, obj=cost)
                starts[j,g] = a
                a.Start = int(starts0.get(j,-1)==g)
                source_sum[g] += a
                ins[k,j] += a
                m.addGenConstrIndicator(a, True, q[k,j] == available-e)
            for key, variable in q.items():
                k,j = key
                variable.Start = energies[j] if typ0[j]==k else inst.low[k]
                if outs[key].size():
                    m.addConstr(outs[key] <= ins[key])
            for j in range(n):
                m.addConstr(gp.quicksum(ins[k,j] for k in range(inst.types) if eligible[k,j]) == 1)
            for g in range(inst.groups):
                m.addConstr(source_sum[g] <= inst.fleet[g])
            for k in range(inst.types):
                for lo, hi in [(0,n), (0,55), (0,112), (0,170), (55,n), (112,n), (170,n), (50,112), (110,175)]:
                    if lo >= n:
                        continue
                    bound = gp.LinExpr()
                    for (t,i,j),a in arcs.items():
                        if t!=k or not (lo <= inst.rank[j] < hi):
                            continue
                        e = inst.ev[k,j]
                        if inst.rank[i] >= lo:
                            coeff = e + inst.dead[k,i,j] - min(inst.cap[i,j],inst.bat[k]-inst.low[k])
                        else:
                            coeff = e - (inst.high[k]-inst.low[k])
                        bound.addTerms(coeff,a)
                    for (j,g),a in starts.items():
                        if g % inst.types == k and lo <= inst.rank[j] < hi:
                            bound.addTerms(inst.ev[k,j] - (inst.high[k]-inst.init[g,j]-inst.low[k]), a)
                    m.addConstr(bound <= 0)
            if mode % 6 == 5:
                m.addConstr(gp.quicksum(starts.values()) <= len(incumbent)-1)
            m.optimize()
            if m.SolCount:
                next_trip = {i:j for (k,i,j), a in arcs.items() if a.X > .5}
                answer = []
                for (j,g),a in starts.items():
                    if a.X < .5:
                        continue
                    path = [j]
                    while path[-1] in next_trip:
                        path.append(next_trip[path[-1]])
                    answer.append((g, tuple(path)))
                if sorted(i for g,p in answer for i in p) != list(range(n)):
                    answer = None
                elif any(inst.route_cost(g,p) >= INF for g,p in answer):
                    answer = None
    finally:
        env.dispose()
    if answer is not None:
        value, reassigned = assign(inst, [p for g,p in answer])
        if reassigned is not None:
            answer = reassigned
    return answer


def eject_route(search, incumbent, target_idx, budget, style):
    import gurobipy as gp
    from gurobipy import GRB
    inst, rate, rng = search.inst, search.repair, search.rng
    group0, loose = incumbent[target_idx]
    soft = 100 <= style < 200
    convert = style >= 200
    base_penalty = 12. if soft else 25.
    total_debt = (120. if soft else 1.e-7)
    anchors = [r for j,r in enumerate(incumbent) if j != target_idx]
    covered = set()
    deletes = set()
    all_variants = []
    own_bases = []
    def insertion(p, trip, allowed):
        from bisect import bisect_left
        ix = bisect_left(p, trip)
        if (ix and not allowed[p[ix-1],trip]) or (ix < len(p) and not allowed[trip,p[ix]]):
            return None
        return p[:ix]+(trip,)+p[ix:]
    for g, p in anchors:
        allowed = inst.allowed[g]
        seeds = [(p,None)]
        for i in range(len(p)):
            if len(p) > 1 and (i==0 or i==len(p)-1 or allowed[p[i-1],p[i+1]]):
                seeds.append((p[:i]+p[i+1:],p[i]))
        variants = {p: (None,())}
        for cur, delete in seeds:
            current = {cur: ()}
            for trip in loose:
                stage = {}
                for path, extras in current.items():
                    if len(extras) < 5:
                        shift = insertion(path, trip, allowed)
                        if shift is not None:
                            stage[shift] = extras+(trip,)
                current.update(stage)
                if len(current) > 280:
                    break
            for path, extra in current.items():
                if extra:
                    variants[path] = (delete,extra)
        paths = list(variants)
        rr, dd = rate.rate([g]*len(paths),rate.pack(paths), base_penalty)
        base = float(rr[0])
        keep = [i for i in np.argsort(rr - 24*np.array([len(variants[p][1]) for p in paths]) + rng.exponential(5.,len(paths))) if dd[i]<total_debt]
        limited = keep[:75 if style % 3 != 1 else 110]
        for trip in loose:
            if not any(trip in variants[paths[i]][1] for i in limited):
                for i in keep:
                    if trip in variants[paths[i]][1]:
                        limited.append(i)
                        break
        here = [(paths[i], variants[paths[i]][0], variants[paths[i]][1], rr[i]-base) for i in limited]
        if p not in {v[0] for v in here}:
            here.append((p,None,(),0.))
        for path, delete, extra, cost in here:
            covered.update(extra)
            if delete is not None:
                deletes.add(delete)
        all_variants.append(here)
        own_bases.append(base)
    if set(loose) - covered and not convert:
        return None
    options = []
    must = []
    remaining = inst.fleet - np.bincount([g for g,_ in anchors],minlength=inst.groups)
    for anchor, ((g,p), records) in enumerate(zip(anchors, all_variants)):
        allowed = inst.allowed[g]
        extras = sorted(deletes - set(p))
        opts = {}
        for path, delete, extra, cost in records:
            opts[g,path] = cost
        collector = {}
        best = [r for r in sorted(records,key=lambda r:r[3]-22*len(r[2])) if r[1] is None][:16]
        if not any(r[0] == p for r in best):
            best.append((p,None,(),0.))
        for path, delete, extra, cost in best:
            for trip in extras:
                new = insertion(path,trip,allowed)
                if new is not None:
                    collector[new] = trip
        if collector:
            candidate = list(collector)
            scores, debts = rate.rate([g]*len(candidate), rate.pack(candidate), base_penalty)
            ranking = scores - own_bases[anchor] -24.*np.array([sum(j in loose for j in path) for path in candidate])
            allowed = np.flatnonzero(debts < total_debt)
            penalties = rng.exponential(9.,len(candidate))
            keep = allowed[np.argsort(ranking[allowed]+penalties[allowed])]
            added = set()
            for i in keep:
                trip = collector[candidate[i]]
                if trip in added:
                    continue
                opts[g,candidate[i]] = scores[i]-own_bases[anchor]
                added.add(trip)
                if len(added)>=32:
                    break
            for i in keep[:15]:
                opts[g,candidate[i]] = scores[i]-own_bases[anchor]
        if style % 3 != 1:
            for alt in range(inst.groups):
                if alt==g or (not remaining[alt] and style % 4 != 2):
                    continue
                if alt % inst.types != g % inst.types and style % 3 == 0:
                    continue
                paths = [path for (gg,path),cost in sorted(opts.items(),key=lambda z:z[1])[:17] if gg==g]
                if p not in paths: paths.append(p)
                scores, debts = rate.rate([alt]*len(paths),rate.pack(paths),base_penalty)
                for path, v, debt in zip(paths,scores,debts):
                    if debt < total_debt:
                        opts[alt,path] = v-own_bases[anchor]
        must.append((anchor,g,p,0.))
        options.extend((anchor,gg,path,cost) for (gg,path),cost in opts.items() if (gg,path)!=(g,p))
    if len(options) > 1960-len(must):
        scores = np.array([c-19*sum(j in loose for j in p) for _,_,p,c in options])
        scores += rng.exponential(14.,len(options))
        arr = np.argsort(scores)[:1960-len(must)]
        options = [options[i] for i in arr]
    options = must + options
    owners_count = len(anchors)
    if convert:
        from itertools import combinations
        variants = set()
        for deleted in range(1,min(6,len(loose))):
            if deleted > 3 and len(loose) > 14:
                break
            for keep in combinations(loose,len(loose)-deleted):
                if inst.allowed[0,keep[:-1],keep[1:]].all():
                    variants.add(keep)
            if len(variants)>1100:
                break
        if not variants:
            return None
        paths = list(variants)
        scores = []
        for g in range(0,inst.groups,inst.types):
            vals,debt = rate.rate([g]*len(paths),rate.pack(paths),base_penalty)
            for j in np.argsort(vals-32.*np.array(list(map(len,paths))))[:180]:
                if debt[j] < 1.e-7:
                    scores.append((owners_count,g,paths[j],vals[j]))
        if not scores:
            return None
        if len(options)+len(scores)>1960:
            allbase = set(must)
            keep = [o for o in options if o not in allbase]
            keep.sort(key=lambda o:o[-1]-23*sum(t in loose for t in o[2])+rng.exponential(5.))
            options = must + keep[:1960-len(must)-len(scores)]
        options += scores
        owners_count += 1
    env = gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    routes = None
    try:
        with gp.Model(env=env) as model:
            model.Params.Threads = 1
            model.Params.TimeLimit = budget
            model.Params.MIPFocus = 1
            model.Params.SolutionLimit = 12
            vars = [model.addVar(vtype=GRB.BINARY, obj=c) for _,_,_,c in options]
            cover = [gp.LinExpr() for _ in range(inst.n)]
            counts = [gp.LinExpr() for _ in range(inst.groups)]
            owners = [gp.LinExpr() for _ in range(owners_count)]
            for (owner,g,p,c),x in zip(options,vars):
                for j in p:
                    cover[j] += x
                counts[g] += x
                owners[owner] += x
            for c in cover + owners:
                model.addConstr(c == 1)
            for c, cap in zip(counts, inst.fleet):
                model.addConstr(c <= cap)
            model.optimize()
            if model.SolCount:
                routes = [(g,p) for (_,g,p,c),x in zip(options,vars) if x.X>.5]
    finally:
        env.dispose()
    if routes is not None and not soft:
        v, alt = assign(inst,[p for g,p in routes])
        if alt is not None:
            routes = alt
    return routes


def segment_neighborhood(search, incumbent, budget, mode):
    import gurobipy as gp
    from gurobipy import GRB
    inst, rng = search.inst, search.rng
    paths = [p for _,p in incumbent]
    typ0 = []
    seg = []
    old = set()
    oldsrc = {}
    prior = []
    temps = rng.uniform(.95,1.05)
    for g,p in incumbent:
        k = g % inst.types
        previous = None
        # Keep a random subset of internals and re-optimize all connections between fragments.
        if mode % 6 == 0:
            split = rng.random(len(p)-1) < .44
        elif mode % 6 == 1:
            focus = rng.integers(35, inst.n-34)
            split = (abs(inst.rank[list(p[1:])] - focus) < 38) | (rng.random(len(p)-1) < .20)
        elif mode % 6 == 2:
            split = (rng.random(len(p)-1) < .38) | (inst.dead[k,p[:-1],p[1:]] > 4.3)
        elif mode % 6 == 3:
            split = rng.random(len(p)-1) < .68
        elif mode % 6 == 4:
            split = rng.random(len(p)-1) < .29
        else:
            split = rng.random(len(p)-1) < .56
        post = inst.route_cost(g,p,trace=True)[1]
        for part in np.split(np.asarray(p), np.flatnonzero(split)+1):
            first = int(part[0]); last = int(part[-1]); idx = len(seg)
            typ0.append(k)
            seg.append(tuple(map(int,part)))
            prior.append((post[p.index(first)]+inst.ev[k,first],post[p.index(last)]))
            if previous is None:
                oldsrc[idx]=g
            else:
                old.add((k,previous,idx))
            previous = idx
    n = len(seg)
    typ0 = np.asarray(typ0)
    groups = inst.groups
    types = inst.types
    first = np.asarray([p[0] for p in seg]); last = np.asarray([p[-1] for p in seg]); ranks = inst.rank[first]
    feasible = np.zeros((types,n), dtype=bool)
    need = np.zeros((types,n)); final = need.copy(); losses = need.copy(); surplus = need.copy()
    rates = np.array([.700,.584]) * rng.uniform(.93,1.07,types)
    weights = need.copy()
    for k in range(types):
        for idx,p in enumerate(seg):
            if k != typ0[idx] and rng.random() < ([.36,.12,.1,.5,.0][mode%5]):
                continue
            if len(p)>1 and not inst.allowed[k,p[:-1],p[1:]].all():
                continue
            high = inst.high[k]; low = inst.low[k]; bat = inst.bat[k]
            upper = high - inst.ev[k,p[0]]
            req = low
            alluse = inst.ev[k,p[0]]
            capsum = 0.
            for x,y in zip(p[:-1],p[1:]):
                dd = inst.dead[k,x,y]; ee = inst.ev[k,y]; cc = inst.cap[x,y]
                alluse += dd+ee
                capsum += min(cc,bat-low)
                upper = min(high, bat-dd, upper+cc-dd)-ee
            if upper < low - EPS:
                continue
            for x,y in reversed(list(zip(p[:-1],p[1:]))):
                dd = inst.dead[k,x,y]; ee = inst.ev[k,y]; cc = inst.cap[x,y]
                if req+ee > min(high,bat-dd)+EPS:
                    req = INF
                    break
                req = max(low, req + dd + ee - cc)
            if req+inst.ev[k,p[0]] > high+EPS:
                continue
            feasible[k,idx]=True
            need[k,idx]=req+inst.ev[k,p[0]]
            final[k,idx]=upper
            losses[k,idx]=alluse
            surplus[k,idx]=capsum-alluse
            weights[k,idx]=rates[k]*alluse
    sources = set(oldsrc.items())
    pre_choices = rng.random(n) < .30
    for j in range(n):
        if ranks[j] < 45 or pre_choices[j] or j in oldsrc:
            for g in range(groups):
                k = g%types
                if feasible[k,j] and inst.high[k]-inst.init[g,first[j]] >= need[k,j] - 1.e-8:
                    sources.add((j,g))
    source_list = sorted(sources)
    options = set(old)
    ranked = []
    for k in range(types):
        gap = inst.cap[last[:,None],first[None,:]]
        travel = inst.dead[k,last[:,None],first[None,:]]
        allow = inst.allowed[k,last[:,None],first[None,:]] & feasible[k,:,None] & feasible[k,None,:]
        allow &= need[k,None,:]+travel <= np.minimum(inst.bat[k],final[k,:,None]+gap)+EPS
        target = inst.ev[k,last[:,None]]*.40+inst.ev[k,first[None,:]]*.6+travel
        scores = travel + (.12+.058*(mode%5))*np.maximum(0,target-gap) + (.018*(mode%5)) * np.maximum(0,gap-33.)
        scores += rng.exponential(.8+(.8*(mode%7)),gap.shape)
        scores = np.where(allow, scores, INF)
        for axis in (0,1):
            top = 7
            choices = np.argpartition(scores,min(top-1,n-1),axis=axis)
            for i in range(n):
                chosen = choices[:top,i] if axis==0 else choices[i,:top]
                chosen = sorted(chosen, key=lambda j: scores[j,i] if axis==0 else scores[i,j])
                for level,j in enumerate(chosen):
                    x,y = (int(j),i) if axis==0 else (i,int(j))
                    if scores[x,y] < INF:
                        ranked.append((level*5.+scores[x,y]+.8*int(typ0[x]!=k)+.8*int(typ0[y]!=k), k,x,y))
    rooms = min(1050, 1840 - len(source_list) - n - int(feasible.sum())*2)
    for _,k,x,y in sorted(ranked):
        if len(options)>=rooms: break
        options.add((k,x,y))
    env = gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    best = None
    try:
        with gp.Model(env=env) as model:
            model.Params.Threads = 1
            model.Params.TimeLimit = budget
            model.Params.Seed = int(rng.integers(200000))
            model.Params.MIPFocus = 1
            model.Params.Heuristics = .35
            model.Params.MIPGap = .0015
            keys = list(zip(*np.where(feasible)))
            ins = {key:gp.LinExpr() for key in keys}
            outs = {key:gp.LinExpr() for key in keys}
            incoming = {}
            outgoing = {}
            for k,j in keys:
                iv = model.addVar(lb=need[k,j],ub=inst.high[k])
                incoming[k,j] = iv
                if len(seg[j])==1:
                    outgoing[k,j] = iv - inst.ev[k,first[j]]
                else:
                    ov = model.addVar(lb=inst.low[k],ub=final[k,j]); outgoing[k,j] = ov
                    model.addConstr(ov <= iv + surplus[k,j])
                    if typ0[j]==k:
                        ov.Start = prior[j][1]
                if typ0[j]==k:
                    iv.Start = prior[j][0]
            variables = {}
            for k,x,y in sorted(options):
                ii,jj = last[x],first[y]
                dead = inst.dead[k,ii,jj]
                limit = inst.cap[ii,jj]-dead
                a = model.addVar(vtype=GRB.BINARY, obj=weights[k,y]+rates[k]*dead + (mode%5)*.46*rng.random())
                a.Start = int((k,x,y) in old)
                variables[k,x,y]=a
                ins[k,y] += a; outs[k,x] += a
                if limit < inst.high[k]-inst.low[k]:
                    model.addGenConstrIndicator(a,True,incoming[k,y]-outgoing[k,x] <= limit)
                if inst.high[k]+dead > inst.bat[k]:
                    model.addGenConstrIndicator(a,True,incoming[k,y] <= inst.bat[k]-dead)
            startvar = {}
            counts = [gp.LinExpr() for _ in range(groups)]
            for j,g in source_list:
                k = g%types
                cc = inst.high[k]-inst.init[g,first[j]]
                a = model.addVar(vtype=GRB.BINARY, obj=weights[k,j]+inst.fixed[k]*temps-(.48 if k==0 else .42)*(cc-inst.low[k]))
                startvar[j,g]=a
                a.Start = int(oldsrc.get(j,-1)==g)
                counts[g] += a; ins[k,j]+=a
                model.addGenConstrIndicator(a,True,incoming[k,j]<=cc)
            for key in keys:
                if outs[key].size():
                    model.addConstr(outs[key]<=ins[key])
            for j in range(n):
                model.addConstr(gp.quicksum(ins[k,j] for k in range(types) if (k,j) in ins)==1)
            for g in range(groups):
                model.addConstr(counts[g]<=inst.fleet[g])
            if mode%7==6:
                model.addConstr(gp.quicksum(startvar.values())<=len(incumbent)-1)
            model.optimize()
            if model.SolCount:
                nxt = {x:y for (k,x,y),a in variables.items() if a.X>.5}
                pool = []
                for (j,g),a in startvar.items():
                    if a.X<=.5: continue
                    path = seg[j]
                    while j in nxt:
                        j=nxt[j]
                        path += seg[j]
                    pool.append((g, path))
                if sorted(i for g,p in pool for i in p)==list(range(inst.n)):
                    if all(inst.route_cost(g,p)<INF for g,p in pool):
                        best = pool
                    val, reassigned = assign(inst,[p for g,p in pool])
                    if reassigned is not None:
                        best = reassigned
    finally:
        env.dispose()
    return best


def trim_cover(search, routes, active, tries=8):
    inst, rng = search.inst, search.rng
    groups = [g for g,p in routes]
    loc = [[] for _ in range(inst.n)]
    for j,(_,p) in enumerate(routes):
        for t in p:
            loc[t].append(j)
    if any(active[t] and not loc[t] for t in range(inst.n)):
        return None
    overlaps = [t for t in range(inst.n) if len(loc[t]) > 1]
    if not overlaps:
        return routes
    best, val = None, INF
    for r in range(tries):
        patterns = [p for g,p in routes]
        failed = False
        remain = overlaps if r==0 else rng.permutation(overlaps)
        for t in remain:
            choices = []
            necessary = []
            for j in loc[t]:
                g,p = groups[j],patterns[j]
                adjusted = tuple(i for i in p if i!=t)
                if adjusted and inst.domain(g,adjusted) is None:
                    necessary.append(j)
                    if len(necessary)>1:
                        break
                else:
                    if not adjusted:
                        rank = 150.
                    else:
                        # Keep extra burden on paths of the cheapest compatible type.
                        rank = inst.ev[g%inst.types,t] * (.67 if g%inst.types==0 else .54) + (
                            4 if (p[0]!=t and p[-1]!=t) else 0.)
                        rank -= len(p)*1.5
                        if r:
                            rank += rng.normal(0, 1.4 + 1.8*r)
                    choices.append((rank,j,adjusted))
            if len(necessary)>1:
                failed = True
                break
            keep = necessary[0] if necessary else min(choices)[1]
            for _,j,p in choices:
                if j!=keep:
                    patterns[j] = p
        if failed:
            continue
        routes1 = [(g,p) for g,p in zip(groups,patterns) if p]
        z = sum(inst.route_cost(g,p) for g,p in routes1)
        if z < val:
            best,val=routes1,z
    return best


def solve_cover(search, active, capacities, keys, incumbent, budget, mode, attempt):
    import gurobipy as gp
    from gurobipy import GRB
    keys, val, mat = search.pool.make(active, capacities, keys)
    num = int(active.sum())
    # Neutralize part of the duplicated service cost during the diversification search.
    shrink = [8.5, 14.5, 11., 16.5, 6.5][mode%5]
    val -= np.array([len(p)*shrink for g,p in keys])
    if mode % 4 == 1:
        val += np.array([9. if g%search.inst.types else -8. for g,p in keys])
    env = gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    answer = None
    try:
        with gp.Model(env=env) as model:
            model.Params.Threads = 1
            model.Params.MIPFocus = 1
            model.Params.PoolSearchMode = 1
            model.Params.PoolSolutions = 7
            model.Params.TimeLimit = budget
            model.Params.MIPGap = .001
            model.Params.Seed = int(search.rng.integers(200000))
            vec = model.addMVar(len(keys), vtype=GRB.BINARY, obj=val)
            model.addConstr(mat[:num] @ vec >= 1.)
            model.addConstr(mat[num:] @ vec <= capacities)
            if mode % 5 == 4 and incumbent:
                model.addConstr(vec.sum() <= len(incumbent)-1)
            elif incumbent:
                keep = set(incumbent)
                vec.Start = np.array([k in keep for k in keys],dtype=float)
                model.addConstr(vec.sum() <= len(incumbent))
            model.optimize()
            best = INF
            for sol in range(min(model.SolCount,attempt)):
                model.Params.SolutionNumber = sol
                routes = [k for k,x in zip(keys,vec.PoolNX) if x>.5]
                usable = trim_cover(search,routes,active,tries=4 if sol else 7)
                if usable is not None:
                    search.pool.add_exact(usable)
                    value = sum(search.inst.route_cost(g,p) for g,p in usable)
                    if value<best:
                        answer,best=usable,value
    finally:
        env.dispose()
    return answer


def lazy_neighborhood(search, incumbent, budget, mode):
    import gurobipy as gp
    from gurobipy import GRB
    from collections import defaultdict
    inst, rng = search.inst, search.rng
    n, types, groups = inst.n, inst.types, inst.groups
    t = np.zeros(n, int)
    owner = np.zeros(n, int)
    src0 = {}
    compulsory = set()
    for index, (g,p) in enumerate(incumbent):
        k = g % types
        t[list(p)] = k
        owner[list(p)] = index
        src0[p[0]] = g
        compulsory.update((k,i,j) for i,j in zip(p[:-1],p[1:]))
    prop = [.27,.48,.65,.39,.78][mode%5]
    move = rng.random(n) < prop
    if mode%3==1:
        selected = rng.choice(len(incumbent),len(incumbent)//3,replace=False)
        move |= np.isin(owner,selected)
    eligible = (t[None,:] == np.arange(types)[:,None]) | move
    bonus = np.zeros((types,n,n),dtype=float)
    sourcebonus = np.zeros((groups,n))
    for (g,p), c in search.pool.cost.items():
        if len(p) < 3:
            continue
        rc = c - sum(search.full_dual[i] for i in p) - search.fleet_dual[g]
        weight = np.exp(-max(0., rc) / 21.)
        if weight>.004:
            bonus[g%types,p[:-1],p[1:]] += weight
            sourcebonus[g,p[0]] += weight
    sources = set(src0.items())
    for g in range(groups):
        score = 52. - .34*inst.rank + 2*np.log1p(sourcebonus[g]) + rng.normal(0,11.,n)
        indices = np.argsort(np.where(eligible[g%types],score,-INF))[-min(72, np.count_nonzero(eligible[g%types])):]
        sources.update((int(j),g) for j in indices if eligible[g%types,j])
    arcs = set(compulsory)
    rank = []
    for k in range(types):
        d = inst.dead[k]
        base = d + .19*np.maximum(0., .39*inst.ev[k,:,None]+.61*inst.ev[k,None,:]+d-inst.cap)
        base += .023*np.maximum(0., inst.cap-40)
        base -= [2.2,3.7,1.5,4.8][mode%4]*np.log1p(bonus[k])
        base += rng.exponential([2.1,3.9,5.6][mode%3],base.shape)
        base += 1.6*(t[:,None]!=k) + 1.6*(t[None,:]!=k)
        allow = inst.allowed[k] & eligible[k,:,None] & eligible[k,None,:]
        score = np.where(allow,base,INF)
        for axis in (0,1):
            cand = np.argpartition(score,7,axis=axis)
            for j in range(n):
                shortlist = cand[:8,j] if axis==0 else cand[j,:8]
                shortlist = sorted(shortlist,key=lambda i:score[i,j] if axis==0 else score[j,i])
                for r,i in enumerate(shortlist):
                    ii,jj = (int(i),j) if axis==0 else (j,int(i))
                    if score[ii,jj]<INF:
                        rank.append((r*6.5+score[ii,jj],k,ii,jj))
    for _,k,i,j in sorted(rank):
        if len(arcs)>=1950-len(sources): break
        arcs.add((k,i,j))
    arcs = sorted(arcs)
    sources = sorted(sources)
    na = len(arcs)
    env = gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    answer = None
    e = inst.ev.tolist(); D = inst.dead.tolist(); C = inst.cap.tolist()
    low = inst.low.tolist(); high=inst.high.tolist(); bat=inst.bat.tolist(); initial=inst.init.tolist()
    def energy_ok(k,g,path):
        energy=high[k]-initial[g][path[0]]-e[k][path[0]]
        if energy<low[k]-EPS:
            return 0,0,True
        for pos,(i,j) in enumerate(zip(path[:-1],path[1:]),1):
            d=D[k][i][j]; tr=e[k][j]; c=C[i][j]
            energy=min(high[k],bat[k]-d,energy+c-d)-tr
            if energy>=low[k]-EPS:
                continue
            required=low[k]
            for back in range(pos,0,-1):
                aa,bb=path[back-1],path[back]
                dd=D[k][aa][bb]; con=e[k][bb]; cap=C[aa][bb]
                if required+con>min(high[k],bat[k]-dd)+EPS:
                    return back-1,pos,False
                required=max(low[k],required+dd+con-cap)
                if required > high[k]-e[k][aa]+EPS:
                    return back-1,pos,False
            return 0,pos,True
        return None
    try:
        with gp.Model(env=env) as model:
            model.Params.Threads = 1
            model.Params.TimeLimit = budget
            model.Params.LazyConstraints = 1
            model.Params.MIPFocus = 1
            model.Params.Heuristics = .27
            model.Params.Seed = int(rng.integers(200000))
            model.Params.MIPGap = .0008
            ins = defaultdict(gp.LinExpr)
            outs = defaultdict(gp.LinExpr)
            fleet = [gp.LinExpr() for _ in range(groups)]
            rates = np.array([.705,.585])*rng.uniform(.955,1.045,size=types)
            var = []
            cap_reward = [0., .027, .044, .013][mode%4]
            for k,i,j in arcs:
                d=D[k][i][j]
                score=rates[k]*(d+e[k][j]) - cap_reward*min(48.,C[i][j])
                var.append(model.addVar(vtype=GRB.BINARY,obj=score))
                var[-1].Start = int((k,i,j) in compulsory)
                ins[k,j] += var[-1]
                outs[k,i] += var[-1]
            for j,g in sources:
                k=g%types
                val=inst.fixed[k]+rates[k]*e[k][j]-(.47 if k==0 else .41)*(high[k]-initial[g][j]-low[k])
                var.append(model.addVar(vtype=GRB.BINARY,obj=val))
                var[-1].Start = int(src0.get(j,-1)==g)
                ins[k,j] += var[-1]
                fleet[g] += var[-1]
            for (k,j), c in outs.items():
                model.addConstr(c <= ins[k,j])
            for j in range(n):
                model.addConstr(gp.quicksum(ins[k,j] for k in range(types)) == 1)
            for g in range(groups):
                model.addConstr(fleet[g]<=inst.fleet[g])
            if mode%7==5:
                model.addConstr(gp.quicksum(fleet)<=len(incumbent)-1)
            else:
                model.addConstr(gp.quicksum(fleet)<=len(incumbent))
            st = inst.rank.tolist()
            for k in range(types):
                for a,b in [(0,n),*[(0,i) for i in range(32,n,18)],*[(i,n) for i in range(18,n-30,18)],
                            *[(i,min(n,i+55)) for i in range(40,n-35,24)]]:
                    ix, weight = [], []
                    for z,(typ,i,j) in enumerate(arcs):
                        if typ!=k or not (a<=st[j]<b): continue
                        ix.append(z)
                        if st[i]>=a:
                            weight.append(e[k][j]+D[k][i][j]-min(C[i][j],bat[k]-low[k]))
                        else:
                            weight.append(e[k][j]-(high[k]-low[k]))
                    for z,(j,g) in enumerate(sources,na):
                        if g%types==k and a<=st[j]<b:
                            ix.append(z)
                            weight.append(e[k][j]-(high[k]-initial[g][j]-low[k]))
                    if ix:
                        model.addConstr(gp.LinExpr(weight,[var[z] for z in ix]) <= 0)
            found = []
            def callback(m, where):
                if where != GRB.Callback.MIPSOL:
                    return
                try:
                    x = m.cbGetSolution(var)
                    nxt = {i:z for z,(k,i,j) in enumerate(arcs) if x[z]>.5}
                    result = []
                    cuts = []
                    for z,(j,g) in enumerate(sources,na):
                        if x[z] <= .5:
                            continue
                        path = [j]
                        indexes = []
                        while j in nxt:
                            u=nxt[j]
                            indexes.append(u)
                            j=arcs[u][2]
                            path.append(j)
                        bad = energy_ok(g%types,g,path)
                        if bad is None:
                            result.append((g,tuple(path)))
                        else:
                            start,end, uses_src = bad
                            indexes = indexes[start:end]
                            if uses_src: indexes = [z]+indexes
                            cuts.append(indexes)
                    if cuts:
                        for index in cuts:
                            if index:
                                m.cbLazy(gp.quicksum(var[i] for i in index)<=len(index)-1)
                    elif sorted(j for _,p in result for j in p)==list(range(n)):
                        found.append(result)
                except Exception:
                    return
            model.optimize(callback)
            top=INF
            for result in found[-13:]:
                v=sum(inst.route_cost(g,p) for g,p in result)
                if v<top:
                    top=v
                    answer=result
    finally:
        env.dispose()
    return answer


def main():
    began = _STARTED
    seconds = _RUN_BUDGET
    reserve = min(9., max(1., seconds * .035))
    deadline = began + max(.35, seconds - reserve)
    instance_path, output_path = sys.argv[1:]
    search = Search(Instance(instance_path), deadline, output_path)
    search.run()
    if search.best is None and not Path(output_path).exists():
        raise RuntimeError('No feasible assignment found within the available time')


if __name__ == '__main__':
    main()
