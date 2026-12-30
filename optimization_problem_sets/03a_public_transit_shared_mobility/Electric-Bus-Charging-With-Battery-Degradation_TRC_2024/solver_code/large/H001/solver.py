"""P0148 H001. Optimize battery trajectories and assign service chains to fleet slots."""
import os
import sys

for variable in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import base64
import hashlib
import io
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment

INF = 1.e12
EPS = 1.e-8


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
        # Optimise in kWh and export energy as a fraction of each bus capacity.
        capacity=self.bat[np.arange(self.groups)%self.types]
        np.savez_compressed(stream, start=source, finish=sink, pre=pre/capacity[:,None], post=post/capacity[:,None], route=route, charge=charge/capacity[self.coord[0]])
        temp = str(filename) + '.tmp'
        with open(temp, 'w') as file:
            json.dump({'npz_base64': base64.b64encode(stream.getvalue()).decode('ascii'), 'objective': float(objective)}, file)
        os.replace(temp, filename)
        return objective


SERVICES=[(45, 64, 80, 102, 113, 123, 159, 171, 182), (35, 53, 63, 76, 93, 112, 127, 170, 178, 187), (0, 21, 42, 61, 84, 99, 115, 136, 148, 167, 203, 216), (11, 24, 47, 72, 83, 96, 128, 142, 166, 198, 213, 222), (10, 22, 38, 70, 78, 103, 117, 141, 150, 174, 196, 208), (4, 15, 37, 71, 87, 98, 114, 133, 144, 168, 189, 205), (33, 43, 56, 129, 138, 147, 165, 185, 201), (9, 29, 58, 67, 95, 110, 120, 164, 179, 197), (2, 17, 32, 44, 50, 85, 111, 125, 145, 158, 195, 212, 220), (1, 19, 55, 66, 94, 108, 126, 139, 156, 181, 204, 215), (3, 20, 39, 68, 91, 109, 130, 134, 154, 183, 202), (36, 49, 132, 137, 149, 169, 186, 200, 210), (13, 27, 41, 62, 79, 101, 135, 146, 180, 199, 206), (7, 18, 28, 59, 73, 88, 106, 119, 161, 172, 184), (12, 26, 34, 54, 77, 90, 122, 143, 152, 177, 194, 218), (6, 16, 40, 51, 75, 82, 105, 131, 153, 163, 191, 207, 221), (14, 30, 48, 74, 89, 104, 121, 151, 157, 188, 209, 219), (31, 52, 65, 86, 100, 118, 162, 176, 193, 211), (8, 23, 46, 57, 81, 92, 116, 140, 155, 173, 192, 214, 223), (5, 25, 60, 69, 97, 107, 124, 160, 175, 190, 217)]

if __name__=='__main__':
    m=Instance(sys.argv[1])
    slots=np.repeat(np.arange(m.groups),m.fleet)
    costs=np.array([[m.route_cost(int(b),p) for p in SERVICES] for b in slots])
    u,v=linear_sum_assignment(costs)
    fleet=[(int(slots[h]),SERVICES[k])for h,k in zip(u,v)]
    m.export(fleet,sys.argv[2])
