import os
import time

START = time.monotonic()
for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[name] = '2'

import hashlib
import json
import math
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import numpy as np
try:
    from highspy import Highs, HighsVarType
except ImportError:
    from scipy.optimize._highspy._core import _Highs as Highs, HighsVarType

EPS = 1e-8
INF = 1.e30
I32 = np.int32


def integer_floor(value):
    return math.floor(value + EPS)


def integer_ceil(value):
    return math.ceil(value - EPS)


class Model:
    def __init__(self, threads=2):
        self.h = Highs()
        for key, val in [('output_flag', False), ('threads', threads), ('random_seed', 83),
                         ('primal_feasibility_tolerance', 1.e-8), ('mip_feasibility_tolerance', 1.e-8)]:
            self.h.setOptionValue(key, val)
        self.size = 0
        self.rows = 0

    def add_rows(self, lower, upper):
        count = len(lower)
        self.h.addRows(count, np.asarray(lower, dtype=float), np.asarray(upper, dtype=float), 0,
                       np.zeros(count + 1, dtype=I32), np.empty(0, dtype=I32), np.empty(0))
        self.rows += count

    def add_cols(self, cols, integer=False, upper=None):
        if not cols:
            return
        counts = [0]
        costs, indices, values = [], [], []
        for cost, terms in cols:
            costs.append(cost)
            for row, val in terms:
                indices.append(row)
                values.append(val)
            counts.append(len(indices))
        count = len(cols)
        self.h.addCols(count, np.array(costs, dtype=float), np.zeros(count),
                       np.full(count, INF) if upper is None else np.array(upper, dtype=float),
                       len(indices), np.array(counts, dtype=I32), np.array(indices, dtype=I32),
                       np.array(values, dtype=float))
        if integer:
            self.h.changeColsIntegrality(count, np.arange(self.size, self.size + count, dtype=I32),
                                         np.full(count, int(HighsVarType.kInteger), dtype=np.uint8))
        self.size += count

    def solve(self, duration, warm=None, gap=0.):
        self.h.setOptionValue('time_limit', self.h.getRunTime() + max(0.01, duration))
        self.h.setOptionValue('mip_rel_gap', gap)
        if warm:
            self.h.setSolution(len(warm), np.fromiter(warm, dtype=I32), np.array(list(warm.values()), dtype=float))
        self.h.run()
        return self.h.getSolution()


@dataclass(frozen=True)
class Event:
    trip: int
    station: int
    energy: float
    first: float
    last: float


@dataclass
class Route:
    trips: tuple
    kind: int
    start: int
    finish: int
    charge: tuple
    battery: tuple
    cost: float
    events: tuple

    @property
    def signature(self):
        return self.kind, self.start, self.finish, self.trips, self.charge


class Instance:
    def __init__(self, path):
        path = Path(path)
        raw = path.read_bytes()
        self.digest = hashlib.sha256(raw).hexdigest()
        public_dir = path.parent if path.with_name('solution_template.json').exists() else Path('/trial')
        self.template = json.loads((public_dir / 'solution_template.json').read_text())
        (public_dir / 'problem.md').read_text(encoding='utf-8')
        if self.digest != self.template['instance_sha256']:
            raise ValueError('Input differs from the submission template')
        self.data = data = json.loads(raw)['model_data']
        self.trips = sorted(data['T'], key=lambda trip: (data['b'][trip], trip))
        self.station = data['C']
        self.kind = data['K']
        self.hours = data['N']
        self.n = len(self.trips)
        self.nk, self.nc, self.nh = len(self.kind), len(self.station), len(self.hours)
        self.begin = np.array([data['b'][trip] for trip in self.trips])
        self.duration = np.array([data['d'][trip] for trip in self.trips])
        self.end = self.begin + self.duration
        self.capacity = np.array([data['D'][kind] for kind in self.kind])
        self.power = np.array([data['sigma'][kind] for kind in self.kind])
        self.fixed = np.array([data['l'][kind] for kind in self.kind])
        self.rate = np.array([sum(data['h'][kind][str(hour)] for hour in self.hours) for kind in self.kind])
        self.activation = np.array([data['r1'][station] for station in self.station])
        self.plug = np.array([data['r2'][station] for station in self.station])
        self.plug_cap = np.array([data['charger_capacity'][station] for station in self.station])
        self.service = np.array([[data['e_d'][trip][kind] for trip in self.trips] for kind in self.kind])
        self.start_e = np.array([[[data['e_start'][trip][station][kind] for station in self.station] for trip in self.trips] for kind in self.kind])
        self.end_e = np.array([[[data['e_end'][trip][station][kind] for station in self.station] for trip in self.trips] for kind in self.kind])
        self.start_t = np.array([[data['t_start'][trip][station] for station in self.station] for trip in self.trips])
        self.end_t = np.array([[data['t_end'][trip][station] for station in self.station] for trip in self.trips])
        self.lower = self.capacity * data['a_low']
        self.upper = self.capacity * data['a_upp']
        self.depmax = np.minimum(self.upper[:, None, None], self.capacity[:, None, None] - self.start_e)
        self.compat = np.array([[kind in data['K_i'][trip] for trip in self.trips] for kind in self.kind])
        self.handling = data['lambda']
        self.q = np.array([data['q'][str(hour)] for hour in self.hours])
        self.qnext = np.array([data['q_next'][str(hour)] for hour in self.hours])
        self.price = np.array([[data['p'][str(hour)][station] for station in self.station] for hour in self.hours])
        self.horizon = data['horizon_end']
        self.limit = data['D_max']
        self.omega = data['Omega']
        self.out = np.array([[data['start'].get(station) in data['Tprime_i'][trip] for station in self.station] for trip in self.trips])
        self.back = np.array([[data['finish'].get(station) in data['Tf_i'][trip] for station in self.station] for trip in self.trips])
        self.allowed = np.zeros((self.n, self.n), dtype=bool)
        self.dead_t = np.zeros((self.n, self.n))
        self.dead_e = np.zeros((self.nk, self.n, self.n))
        for ii, trip in enumerate(self.trips):
            nxt = set(data['T_i'][trip]).intersection(data['Tf_i'][trip])
            for jj, next_trip in enumerate(self.trips):
                if next_trip in nxt and trip in data['Tprime_i'][next_trip]:
                    self.allowed[ii, jj] = True
                    self.dead_t[ii, jj] = data['u'][trip][next_trip]
                    self.dead_e[:, ii, jj] = [data['e_u'][trip][next_trip][kind] for kind in self.kind]
        self.need = np.empty((self.nk, self.n, self.nc + 1))
        for kk in range(self.nk):
            for cc in range(-1, self.nc):
                consumption = self.service if cc < 0 else self.service + self.end_e[:, :, cc]
                need = consumption.copy()
                need[kk] += self.lower[kk]
                self.need[kk, :, cc] = need.max(axis=0)

    def make_route(self, trips, kind, start, finish, charge, targets=None):
        if not self.out[trips[0], start] or not self.back[trips[-1], finish]:
            return None
        battery = [float(self.depmax[kind, trips[0], start])]
        cost = self.fixed[kind] + self.rate[kind] * (self.start_t[trips[0], start] + self.duration[list(trips)].sum())
        events = []
        for pos, trip in enumerate(trips):
            is_return = pos + 1 == len(trips)
            station = charge[pos]
            if battery[-1] + EPS < self.need[kind, trip, station]:
                return None
            if station < 0:
                nxt = trips[pos + 1]
                battery.append(battery[-1] - self.service[kind, trip] - self.dead_e[kind, trip, nxt])
                cost += self.rate[kind] * self.dead_t[trip, nxt]
                continue
            after = battery[-1] - self.service[kind, trip] - self.end_e[kind, trip, station]
            first = self.end[trip] + self.end_t[trip, station] + self.handling
            if is_return:
                energy = self.upper[kind] - after
                last = self.horizon - energy / self.power[kind]
                connection_time = self.end_t[trip, station]
            else:
                nxt = trips[pos + 1]
                energy = max(0., targets[pos + 1] + self.start_e[kind, nxt, station] - after)
                battery.append(after + energy - self.start_e[kind, nxt, station])
                last = self.begin[nxt] - self.start_t[nxt, station] - energy / self.power[kind]
                connection_time = self.end_t[trip, station] + self.start_t[nxt, station]
            if energy > self.limit + EPS or after + energy > self.capacity[kind] + EPS or last < first - EPS:
                return None
            events.append(Event(trip, station, float(energy), float(first), float(max(first, last))))
            hour_options = self.options(events[-1], kind)
            if not hour_options:
                return None
            cost += self.omega + min(option[0] for option in hour_options) + self.rate[kind] * connection_time
        return Route(tuple(trips), kind, start, finish, tuple(charge), tuple(battery), float(cost), tuple(events))

    def options(self, event, kind):
        trip, station, energy, first, last = event.trip, event.station, event.energy, event.first, event.last
        speed = self.power[kind]
        hours = np.flatnonzero((self.q <= last + EPS) & (self.qnext >= first - EPS))
        options = []
        for hour in hours:
            start = max(first, self.q[hour])
            if start > last + EPS or start > self.qnext[hour] + EPS:
                continue
            end = start + energy / speed
            endhour = max(hour, int(np.searchsorted(self.q, end - EPS, side='left')) - 1)
            occupied = tuple(range(hour, endhour + 1))
            options.append((float(self.price[hour, station] * energy + self.rate[kind] * (start - first)), int(hour), float(start), occupied))
        return options


class Moves:
    def __init__(self, instance, step):
        self.step = step
        self.inst = instance
        self.levels = []
        self.initial = []
        self.returns = []
        self.moves = []
        self.price = instance.price.min(axis=0)
        self.words = []
        for kk in range(instance.nk):
            num = integer_floor(instance.upper[kk] / step) + 1
            shape = np.arange(num, dtype=I32)
            energy = shape * step
            self.levels.append(energy)
            self.initial.append(np.floor((instance.depmax[kk] + EPS) / step).astype(I32))
            arr = np.full((instance.n, instance.nc, num), INF)
            for cc in range(instance.nc):
                gain = instance.upper[kk] + instance.service[kk, :, None] + instance.end_e[kk, :, cc, None] - energy
                first = instance.end + instance.end_t[:, cc] + instance.handling
                mask = (energy >= instance.need[kk, :, cc, None] - EPS) & (gain <= instance.limit + EPS)
                mask &= (first[:, None] + gain / instance.power[kk] <= instance.horizon + EPS)
                mask &= instance.back[:, cc, None]
                arr[:, cc, :] = np.where(mask, instance.omega + self.price[cc] * gain + instance.rate[kk] * instance.end_t[:, cc, None], INF)
            self.returns.append(arr)
            moves = []
            for ii in range(instance.n):
                js = np.flatnonzero(instance.allowed[ii] & instance.compat[kk])
                gap = instance.begin[js] - instance.end[ii]
                direct = gap >= instance.dead_t[ii, js] - EPS
                dest = js[direct]
                shift = np.ceil((instance.service[kk, ii] + instance.dead_e[kk, ii, dest] - EPS) / step).astype(I32)
                rows = shape + shift[:, None]
                dm = rows < num
                dm &= rows * step >= instance.need[kk, ii, -1] - EPS
                drows = rows.clip(0, num - 1)
                weight = instance.rate[kk] * instance.dead_t[ii, dest]
                charge_moves = []
                for cc in range(instance.nc):
                    travel = instance.end_t[ii, cc] + instance.start_t[js, cc]
                    gg = np.minimum((gap - travel - instance.handling) * instance.power[kk], instance.limit)
                    valid = gg >= -EPS
                    nxt = js[valid]
                    gg = gg[valid]
                    loss = instance.service[kk, ii] + instance.end_e[kk, ii, cc] + instance.start_e[kk, nxt, cc]
                    gainbase = loss[:, None] + energy
                    left = np.maximum(integer_ceil(instance.need[kk, ii, cc] / step), np.ceil((gainbase - gg[:, None] - EPS) / step).astype(I32))
                    right = np.minimum(num - 1, np.floor((gainbase + EPS) / step).astype(I32))
                    ok = (left <= right) & (energy + instance.start_e[kk, nxt, cc, None] <= instance.capacity[kk] + EPS)
                    log = np.floor(np.log2(np.maximum(1, right - left + 1))).astype(I32)
                    block = 2 ** log
                    lower = left.clip(0, num - 1)
                    upper = (right + 1 - block).clip(0, num - 1)
                    extra = instance.omega + self.price[cc] * gainbase + instance.rate[kk] * travel[valid, None]
                    charge_moves.append((nxt, log, lower, upper, np.where(ok, extra, INF)))
                moves.append((dest, drows, dm, weight, charge_moves))
            self.moves.append(moves)

    def price_routes(self, reward, depot_dual, rng, cap, mask=None, charge_fee=None, flavor=0, kinds=None, min_cost=30.):
        inst = self.inst
        active = np.ones(inst.n, dtype=bool) if mask is None else mask
        charge_fee = np.zeros((inst.n, inst.nc)) if charge_fee is None else charge_fee
        proposed = []
        for kk, by_trip in enumerate(self.moves):
            if kinds is not None and kk not in kinds:
                continue
            steps = self.levels[kk]
            nn = len(steps)
            idx = np.arange(nn, dtype=I32)
            net = inst.rate[kk] * inst.duration - reward
            active_k = active & inst.compat[kk]
            ids = np.flatnonzero(active_k)
            for start in range(inst.nc):
                indices = self.initial[kk][:, start]
                score = np.full((inst.n, nn), INF)
                score[ids, indices[ids]] = np.where(inst.out[ids, start], inst.fixed[kk] - depot_dual[start] + inst.rate[kk] * inst.start_t[ids, start] + net[ids], INF)
                prev_trip = np.full(score.shape, -1, dtype=I32)
                prev_soc = np.zeros(score.shape, dtype=I32)
                prev_charge = np.full(score.shape, -1, dtype=I32)
                for ii in ids:
                    dest, rows, dm, weight, charge_moves = by_trip[ii]
                    cur = score[ii]
                    if np.min(cur) > 1.e25:
                        continue
                    keep = active_k[dest]
                    ddest, drows = dest[keep], rows[keep]
                    if len(ddest):
                        val = np.where(dm[keep], cur[drows] + weight[keep, None] + net[ddest, None], INF)
                        match = val < score[ddest] - EPS
                        rowids, colids = np.nonzero(match)
                        dd = ddest[rowids]
                        score[dd, colids] = val[rowids, colids]
                        prev_trip[dd, colids] = ii
                        prev_soc[dd, colids] = drows[rowids, colids]
                        prev_charge[dd, colids] = -1
                    for cc, (dest, logs, left, right, extras) in enumerate(charge_moves):
                        keep = active_k[dest]
                        ddest = dest[keep]
                        if not len(ddest):
                            continue
                        vals = cur - self.price[cc] * steps
                        levels = np.empty((nn.bit_length(), nn), dtype=I32)
                        levels[0] = idx
                        for log in range(1, len(levels)):
                            inc = 2 ** (log - 1)
                            aa, bb = levels[log - 1, :-inc], levels[log - 1, inc:]
                            levels[log, :-inc] = np.where(vals[aa] <= vals[bb], aa, bb)
                            levels[log, -inc:] = levels[log - 1, -inc:]
                        logs_sel = logs[keep]
                        aa, bb = levels[logs_sel, left[keep]], levels[logs_sel, right[keep]]
                        pred = np.where(vals[aa] <= vals[bb], aa, bb)
                        val = vals[pred] + extras[keep] + charge_fee[ii, cc] + net[ddest, None]
                        rowids, colids = np.nonzero(val < score[ddest] - EPS)
                        dd = ddest[rowids]
                        score[dd, colids] = val[rowids, colids]
                        prev_trip[dd, colids] = ii
                        prev_soc[dd, colids] = pred[rowids, colids]
                        prev_charge[dd, colids] = cc
                final = score[:, None, :] + self.returns[kk] + depot_dual[None, :, None] + charge_fee[:, :, None] * 0.35
                if flavor == 0:
                    best = np.argmin(final, axis=2)[:, :, None]
                else:
                    count = 3 if flavor == 1 else 5
                    best = np.argpartition(final, count - 1, axis=2)[:, :, :count]
                minfinal = np.take_along_axis(final, best, axis=2)
                entries = np.argwhere(minfinal < min_cost)
                if len(entries) > cap:
                    vals = minfinal[tuple(entries.T)]
                    entries = entries[np.argpartition(vals, cap - 1)[:cap]]
                for ii, finish, row in entries:
                    soc = best[ii, finish, row]
                    val = final[ii, finish, soc]
                    route, targets, charge = [], [], [int(finish)]
                    trip = ii
                    while trip >= 0:
                        route.append(int(trip))
                        targets.append(steps[soc])
                        pp = prev_trip[trip, soc]
                        if pp >= 0:
                            charge.append(int(prev_charge[trip, soc]))
                            soc = prev_soc[trip, soc]
                        trip = pp
                    route.reverse()
                    charge.reverse()
                    targets.reverse()
                    proposed.append((float(val), kk, start, int(finish), tuple(route), tuple(charge), targets))
        proposed.sort()
        return proposed


class Pool:
    def __init__(self, inst):
        self.inst = inst
        self.routes = []
        self.signatures = {}
        self.master = Model()
        self.master.add_rows([1.] * inst.n + [0.] * (inst.nc - 1), [1.] * inst.n + [0.] * (inst.nc - 1))
        self.activity = []

    def terms(self, route):
        coeffs = [(trip, 1.) for trip in route.trips]
        if route.start != route.finish:
            if route.start + 1 < self.inst.nc:
                coeffs.append((self.inst.n + route.start, 1.))
            if route.finish + 1 < self.inst.nc:
                coeffs.append((self.inst.n + route.finish, -1.))
        return coeffs

    def add(self, routes):
        cols = []
        for route in routes:
            if not route:
                continue
            key = route.signature
            if key in self.signatures:
                continue
            self.signatures[key] = len(self.routes)
            self.routes.append(route)
            self.activity.append(0.)
            cols.append((route.cost, self.terms(route)))
        self.master.add_cols(cols)
        return len(cols)

    def expand(self, proposed, cap):
        new = []
        seen = set()
        for _, kind, start, finish, trips, charge, targets in proposed:
            key = kind, start, finish, trips, charge
            if key in self.signatures or key in seen:
                continue
            seen.add(key)
            route = self.inst.make_route(trips, kind, start, finish, charge, targets)
            if route is not None:
                new.append(route)
                if len(new) >= cap:
                    break
        return self.add(new)

    def relax(self, deadline):
        sol = self.master.solve(min(4., deadline - time.monotonic()))
        if not sol.dual_valid:
            return None
        vals = np.asarray(sol.col_value)
        for index in np.flatnonzero(vals > EPS):
            self.activity[index] += min(1., vals[index])
        duals = np.asarray(sol.row_dual)
        return self.master.h.getObjectiveValue(), duals[:self.inst.n], np.r_[duals[self.inst.n:], 0.], vals

    def select(self, ids, budget, warm=(), costs=None, lim=None):
        model = Model()
        want = [1.] * self.inst.n + [0.] * (self.inst.nc - 1)
        if lim is not None:
            model.add_rows(want + [0.], want + [lim])
        else:
            model.add_rows(want, want)
        cols = []
        id_to_pos = {}
        for pos, idx in enumerate(ids):
            route = self.routes[idx]
            terms = self.terms(route)
            if lim is not None:
                terms.append((len(want), 1.))
            cols.append((route.cost if costs is None else costs[pos], terms))
            id_to_pos[idx] = pos
        model.add_cols(cols, integer=True, upper=np.ones(len(ids)))
        sol = model.solve(budget, warm={id_to_pos[i]: 1. for i in warm if i in id_to_pos})
        if sol.value_valid:
            selected = [ids[i] for i, val in enumerate(sol.col_value) if val > 0.5]
            return selected
        return []


def schedule(inst, routes, budget):
    model = Model()
    events = [(route, event) for route in routes for event in route.events]
    offset = len(events)
    by_station_hour = inst.nc * inst.nh
    model.add_rows([1.] * offset + [-INF] * (by_station_hour + inst.nc), [1.] * offset + [0.] * (by_station_hour + inst.nc))
    cols, index, upper = [], [], []
    for cc in range(inst.nc):
        cols.append((inst.plug[cc], [(offset + cc * inst.nh + hour, -1.) for hour in range(inst.nh)] + [(offset + by_station_hour + cc, 1.)]))
        upper.append(inst.plug_cap[cc])
    for cc in range(inst.nc):
        cols.append((inst.activation[cc], [(offset + by_station_hour + cc, -float(inst.plug_cap[cc]))]))
        upper.append(1.)
    for row, (route, event) in enumerate(events):
        for cost, hour, start, occ in inst.options(event, route.kind):
            terms = [(row, 1.)] + [(offset + event.station * inst.nh + slot, 1.) for slot in occ]
            cols.append((cost, terms))
            index.append((row, hour, start, occ))
            upper.append(1.)
    model.add_cols(cols, integer=True, upper=upper)
    sol = model.solve(budget)
    if not sol.value_valid:
        return None
    plugs = [int(round(val)) for val in sol.col_value[:inst.nc]]
    timing = {}
    for val, (row, hour, start, occ) in zip(sol.col_value[2 * inst.nc:], index):
        if val > .5:
            timing[events[row][1].trip] = (hour, start, occ)
    if len(timing) != len(events):
        return None
    return plugs, timing


def optimize_variants(inst, groups, budget, baseline=None):
    model = Model()
    routes = [(group, route) for group, variants in enumerate(groups) for route in variants]
    group_count = len(groups)
    balance_count = inst.nc - 1
    event_base = group_count + balance_count
    event_count = sum(len(route.events) for _, route in routes)
    capacity_base = event_base + event_count
    open_base = capacity_base + inst.nc * inst.nh
    eq_rows = [1.] * group_count + [0.] * (balance_count + event_count)
    less_count = inst.nc * inst.nh + inst.nc
    model.add_rows(eq_rows + [-INF] * less_count, eq_rows + [0.] * less_count)
    columns, bounds = [], []
    for cc in range(inst.nc):
        terms = [(capacity_base + cc * inst.nh + hour, -1.) for hour in range(inst.nh)] + [(open_base + cc, 1.)]
        columns.append((inst.plug[cc], terms))
        bounds.append(inst.plug_cap[cc])
    for cc in range(inst.nc):
        columns.append((inst.activation[cc], [(open_base + cc, -float(inst.plug_cap[cc]))]))
        bounds.append(1.)
    warm = {}
    if baseline is not None:
        plugs, timing = baseline
        for cc in range(inst.nc):
            warm[cc] = plugs[cc]
            warm[inst.nc + cc] = int(plugs[cc] > 0)
    route_columns = []
    placements = []
    row = event_base
    for group, route in routes:
        charge = [(event, inst.options(event, route.kind)) for event in route.events]
        obj = route.cost - sum(min(option[0] for option in options) for _, options in charge)
        terms = [(group, 1.)] + [(row + pos, -1.) for pos in range(len(charge))]
        if route.start != route.finish:
            if route.start < balance_count:
                terms.append((group_count + route.start, 1.))
            if route.finish < balance_count:
                terms.append((group_count + route.finish, -1.))
        route_idx = len(columns)
        is_current = baseline is not None and route is groups[group][0]
        if is_current:
            warm[route_idx] = 1.
        route_columns.append((route_idx, route))
        columns.append((obj, terms))
        bounds.append(1.)
        for event, options in charge:
            oc = capacity_base + event.station * inst.nh
            for cost, hour, start, occ in options:
                if is_current and timing[event.trip][:2] == (hour, start):
                    warm[len(columns)] = 1.
                placements.append((len(columns), event.trip, hour, start, occ))
                columns.append((cost, [(row, 1.)] + [(oc + slot, 1.) for slot in occ]))
                bounds.append(1.)
            row += 1
    model.add_cols(columns, integer=True, upper=bounds)
    sol = model.solve(budget, warm)
    if not sol.value_valid:
        return None
    chosen = [route for index, route in route_columns if sol.col_value[index] > .5]
    scheduled = {trip: (hour, start, occ) for index, trip, hour, start, occ in placements if sol.col_value[index] > .5}
    if len(chosen) != group_count or len(scheduled) != sum(len(route.events) for route in chosen):
        return None
    return chosen, ([int(round(v)) for v in sol.col_value[:inst.nc]], scheduled)


def polish(inst, routes, budget, prior=None):
    if budget < .15:
        return None
    model = Model()
    position = {}
    ordered = []
    for r, route in enumerate(routes):
        for p, trip in enumerate(route.trips):
            position[trip] = len(ordered)
            ordered.append((r, p, trip))
    count = len(ordered)
    occbase = 5 * count
    openbase = occbase + inst.nh * inst.nc
    returnbase = openbase + inst.nc
    eq = [1.] * count + [0.] * count
    energy_rhs = [0.] * count
    for idx, (r, p, trip) in enumerate(ordered):
        route = routes[r]
        if p == 0:
            energy_rhs[idx] = float(inst.depmax[route.kind, trip, route.start])
    return_rhs = [-float(inst.upper[route.kind]) for route in routes]
    model.add_rows(eq + energy_rhs + [0.] * count + [-INF] * (count + inst.nh * inst.nc + inst.nc) + return_rhs,
                   eq + energy_rhs + [0.] * count + [INF] * count + [0.] * (count + inst.nh * inst.nc + inst.nc) + return_rhs)
    cols, uppers, integ, warm = [], [], [], {}

    def add(cost, terms, bound, integer=False, val=None):
        column = len(cols)
        cols.append((cost, terms))
        uppers.append(bound)
        if integer:
            integ.append(column)
        if val is not None:
            warm[column] = val
        return column

    for cc in range(inst.nc):
        add(inst.plug[cc], [(occbase + cc * inst.nh + hour, -1.) for hour in range(inst.nh)] + [(openbase + cc, 1.)], inst.plug_cap[cc], True, None if prior is None else prior[0][cc])
    for cc in range(inst.nc):
        add(inst.activation[cc], [(openbase + cc, -float(inst.plug_cap[cc]))], 1., True, None if prior is None else float(prior[0][cc] > 0))
    soc_cols = []
    for idx, (r, p, trip) in enumerate(ordered):
        route = routes[r]
        kk = route.kind
        terms = [(count + idx, 1.), (3 * count + idx, 1.), (4 * count + idx, 1.)]
        if p + 1 < len(route.trips):
            terms.append((count + idx + 1, -1.))
        else:
            terms.append((returnbase + r, -1.))
        soc_cols.append(add(0., terms, inst.upper[kk], val=None if prior is None else route.battery[p]))

    options = []
    for idx, (r, p, trip) in enumerate(ordered):
        route = routes[r]
        kk = route.kind
        ret = p + 1 == len(route.trips)
        nxt = None if ret else route.trips[p + 1]
        orig = next((e for e in route.events if e.trip == trip), None)
        base = [(idx, 1.)]
        continuity = count + idx + 1 if not ret else returnbase + r
        if not ret and inst.dead_t[trip, nxt] <= inst.begin[nxt] - inst.end[trip] + EPS:
            opt = add(inst.rate[kk] * inst.dead_t[trip, nxt], base + [(continuity, inst.service[kk, trip] + inst.dead_e[kk, trip, nxt]), (3 * count + idx, -inst.need[kk, trip, -1]), (4 * count + idx, -inst.capacity[kk] - inst.service[kk, trip])], 1., True, None if prior is None else float(orig is None))
            options.append((idx, opt, None, -1, None, None, ()))
        for cc in ([route.finish] if ret else range(inst.nc)):
            after_service = inst.service[kk, trip] + inst.end_e[kk, trip, cc]
            travel = inst.end_t[trip, cc] + (0. if ret else inst.start_t[nxt, cc])
            loss = after_service + (0. if ret else inst.start_e[kk, nxt, cc])
            first = inst.end[trip] + inst.end_t[trip, cc] + inst.handling
            deadline = inst.horizon if ret else inst.begin[nxt] - inst.start_t[nxt, cc]
            power = inst.power[kk]
            if first > deadline + EPS:
                continue
            station_row = occbase + cc * inst.nh
            for hh in np.flatnonzero((inst.q <= deadline + EPS) & (inst.qnext >= first - EPS)):
                begin = max(first, inst.q[hh])
                max_total = min(inst.limit, (deadline - begin) * power, inst.capacity[kk] - inst.need[kk, trip, cc] + after_service)
                if max_total < -EPS:
                    continue
                typical = inst.rate[kk] * (travel + (0. if ret else begin - first))
                earliest = -1.
                for last in range(hh, inst.nh):
                    cap = min(max_total, (inst.qnext[last] - begin) * power)
                    if cap <= earliest + EPS:
                        continue
                    earliest = cap
                    occ = tuple(range(hh, last + 1))
                    warm_on = prior is not None and orig is not None and cc == orig.station and prior[1][trip][0] == hh and prior[1][trip][2][-1] == last
                    terms = base + [(continuity, loss), (3 * count + idx, -inst.need[kk, trip, cc]), (4 * count + idx, -inst.capacity[kk] - after_service)]
                    terms += [(station_row + h, 1.) for h in occ]
                    opt = add(inst.omega + typical, terms, 1., True, None if prior is None else float(warm_on))
                    energy = add(inst.price[hh, cc], [(continuity, -1.), (4 * count + idx, 1.)], max(0., cap), val=None if prior is None else orig.energy if warm_on else 0.)
                    options.append((idx, opt, energy, cc, int(hh), float(begin), occ))
                    if cap >= max_total - EPS:
                        break
    model.add_cols(cols, upper=uppers)
    model.h.changeColsIntegrality(len(integ), np.array(integ, dtype=I32), np.full(len(integ), int(HighsVarType.kInteger), dtype=np.uint8))
    charged = [option for option in options if option[2] is not None]
    link_base = model.rows
    count_link = len(charged)
    col_index = np.empty(2 * count_link, dtype=I32)
    vals = np.empty(2 * count_link)
    for row, (_, opt, energy, _, _, _, _) in enumerate(charged):
        col_index[2 * row:2 * row + 2] = opt, energy
        vals[2 * row:2 * row + 2] = -uppers[energy], 1.
    model.h.addRows(count_link, np.full(count_link, -INF), np.zeros(count_link), 2 * count_link,
                    2 * np.arange(count_link + 1, dtype=I32), col_index, vals)
    sol = model.solve(budget, warm=warm)
    if not sol.value_valid:
        return None
    values = sol.col_value
    sets = [[] for _ in routes]
    choices = [None] * len(ordered)
    timing = {}
    for idx, opt, energy, cc, hh, begin, occ in options:
        if values[opt] < .5:
            continue
        choices[idx] = cc
        if cc < 0:
            continue
        r, p, trip = ordered[idx]
        route = routes[r]
        ret = p + 1 == len(route.trips)
        first = inst.end[trip] + inst.end_t[trip, cc] + inst.handling
        gain = max(0., values[energy])
        last = (inst.horizon if ret else inst.begin[route.trips[p + 1]] - inst.start_t[route.trips[p + 1], cc]) - gain / inst.power[route.kind]
        sets[r].append(Event(trip, cc, gain, float(first), float(max(begin, last))))
        timing[trip] = (hh, begin, occ)
    if any(cc is None for cc in choices):
        return None
    result = []
    idx = 0
    for route, events in zip(routes, sets):
        length = len(route.trips)
        cost = inst.fixed[route.kind] + inst.rate[route.kind] * (inst.start_t[route.trips[0], route.start] + inst.duration[list(route.trips)].sum())
        cost += sum(inst.omega + min(opt[0] for opt in inst.options(event, route.kind)) for event in events)
        for pp, trip in enumerate(route.trips):
            cc = choices[idx + pp]
            if pp + 1 == len(route.trips):
                cost += inst.rate[route.kind] * inst.end_t[trip, cc]
            elif cc < 0:
                cost += inst.rate[route.kind] * inst.dead_t[trip, route.trips[pp + 1]]
            else:
                cost += inst.rate[route.kind] * (inst.end_t[trip, cc] + inst.start_t[route.trips[pp + 1], cc])
        result.append(Route(route.trips, route.kind, route.start, route.finish, tuple(choices[idx:idx + length]), tuple(values[s] for s in soc_cols[idx:idx + length]), float(cost), tuple(events)))
        idx += length
    return result, ([int(round(val)) for val in values[:inst.nc]], timing)


def export(inst, routes, schedule_data, output):
    plugs, timing = schedule_data
    data = inst.data
    trips, stations, kinds = inst.trips, inst.station, inst.kind
    decisions = {'notation': 'Sparse original variables, keyed by their bracketed indices. Omitted entries are zero. Trips use the supplied identifiers, and hours use the supplied 1-based numbers. Time is in minutes, energy in kWh, and cost in EUR.'}
    for var in ('X', 'Y', 'Z', 'A', 'V', 'T', 'tau', 'G', 'W', 'B'):
        decisions[var] = {}

    def setvar(name, amount, *coords):
        if amount:
            decisions[name][name + '[' + ','.join(map(str, coords)) + ']'] = float(amount) if isinstance(amount, np.floating) else amount

    obj = 0.
    for cc, station in enumerate(stations):
        setvar('Z', int(plugs[cc] > 0), station)
        setvar('A', plugs[cc], station)
        obj += inst.activation[cc] * (plugs[cc] > 0) + inst.plug[cc] * plugs[cc]
    for route in routes:
        kk = route.kind
        kind = kinds[kk]
        start = data['start'][stations[route.start]]
        finish = data['finish'][stations[route.finish]]
        early = route.trips[0]
        setvar('X', 1, start, trips[early], kind)
        obj += inst.fixed[kk] + inst.rate[kk] * inst.start_t[early, route.start]
        events = {event.trip: event for event in route.events}
        for pos, (trip, battery) in enumerate(zip(route.trips, route.battery)):
            is_return = pos + 1 == len(route.trips)
            nxt = None if is_return else route.trips[pos + 1]
            next_trip = finish if is_return else trips[nxt]
            setvar('B', battery, trips[trip])
            setvar('X', 1, trips[trip], next_trip, kind)
            obj += inst.rate[kk] * inst.duration[trip]
            if trip in events:
                event = events[trip]
                cc = event.station
                station = stations[cc]
                hour, start, occ = timing[trip]
                waiting = max(0., start - event.first)
                setvar('Y', 1, trips[trip], station)
                setvar('W', 1, trips[trip], inst.hours[hour], station)
                setvar('tau', waiting, trips[trip], station)
                setvar('G', event.energy, trips[trip], inst.hours[hour], station)
                obj += inst.omega + inst.price[hour, cc] * event.energy
                for slot in occ:
                    setvar('V', 1, trips[trip], inst.hours[slot], station)
                if is_return:
                    obj += inst.rate[kk] * inst.end_t[trip, cc]
                else:
                    conn = waiting + inst.end_t[trip, cc] + inst.start_t[nxt, cc]
                    setvar('T', conn, trips[trip], next_trip, kind)
                    obj += inst.rate[kk] * conn
            else:
                conn = inst.dead_t[trip, nxt]
                setvar('T', conn, trips[trip], next_trip, kind)
                obj += inst.rate[kk] * conn
    result = {key: val for key, val in inst.template.items() if key not in ('instructions', 'template', 'decisions')}
    result['decisions'] = decisions
    result['objective'] = float(obj)
    path = Path(output)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(result, ensure_ascii=False, separators=(',', ':'), allow_nan=False) + '\n')
    os.replace(temp, path)
    return obj


def log(*parts):
    print(f'{time.monotonic() - START:.2f}', *parts, flush=True)


def solve(input_path, output_path, seconds):
    deadline = START + max(1., seconds) - min(10., max(1., seconds * .03))
    remaining = lambda: deadline - time.monotonic()
    inst = Instance(input_path)
    pool = Pool(inst)
    pool.add(inst.make_route((ii,), kk, cc, cc, (cc,)) for ii in range(inst.n) for kk in range(inst.nk) for cc in range(inst.nc) if inst.compat[kk, ii])
    best_cost, incumbent = INF, []
    reference = None
    seen = set()

    def save(ids, budget):
        nonlocal best_cost, incumbent, reference
        if not ids:
            return False
        key = tuple(sorted(ids))
        if key in seen:
            return False
        routes = [pool.routes[i] for i in ids]
        if sum(route.cost for route in routes) + min(inst.plug + inst.activation) >= best_cost - EPS:
            return False
        if Counter(trip for route in routes for trip in route.trips) != Counter(range(inst.n)):
            return False
        if Counter(route.start for route in routes) != Counter(route.finish for route in routes):
            return False
        timed = schedule(inst, routes, max(.15, min(remaining(), budget)))
        if timed is None:
            return False
        seen.add(key)
        obj = sum(route.cost for route in routes) + np.dot(inst.plug, timed[0]) + np.dot(inst.activation, np.asarray(timed[0]) > 0)
        for route in routes:
            for event in route.events:
                hh, start, _ = timed[1][event.trip]
                obj += inst.price[hh, event.station] * event.energy + inst.rate[route.kind] * (start - event.first) - min(opt[0] for opt in inst.options(event, route.kind))
        if obj < best_cost - EPS:
            value = export(inst, routes, timed, output_path)
            best_cost, incumbent = value, list(ids)
            reference = (routes, timed)
            log('incumbent', round(value, 6), 'fleet', len(ids), 'plugs', timed[0], 'classes', dict(Counter(inst.kind[route.kind] for route in routes)))
            return True
        return False

    def accept_refinement(result, label):
        nonlocal best_cost, incumbent, reference
        if result is None:
            return False
        routes, timed = result
        obj = sum(route.cost for route in routes) + np.dot(inst.plug, timed[0]) + np.dot(inst.activation, np.asarray(timed[0]) > 0)
        for route in routes:
            for event in route.events:
                hh, start, _ = timed[1][event.trip]
                obj += inst.price[hh, event.station] * event.energy + inst.rate[route.kind] * (start - event.first) - min(opt[0] for opt in inst.options(event, route.kind))
        if obj < best_cost - EPS:
            best_cost = export(inst, routes, timed, output_path)
            pool.add(routes)
            incumbent = [pool.signatures[route.signature] for route in routes]
            reference = routes, timed
            log(label, round(best_cost, 6), 'fleet', len(routes), 'plugs', timed[0], 'classes', dict(Counter(inst.kind[route.kind] for route in routes)))
            return True
        return False

    def revise_groups(budget, trial=0):
        if reference is None or len(reference[0]) > 15 or remaining() < 4.:
            return
        base, timed = reference
        groups = [[route] for route in base]
        for group, original in zip(groups, base):
            keys = {original.signature}
            for kk in range(inst.nk):
                for dd in range(inst.nc):
                    for ff in range(inst.nc):
                        for scheme in range(3):
                            fee = np.zeros((inst.n, inst.nc))
                            if scheme:
                                fee[:, scheme - 1] = rng.uniform(1.5, 6.)
                                fee += rng.uniform(0., 1., fee.shape)
                            route = fixed_variants(inst, original.trips, kk, dd, ff, fee)
                            if route is not None and route.signature not in keys:
                                keys.add(route.signature)
                                group.append(route)
        accept_refinement(optimize_variants(inst, groups, min(remaining() - 1., budget), timed), 'route variants')

    def refine(budget):
        nonlocal best_cost, incumbent, reference
        if reference is None or len(reference[0]) > 23 or remaining() < 2.:
            return
        initial_routes, initial_timing = reference
        result = polish(inst, initial_routes, min(budget, remaining() - 1.5), initial_timing)
        accept_refinement(result, 'charging refinement')

    def fallback():
        model = Model()
        model.add_rows([1.] * inst.n + [-INF] * (inst.nc * inst.nh), [1.] * inst.n + [0.] * (inst.nc * inst.nh))
        cols, index = [], []
        for ii, route in enumerate(pool.routes):
            if len(route.trips) != 1 or route.start != route.finish:
                continue
            event = route.events[0]
            for cost, hh, begin, occ in inst.options(event, route.kind):
                cols.append((route.cost, [(route.trips[0], 1.)] + [(inst.n + route.finish * inst.nh + hour, 1.) for hour in occ]))
                index.append((ii, hh, begin, occ))
        model.add_cols(cols, integer=True, upper=np.ones(len(cols)))
        for cc, cap in enumerate(inst.plug_cap):
            for hh in range(inst.nh):
                model.h.changeRowBounds(inst.n + cc * inst.nh + hh, -INF, float(cap))
        sol = model.solve(max(.25, min(3., remaining() * .2)), gap=.02)
        if sol.value_valid:
            ids, timing = [], {}
            use = np.zeros((inst.nc, inst.nh), dtype=I32)
            for val, (idx, hh, begin, occ) in zip(sol.col_value, index):
                if val > .5:
                    route = pool.routes[idx]
                    ids.append(idx)
                    timing[route.trips[0]] = (hh, begin, occ)
                    use[route.finish, list(occ)] += 1
            if len(ids) == inst.n:
                value = export(inst, [pool.routes[i] for i in ids], (use.max(axis=1).tolist(), timing), output_path)
                log('fallback', round(value, 6))
                return value, ids
        return INF, []

    best_cost, incumbent = fallback()
    if remaining() < 1.:
        return
    moves = Moves(inst, 3.)
    rng = np.random.default_rng(124)
    populate_greedy(inst, pool, rng, seconds, remaining, save, lambda: (best_cost, incumbent))
    if remaining() > 7.:
        run_beam(inst, pool, rng, remaining, seconds, save, lambda: (best_cost, incumbent), revise_groups)
    revise_groups(min(10., seconds * .065))
    refine(min(15., seconds * .065))
    smooth = None
    lookup = None
    look_depot = None
    lpval = INF
    update = 0
    limit = min(deadline - 3., START + max(18., seconds * .34))
    while time.monotonic() < limit:
        relax = pool.relax(deadline)
        if relax is None:
            break
        lpval, dual, depot, vals = relax
        if smooth is None:
            smooth, depot_smooth = dual, depot
        else:
            smooth, depot_smooth = 0.37 * smooth + 0.63 * dual, 0.37 * depot_smooth + 0.63 * depot
        if update % 11 == 10:
            used, dused = dual, depot
        else:
            used, dused = smooth, depot_smooth
        if update > 12 and update % 4 == 3:
            used = used + rng.normal(0., 4.5, inst.n)
        proposed = moves.price_routes(used, dused, rng, 115, flavor=update % 3 == 2, min_cost=65.)
        added = pool.expand(proposed, 460)
        update += 1
        lookup, look_depot = dual, depot
        if update in (10, 22) or update % 35 == 0:
            log('pool', len(pool.routes), 'LP', round(lpval, 4), 'added', added)
            if remaining() > 3.:
                order = rank_columns(pool, dual, depot, vals, rng, 0.)
                chosen = sorted(set(order[:6000]).union(incumbent))
                ids = pool.select(chosen, min(remaining() * .25, 9. if update < 16 else 19.), incumbent)
                save(ids, 4.)
        if (added < 8 and update > 15) or len(pool.routes) > 24000 or update >= 90:
            break
    if remaining() < 1.:
        return
    if lookup is None:
        rel = pool.relax(deadline)
        if rel is None:
            return
        lpval, lookup, look_depot, vals = rel
    fine = Moves(inst, 1.5) if remaining() > 20. else moves
    search(inst, pool, moves, fine, lookup, look_depot, vals, rng, remaining, save, lambda: (best_cost, incumbent), refine, revise_groups)


def construct(inst, rng, weights, trial):
    gap, direct, detour, maxgain, limits, socmin = weights
    assigned = []
    ends = np.zeros(inst.n, dtype=I32)
    kinds = np.zeros(inst.n, dtype=I32)
    depots = np.zeros(inst.n, dtype=I32)
    soc = np.zeros(inst.n)
    noise = rng.uniform(.3, 10.)
    idle = rng.uniform(-.035, .17)
    energyw = rng.uniform(.015, .29)
    deadw = rng.uniform(.05, .7)
    chargingw = rng.uniform(0., 10.)
    wish = (trial % 5 > 1)
    depot = int(trial % 9 in (7, 8))
    spare = np.arange(inst.n)
    for j in range(inst.n):
        nn = len(assigned)
        selected = -1
        if nn:
            refs, kk, dd, load = ends[:nn], kinds[:nn], depots[:nn], soc[:nn]
            g = gap[refs, j]
            new_soc = np.minimum(inst.capacity[kk, None], load[:, None] + maxgain[kk, refs, j] - inst.service[kk, refs, None] - inst.end_e[kk, refs]) - inst.start_e[kk, j]
            plain = load - direct[kk, refs, j]
            ok = (new_soc >= socmin[kk, j, dd, None] - EPS) & (load[:, None] >= inst.need[kk, refs, :inst.nc] - EPS) & (maxgain[kk, refs, j] >= 0) & inst.allowed[refs, j, None]
            okplain = (plain >= socmin[kk, j, dd] - EPS) & (load >= inst.need[kk, refs, -1] - EPS) & (g >= inst.dead_t[refs, j]) & inst.allowed[refs, j]
            mx = np.maximum(np.where(okplain, plain, -INF), np.where(ok, new_soc, -INF).max(axis=1))
            if mx.max() > -1.e25:
                disutility = np.minimum(np.where(okplain, direct[kk, refs, j], INF), np.where(ok, detour[kk, refs, j] + chargingw, INF).min(axis=1))
                val = np.where(mx > -1.e25, deadw * disutility - energyw * mx + idle * g + rng.uniform(0., noise, nn), INF)
                selected = int(np.argmin(val))
                soc[selected] = mx[selected]
                ends[selected] = j
                assigned[selected].append(j)
        if selected < 0:
            chosen = int(wish)
            if trial % 5 == 4:
                chosen = int(rng.random() < .7)
            if not inst.compat[chosen, j]:
                chosen = 1 - chosen
            ends[nn], kinds[nn], depots[nn] = j, chosen, depot
            soc[nn] = inst.depmax[chosen, j, depot]
            assigned.append([j])
    return [tuple(rr) for rr in assigned], kinds[:len(assigned)].tolist(), depots[:len(assigned)].tolist()


def construction_weights(inst):
    gap = inst.begin[None, :] - inst.end[:, None]
    direct = inst.service[:, :, None] + inst.dead_e
    detour = inst.service[:, :, None, None] + inst.end_e[:, :, None, :] + inst.start_e[:, None, :, :]
    maxtime = gap[:, :, None] - inst.end_t[:, None, :] - inst.start_t[None, :, :] - inst.handling
    maxgain = np.minimum(inst.limit, maxtime[None, :, :, :] * inst.power[:, None, None, None])
    socmin = inst.need[:, :, :inst.nc]
    return gap, direct, detour, maxgain, None, socmin


def fixed_variants(inst, path, kind, start, finish, fees=None, maximize=False):
    first = path[0]
    last = path[-1]
    if not inst.out[first, start] or not inst.back[last, finish] or not inst.compat[kind, list(path)].all():
        return None
    levels = np.arange(0., inst.upper[kind] + EPS, 2.)
    levels = np.unique(np.r_[levels, inst.depmax[kind, first, start]])
    nn = len(levels)
    ids = np.arange(nn, dtype=I32)
    score = np.full(nn, INF)
    score[np.searchsorted(levels, inst.depmax[kind, first, start])] = 0.
    history = []
    for ii, jj in zip(path, path[1:]):
        if not inst.allowed[ii, jj]:
            return None
        gap = inst.begin[jj] - inst.end[ii]
        nxt = np.full(nn, INF)
        where = np.zeros(nn, dtype=I32)
        station = np.full(nn, -1, dtype=I32)
        if inst.dead_t[ii, jj] <= gap:
            loss = inst.service[kind, ii] + inst.dead_e[kind, ii, jj]
            mn = np.maximum(levels + loss, inst.need[kind, ii, -1])
            dp = np.searchsorted(levels, mn - EPS)
            score_idx = np.minimum(dp, nn - 1)
            tail = np.empty(nn, dtype=I32)
            reversed_arg = np.minimum.accumulate(score[::-1])[::-1]
            tail = np.minimum.accumulate(np.where(score <= reversed_arg + EPS, ids, nn)[::-1])[::-1]
            nxt = np.where(dp < nn, score[tail[score_idx]] + inst.rate[kind] * inst.dead_t[ii, jj], INF)
            where = tail[score_idx]
        for cc in range(inst.nc):
            travel = inst.end_t[ii, cc] + inst.start_t[jj, cc]
            maxg = min(inst.limit, (gap - travel - inst.handling) * inst.power[kind])
            if maxg < 0.:
                continue
            loss = inst.service[kind, ii] + inst.end_e[kind, ii, cc] + inst.start_e[kind, jj, cc]
            amount = np.maximum(0., loss + levels[None, :] - levels[:, None])
            actual = np.maximum(levels[None, :], levels[:, None] - loss)
            valid = (amount <= maxg + EPS) & (levels[:, None] >= inst.need[kind, ii, cc] - EPS) & (actual + inst.start_e[kind, jj, cc] <= inst.capacity[kind] + EPS)
            p = inst.price[:, cc].min()
            stationfee = 0. if fees is None else fees[ii, cc]
            cand = np.where(valid, score[:, None] + amount * p + inst.omega + stationfee + inst.rate[kind] * travel, INF)
            pred = np.argmin(cand, axis=0)
            val = cand[pred, ids]
            changed = val < nxt - EPS
            where[changed] = pred[changed]
            station[changed] = cc
            nxt = np.minimum(nxt, val)
        score = nxt
        if min(score) > 1.e25:
            return None
        history.append((where, station))
    end = inst.upper[kind] + inst.service[kind, last] + inst.end_e[kind, last, finish] - levels
    good = (levels >= inst.need[kind, last, finish] - EPS) & (end <= inst.limit + EPS) & (inst.end[last] + inst.end_t[last, finish] + inst.handling + end / inst.power[kind] <= inst.horizon + EPS)
    final = np.where(good, score + inst.price[:, finish].min() * end, INF)
    best = int(np.argmin(final))
    if final[best] > 1.e25:
        return None
    targets, charge = [levels[best]], [finish]
    for where, station in reversed(history):
        charge.append(int(station[best]))
        best = where[best]
        targets.append(levels[best])
    return inst.make_route(path, kind, start, finish, charge[::-1], targets[::-1])


def maximum_variant(inst, path, kind, depot):
    weights = inst.construct_weights
    gap, direct, detour, gain, _, solow = weights
    battery = inst.depmax[kind, path[0], depot]
    targets, charge = [battery], []
    for ii, jj in zip(path, path[1:]):
        if not inst.allowed[ii, jj]:
            return None
        plain = battery - direct[kind, ii, jj] if battery >= inst.need[kind, ii, -1] - EPS else -INF
        best = plain
        index = -1
        for cc in range(inst.nc):
            if gain[kind, ii, jj, cc] < 0 or battery < inst.need[kind, ii, cc] - EPS:
                continue
            val = min(inst.capacity[kind] - inst.start_e[kind, jj, cc], battery - detour[kind, ii, jj, cc] + gain[kind, ii, jj, cc])
            if val > best + EPS:
                best, index = val, cc
        if best < solow[kind, jj, depot] - EPS:
            return None
        battery = best
        targets.append(battery)
        charge.append(index)
    return inst.make_route(path, kind, depot, depot, charge + [depot], targets)


def populate_greedy(inst, pool, rng, seconds, remaining, save, best):
    inst.construct_weights = construction_weights(inst)
    tmax = time.monotonic() + min(42., max(3., seconds * .10))
    seen_paths = {}
    trial = -1
    fewest = inst.n
    while time.monotonic() < tmax and remaining() > 4.:
        trial += 1
        paths, kinds, depots = construct(inst, rng, inst.construct_weights, trial)
        if len(paths) > fewest + 5:
            continue
        fewest = min(fewest, len(paths))
        ids = []
        new_routes = []
        for path, kind, depot in zip(paths, kinds, depots):
            key = (path, kind, depot)
            if key not in seen_paths:
                result = fixed_variants(inst, path, kind, depot, depot)
                if result is None:
                    result = maximum_variant(inst, path, kind, depot)
                seen_paths[key] = result
                if result:
                    new_routes.append(result)
                if len(path) > 1 and trial % 3 == 0:
                    for altkind, altdep in ((1 - kind, depot), (kind, 1 - depot)):
                        variant = fixed_variants(inst, path, altkind, altdep, altdep)
                        if variant is not None:
                            new_routes.append(variant)
            if seen_paths[key]:
                ids.append(seen_paths[key].signature)
        pool.add(new_routes)
        ids = [pool.signatures[key] for key in ids]
        if len(ids) == len(paths):
            save(ids, .35)
    log('greedy', trial + 1, 'fewest', fewest, 'pool', len(pool.routes))


def beam_paths(inst, fleet, maxg, width, rng, flavor, bias=None):
    kk = np.array([1] * maxg + [0] * (fleet - maxg))
    idx = np.arange(fleet)
    depot = np.argmax(inst.depmax[kk], axis=2)
    if flavor % 4 == 1:
        depot[:, :] = 0
    elif flavor % 4 == 2:
        depot[:, :] = 1
    gap, direct, detour, maxgain, _, _ = inst.construct_weights
    need_start = inst.need[:, :, :inst.nc].min(axis=2)
    ends = np.full((1, fleet), -1, dtype=I32)
    batteries = np.zeros((1, fleet))
    costs = np.zeros(1)
    history = []
    energyw = rng.uniform(.025, .18)
    idlew = rng.uniform(-.02, .20)
    noise = rng.uniform(.1, 1.25)
    deadw = rng.uniform(.02, .19)
    profile = rng.uniform(.005, .025)
    for j in range(inst.n):
        unused = ends < 0
        ff = len(costs)
        old = np.maximum(0, ends)
        load = batteries
        lasttrip_gap = gap[old, j]
        timing = maxgain[kk, old, j]
        nxts = np.minimum(inst.capacity[kk, None], load[:, :, None] + timing - inst.service[kk, old, None] - inst.end_e[kk, old]) - inst.start_e[kk, j]
        valid = (load[:, :, None] >= inst.need[kk, old, :inst.nc] - EPS) & (timing >= 0) & inst.allowed[old, j, None] & ~unused[:, :, None]
        d_soc = load - direct[kk, old, j]
        d_ok = (load >= inst.need[kk, old, -1] - EPS) & (lasttrip_gap >= inst.dead_t[old, j]) & inst.allowed[old, j] & ~unused
        best = np.maximum(np.where(d_ok, d_soc, -INF), np.where(valid, nxts, -INF).max(axis=2))
        dep = depot[idx, j]
        if j == 0 or unused.any():
            for selected in (0, 1):
                ffk = unused & (kk == selected)
                r = np.flatnonzero(ffk.any(axis=1))
                s = ffk[r].argmax(axis=1)
                best[r, s] = inst.depmax[selected, j, dep[s]]
        cutoff = need_start[kk, j]
        feasible = (best >= cutoff - EPS) & inst.compat[kk, j]
        r, s = np.nonzero(feasible)
        if not len(r):
            return [], j
        new_cost = costs[r] + np.where(unused[r, s], 10. + rng.uniform(0., 3., len(r)), 0.)
        norm_soc = best[r, s] - load[r, s]
        dcost = np.minimum(np.where(d_ok[r, s], direct[kk[s], old[r, s], j], INF), np.where(valid[r, s], detour[kk[s], old[r, s], j] + 6., INF).min(axis=1))
        new_cost += deadw * np.where(unused[r, s], 0., dcost) + idlew * np.where(unused[r, s], 0., np.sqrt(lasttrip_gap[r, s].clip(0)))
        new_cost -= energyw * norm_soc
        new_cost += rng.normal(0., noise, len(r))
        if bias is not None:
            new_cost -= np.where(unused[r, s], 0., bias[old[r, s], j])
        future = new_cost.copy()
        if j + 1 < inst.n:
            free = inst.end[old[r]].copy()
            free[np.arange(len(r)), s] = inst.end[j]
            future += profile * np.maximum(0, free - inst.begin[j + 1]).sum(axis=1)
        if len(r) > width * 3:
            accepted = np.argpartition(future, width * 3 - 1)[:width * 3]
        else:
            accepted = np.arange(len(r))
        r, s = r[accepted], s[accepted]
        new_cost, future = new_cost[accepted], future[accepted]
        new_ends, new_batteries = ends[r].copy(), load[r].copy()
        changed = np.arange(len(r))
        new_ends[changed, s] = j
        new_batteries[changed, s] = best[r, s]
        order = np.argsort(new_ends + 1000 * kk, axis=1)
        fleet_state = np.take_along_axis((new_ends + 1) * 65 + np.floor(new_batteries / 3.).astype(I32), order, axis=1)
        # Fast hash for symmetry between vehicles of the same class.
        hashes = np.sum(fleet_state.astype(np.uint64) * (np.uint64(2871293743) ** idx.astype(np.uint64)), axis=1)
        order = np.argsort(future)
        _, unique = np.unique(hashes[order], return_index=True)
        choose = order[np.sort(unique)[:width]]
        ends, batteries, costs = new_ends[choose], new_batteries[choose], new_cost[choose]
        history.append((r[choose].astype(I32), s[choose].astype(I32)))
    solutions = []
    for end_idx in rng.permutation(min(len(costs), 22))[:12]:
        chain = [[] for _ in range(fleet)]
        state = end_idx
        for trip in range(inst.n - 1, -1, -1):
            prev, chosen = history[trip]
            chain[chosen[state]].append(trip)
            state = prev[state]
        paths, kinds, depots = [], [], []
        for slot, seq in enumerate(chain):
            if seq:
                paths.append(tuple(reversed(seq)))
                kinds.append(kk[slot])
                depots.append(int(depot[slot, seq[-1]]))
        solutions.append((paths, kinds, depots))
    return solutions, inst.n


def run_beam(inst, pool, rng, remaining, seconds, save, best, revise_groups):
    tmax = time.monotonic() + min(220., max(6., seconds * .22))
    trial = -1
    highest = 0
    seen = {}
    while time.monotonic() < tmax and remaining() > 4.:
        trial += 1
        fleet = 10 if trial % 5 != 4 or len(best()[1]) <= 10 else 11
        e18l = ([10, 9, 10, 8, 6, 10, 7, 5, 10, 4, 8, 3, 10, 2, 0][trial % 15] if fleet == 10 else trial % 8 + 2)
        width = min(2000, 240 + 45 * trial)
        bias = None
        if trial > 12 and trial % 3 and len(best()[1]) == 10:
            fleet = 10
            current_routes = [pool.routes[idx] for idx in best()[1]]
            e18l = int(np.clip(sum(route.kind for route in current_routes) + rng.integers(-2, 2), 0, 10))
            bias = np.zeros((inst.n, inst.n))
            for route in current_routes:
                seq = route.trips
                bias[seq[:-1], seq[1:]] = rng.uniform(1., 5.)
        candidates, reached = beam_paths(inst, fleet, e18l, width, rng, trial, bias)
        if reached > highest or candidates and trial % 7 == 0:
            highest = max(highest, reached)
            log('beam', trial, 'vehicles', fleet, 'large', e18l, 'trips reached', reached, 'complete candidates', len(candidates))
        for paths, kinds, depots in candidates:
            proposals = []
            for path, kind, depot in zip(paths, kinds, depots):
                key = path, kind, depot
                if key not in seen:
                    route = fixed_variants(inst, path, kind, depot, depot)
                    if route is None:
                        route = maximum_variant(inst, path, kind, depot)
                    seen[key] = route
                if seen[key] is not None:
                    proposals.append(seen[key])
            pool.add(proposals)
            if len(proposals) == len(paths):
                save([pool.signatures[route.signature] for route in proposals], 1.1)


def rank_columns(pool, rewards, depot, vals, rng, noise):
    scores = np.asarray([route.cost - rewards[list(route.trips)].sum() - depot[route.start] + depot[route.finish] for route in pool.routes])
    scores -= 10. * np.minimum(np.asarray(pool.activity), 5.)
    scores[:len(vals)] -= 100. * np.asarray(vals)
    if noise:
        scores += rng.normal(0., noise, len(scores))
    return np.argsort(scores).tolist()


def search(inst, pool, moves, fine, rewards, depot, vals, rng, remaining, save, best, refine, revise_groups):
    epoch = 0
    while remaining() > 2.:
        epoch += 1
        value, current = best()
        if epoch % 4 == 1:
            relax = pool.relax(time.monotonic() + remaining())
            if relax is not None:
                lpval, rewards, depot, vals = relax
                log('search', epoch, 'pool', len(pool.routes), 'LP', round(lpval, 4))
        fee = rng.uniform(0., 2.5, (inst.n, inst.nc))
        if epoch % 6 == 5:
            fee[:, 1] += 6.
        if epoch % 6 == 2:
            fee[:, 0] += 5.
        for idx in range(2 if remaining() > 15. else 1):
            perturbed = rewards + rng.normal(0., (2.0, 5.0, 9.0)[epoch % 3], inst.n)
            if current and len(current) < 25:
                for ii in current:
                    rr = pool.routes[ii]
                    perturbed[list(rr.trips)] += (rr.cost - rewards[list(rr.trips)].sum()) / (2. * len(rr.trips))
            proposed = (fine if idx == 0 else moves).price_routes(perturbed, depot, rng, 120, charge_fee=fee, flavor=1, min_cost=55.)
            pool.expand(proposed, 350)
        use = rank_columns(pool, rewards, depot, vals, rng, noise=(0., 4., 12.)[epoch % 3])
        use = sorted(set(use[:min(12000, 1800 + 850 * epoch)]).union(current))
        ids = pool.select(use, min(max(1., remaining() - 1.), 9. + (epoch % 5) * 4.), current)
        improved = save(ids, 4.)
        if improved or epoch % 9 == 5:
            revise_groups(12., epoch)
            refine(17.)


if __name__ == '__main__':
    solve(sys.argv[1], sys.argv[2], int(os.environ['ORTOPIA_SECONDS_LEFT']))
