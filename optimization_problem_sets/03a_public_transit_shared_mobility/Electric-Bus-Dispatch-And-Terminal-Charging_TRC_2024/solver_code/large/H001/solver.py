import base64
import io
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

STARTED = time.monotonic()
BUDGET = int(os.environ['ORTOPIA_SECONDS_LEFT'])

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'

import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.optimize._highspy import _core as hs
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


EPS = 1e-8
INF = np.inf


class Instance:
    def __init__(self, filename):
        file = Path(filename)
        self.__dict__.update(json.loads(file.read_text()))
        with np.load(file.parent / self.data_file, allow_pickle=False) as data:
            self.__dict__.update({key: data[key] for key in data.files})
        self.dt = self.duration / self.charge_slots
        self.first = np.searchsorted(np.arange(self.charge_slots) * self.dt - 1 + EPS, self.arrival)
        self.ends = (np.arange(self.charge_slots) + 1) * self.dt + 1
        self.available = np.array([(self.first <= idx).any() and end <= self.duration + EPS
                                   for idx, end in enumerate(self.ends)])
        self.maxcharge = self.chargers * int(sum(self.available))
        self.route_order = np.argsort(self.service_soc)
        self.grid = [np.arange(num, dtype=float).__add__(0.5) * (self.duration / num)
                     if num else np.empty(0) for num in range(self.max_departures + 1)]
        self.midpoints = np.array([
            (np.arange(self.max_departures, dtype=float) + 0.5) * (self.duration / count)
            if count else np.zeros(self.max_departures)
            for count in range(self.max_departures + 1)
        ])
        self.count_allowance = np.array([
            max(np.max(times[:count], initial=0.),
                np.max(np.abs(self.duration - times[count:]), initial=0.),
                self.max_departures - count)
            for count, times in enumerate(self.midpoints)
        ])
        self.allowance = float(getattr(self, 'M', max(
            self.duration, 100., self.count_allowance.max(), self.arrival.max(),
            self.service_soc.max(), self.deadhead_soc.max(),
        )))

    def service_bound(self):
        """Bound the number of target-covering service trips, not all service trips.

        Discard overservice, ignore timing, and choose the easiest target trips
        and highest arrival SOCs. Even with those choices, integer slot costs
        in the minimum matching must fit the total terminal charging capacity.
        """
        demand = np.repeat(self.service_soc[self.route_order], self.target_service[self.route_order])
        supply = np.sort(self.battery)[::-1]
        low, high = 0, min(len(supply), len(demand)) + 1
        while high > low + 1:
            trial = (low + high) // 2
            matrix = np.maximum(0, np.ceil((demand[:trial, None] - supply[None, :trial] - EPS) / self.soc_per_slot))
            row, col = linear_sum_assignment(matrix)
            if matrix[row, col].sum() <= self.maxcharge:
                low = trial
            else:
                high = trial
        self.service_upper = low
        self.lower = (self.target_service.sum() - low) * self.cost_service - self.reward_charge * self.maxcharge * self.soc_per_slot
        return low

    def deficit_relaxation(self):
        """Bound the objective, including the best possible deadhead SOC.

        If any service deviation exceeds its lower bound, or any deadhead
        deviation is positive, the respective penalty applies. Otherwise add
        all target deadheads to the optimistic service matching. A deadhead
        SOC threshold is possible only if the joint minimum slot cost fits
        capacity. Capped arrival SOC plus integer slot increments exhaust all
        possible breakpoints for maximizing the minimum deadhead SOC.
        """
        service = np.repeat(self.service_soc, self.targets_for(self.service_upper))
        dead_count = int(self.target_deadhead.sum())
        total = len(service) + dead_count
        if total > self.buses or not dead_count:
            return 0., self.lower
        batteries = np.sort(self.battery)[::-1][:total]
        step = self.soc_per_slot
        matrix = np.empty((total,total))
        matrix[:len(service)] = np.maximum(0, np.ceil((service[:,None] - batteries - EPS) / step))
        levels = np.unique(np.minimum(100., self.battery[:,None] + step * np.arange(self.charge_slots + 1)))
        low, high = -1, len(levels)
        while high > low + 1:
            mid = (high + low) // 2
            matrix[len(service):] = np.maximum(0, np.ceil((levels[mid] - batteries - EPS)/step))
            rows, cols = linear_sum_assignment(matrix)
            if matrix[rows,cols].sum() <= self.maxcharge:
                low = mid
            else:
                high = mid
        level = float(levels[low]) if low >= 0 else 0.
        bound = self.lower + min(self.cost_service, self.cost_deadhead, self.cost_deficit * (100. - level))
        return level, bound

    def targets_for(self, total):
        result = np.zeros(self.routes, dtype=int)
        for route in self.route_order:
            result[route] = min(total, self.target_service[route])
            total -= result[route]
        return result

    def departures(self, assignments):
        dep = np.full(self.buses, self.duration, dtype=float)
        counts = Counter(route for _, route, _, _ in assignments)
        for bus, route, slot, service in assignments:
            dep[bus] = self.grid[counts[route]][slot]
        return dep

    def deadhead_start(self):
        """Build a strong incumbent before invoking any optimization package."""
        jobs = []
        for route, count in enumerate(self.target_deadhead):
            if count > self.max_departures or self.count_allowance[count] > self.allowance + EPS:
                continue
            jobs.extend((time, route, pos) for pos, time in enumerate(self.grid[count]))
        busy = np.zeros(self.buses, dtype=bool)
        assignments = []
        for time, route, pos in sorted(jobs):
            candidates = np.flatnonzero(~busy & (self.arrival <= time) &
                                        (self.battery >= self.deadhead_soc[route]))
            if not len(candidates):
                return []
            bus = int(candidates[np.argmax(self.battery[candidates])])
            busy[bus] = True
            assignments.append((bus, route, pos, 0))
        return assignments

    def evaluate(self, assignments, charges):
        slots = [[] for _ in range(self.routes)]
        service_counts = np.zeros(self.routes, dtype=int)
        dep = np.full(self.buses, self.duration, dtype=float)
        assigned = set()
        use = charges.sum(axis=0)
        assert charges.shape == (self.buses, self.charge_slots) and np.all(use <= self.chargers)
        assert np.all((charges == 0) | (charges == 1))
        phi = np.minimum(100 - self.battery, self.soc_per_slot * charges.sum(axis=1))
        soc = self.battery + phi
        worst = 0.
        for bus, route, slot, service in assignments:
            assert 0 <= bus < self.buses and 0 <= route < self.routes and service in (0, 1)
            assert bus not in assigned
            assigned.add(bus)
            slots[route].append((slot, bus))
            service_counts[route] += service
            if service:
                assert soc[bus] >= self.service_soc[route] - EPS
            else:
                assert soc[bus] >= self.deadhead_soc[route] - EPS
                worst = max(worst, 100 - soc[bus])
        position_time = np.full((self.routes, self.max_departures), self.duration, dtype=float)
        markers = np.zeros(position_time.shape, dtype=bool)
        for bus, route, slot, service in assignments:
            assert 0 <= slot < self.max_departures
            markers[route, slot] = bool(service)
        for route, entries in enumerate(slots):
            count = len(entries)
            assert count <= self.max_departures
            assert self.count_allowance[count] <= self.allowance + EPS
            position_time[route, :count] = self.grid[count]
            for place, (slot, bus) in enumerate(sorted(entries)):
                assert slot == place
                dep[bus] = position_time[route, slot]
                assert dep[bus] + EPS >= self.arrival[bus]
        worst = self.check_allowance(assignments, position_time, dep, markers, soc, worst)
        cb, ci = np.nonzero(charges)
        assert np.all(ci * self.dt - self.arrival[cb] >= 1. - EPS)
        assert np.all(dep[cb] - (ci + 1) * self.dt >= 1. - EPS)
        svc = np.abs(self.target_service - service_counts).astype(float)
        dead_counts = np.array([len(entries) for entries in slots]) - service_counts
        dh = np.abs(self.target_deadhead - dead_counts).astype(float)
        score = float(self.cost_service * svc.sum() + self.cost_deadhead * dh.sum() - self.reward_charge * phi.sum() + self.cost_deficit * worst)
        buses, routes, positions, modes = np.array(assignments, dtype=np.int64).reshape(-1, 4).T
        output = dict(bus=buses, route=routes, slot=positions, service=modes.astype(np.int8),
                      charge_bus=cb.astype(np.int64), charge_slot=ci.astype(np.int64), phi=phi,
                      service_dev=svc, deadhead_dev=dh, worst_deficit=np.array([worst]))
        return score, output

    def check_allowance(self, assignments, position_time, dep, markers, soc, worst):
        allowance = self.allowance + EPS
        assert max(dep.max() - position_time.min(), position_time.max() - dep.min()) <= allowance
        assert self.arrival.max() - position_time.min() <= allowance
        requirement = np.where(markers, self.service_soc[:, None], self.deadhead_soc[:, None])
        if requirement.max() - soc.min() <= allowance and 100. - soc.min() - worst <= self.allowance:
            return worst
        assigned = np.zeros((self.buses, self.routes, self.max_departures), dtype=bool)
        for bus, route, slot, _ in assignments:
            assigned[bus, route, slot] = True
        assert np.all(soc[:, None, None] >= requirement - self.allowance * (~assigned) - EPS)
        reduction = 1 - assigned.astype(np.int8) + 2 * markers
        return max(worst, float(np.max(100. - soc[:, None, None] - self.allowance * reduction)))

    def fill(self, assignments, charges):
        dep = self.departures(assignments)
        charges = charges.copy()
        soc = self.battery + self.soc_per_slot * charges.sum(axis=1)
        for slot in range(self.charge_slots):
            free = self.chargers - charges[:, slot].sum()
            choices = np.flatnonzero((dep + EPS >= self.ends[slot]) & (self.first <= slot) & ~charges[:,slot] & (soc < 100 - EPS))
            if free and len(choices):
                ids = choices[np.argsort(soc[choices], kind='stable')[:free]]
                charges[ids, slot] = 1
                soc[ids] += self.soc_per_slot
        return charges

    def rematch(self, assignments, charges):
        if not assignments:
            return assignments
        soc = np.minimum(100, self.battery + self.soc_per_slot * charges.sum(axis=1))
        release = self.arrival
        release = np.maximum(release, np.max(charges * self.ends[None,:], axis=1))
        route, pos, svc = np.array([rec[1:] for rec in assignments]).T
        count = np.bincount(route, minlength=self.routes)
        dep = np.array([self.grid[count[k]][h] for k, h in zip(route, pos)])
        required = np.where(svc, self.service_soc[route], self.deadhead_soc[route])
        edges = (dep[:,None] + EPS >= release) & (soc + EPS >= required[:,None])
        if not np.any(svc == 0):
            return assignments
        soc_levels = np.unique(soc)
        low = int(np.searchsorted(soc_levels, min(soc[b] for b, _, _, s in assignments if not s) - EPS))
        high = len(soc_levels)
        winner = None
        while high > low + 1:
            mid = (low + high) // 2
            mask = edges & ((svc[:,None] != 0) | (soc >= soc_levels[mid] - EPS))
            candidate = maximum_bipartite_matching(csr_matrix(mask), perm_type='column')
            if np.all(candidate >= 0):
                winner = candidate
                low = mid
            else:
                high = mid
        if winner is None:
            return assignments
        return [(int(b), int(k), int(h), int(s)) for b,k,h,s in zip(winner, route, pos, svc)]


class LinearModel:
    def __init__(self):
        self.cost, self.lo, self.hi, self.integral = [], [], [], []
        self.rlo, self.rhi = [], []
        self.rows, self.cols, self.coef = [], [], []

    def var(self, cost=0., lo=0., hi=INF, integral=False):
        index = len(self.cost)
        self.cost.append(cost)
        self.lo.append(lo)
        self.hi.append(hi)
        self.integral.append(integral)
        return index

    def row(self, lo=0., hi=0.):
        row = len(self.rlo)
        self.rlo.append(lo)
        self.rhi.append(hi)
        return row

    def add(self, row, col, val):
        self.rows.append(row)
        self.cols.append(col)
        self.coef.append(val)

    def finalize(self):
        lp = hs.HighsLp()
        lp.num_col_ = len(self.cost)
        lp.num_row_ = len(self.rlo)
        for attr, val in [('col_cost_', self.cost), ('col_lower_', self.lo), ('col_upper_', self.hi),
                          ('row_lower_', self.rlo), ('row_upper_', self.rhi)]:
            setattr(lp, attr, np.asarray(val, dtype=float))
        mat = coo_matrix((np.asarray(self.coef, dtype=float), (self.rows, self.cols)),
                         shape=(lp.num_row_, lp.num_col_)).tocsc()
        lp.a_matrix_.format_ = hs.MatrixFormat.kColwise
        lp.a_matrix_.start_ = mat.indptr.astype(np.int32)
        lp.a_matrix_.index_ = mat.indices.astype(np.int32)
        lp.a_matrix_.value_ = mat.data
        lp.integrality_ = [hs.HighsVarType.kInteger if val else hs.HighsVarType.kContinuous for val in self.integral]
        self.highs = hs._Highs()
        for option, value in [('threads', 1), ('output_flag', bool(os.getenv('SOLVER_VERBOSE'))),
                              ('mip_rel_gap', 0.), ('mip_abs_gap', 0.05), ('random_seed', 25),
                              ('mip_heuristic_effort', 0.20)]:
            self.highs.setOptionValue(option, value)
        assert self.highs.passModel(lp) == hs.HighsStatus.kOk
        self.cost = np.array(self.cost)
        self.lo = np.array(self.lo)
        self.hi = np.array(self.hi)
        self.integers = np.flatnonzero(self.integral).astype(np.int32)
        return mat

    def optimize(self, seconds, start=None, lp=False, first_feasible=False):
        if seconds <= 0.05:
            return None
        self.highs.setOptionValue('time_limit', float(seconds))
        self.highs.setOptionValue('mip_max_improving_sols', 1 if first_feasible else 2147483647)
        self.highs.setOptionValue('solver', 'simplex' if lp else 'choose')
        if start is not None:
            if isinstance(start, tuple):
                idx, values = start
            else:
                idx, values = np.arange(len(start), dtype=np.int32), start
            self.highs.setSolution(len(idx), np.asarray(idx, dtype=np.int32), np.asarray(values, dtype=float))
        self.highs.run()
        solution = self.highs.getSolution()
        return np.array(solution.col_value) if solution.value_valid and self.highs.getInfo().primal_solution_status == 2 else None


class DepartureFlow:
    def __init__(self, data, allowed_counts, deadline_bin, soc_bins, dead_soc,
                 service_caps=None, force_service=None, force_dead=False, all_full=False,
                 charge_integral=True, soft_cost=True, last_service=False):
        self.data = data
        self.model = model = LinearModel()
        self.allowed = allowed_counts
        self.dead_soc = dead_soc
        self.charge_integral = charge_integral
        self.last_service = last_service
        self.option = {}
        self.service = {}
        self.initial = defaultdict(list)
        self.node = []
        self.next_arc = []
        self.edge = {}
        self.sinks = {}
        self.boundaries = np.arange(data.charge_slots + 1) * data.dt + 1
        self.boundaries = self.boundaries[self.boundaries <= data.duration + EPS]
        latest = max(data.arrival, default=0)

        def canonical(moment):
            bound = np.searchsorted(self.boundaries - EPS, moment, side='right') - 1
            since = self.boundaries[bound] if bound >= 0 else 0.
            if (bound + 1 < len(self.boundaries) and self.boundaries[bound + 1] > latest and since >= latest):
                return float(since)
            if since >= latest:
                return float(since)
            if deadline_bin:
                return float(np.round(since + math.floor((moment - since + EPS) / deadline_bin) * deadline_bin, 9))
            return float(round(moment, 9))

        self.pos = {(route, n): [canonical(t) for t in data.grid[n]]
                    for route, choices in enumerate(allowed_counts) for n in choices}
        alltimes = sorted(set(self.boundaries) | {t for gg in self.pos.values() for t in gg} | {float(data.duration)})
        self.times = np.array(alltimes)
        times_idx = {t: idx for idx, t in enumerate(alltimes)}
        nd = len(alltimes)
        self.pos = {key: [times_idx[t] for t in vals] for key, vals in self.pos.items()}
        self.charge_stage = {times_idx[float(t)]: i for i,t in enumerate(self.boundaries) if i < data.charge_slots and data.available[i]}
        q = data.soc_per_slot
        usable_service = [float(data.service_soc[k]) for k, choices in enumerate(allowed_counts)
                          if (not last_service and (service_caps is None or service_caps[k] > 0))
                          or (last_service and max(choices) > data.target_deadhead[k])]
        requirements = sorted(set(usable_service + np.maximum(dead_soc, data.deadhead_soc).tolist()))
        if soc_bins == 'exact':
            quantization = [float(val % q) for val in (*requirements, 100.)]
        else:
            quantization = [float(val) for val in np.linspace(0,q,int(soc_bins),endpoint=False)] + [100. % q]
        residue = np.array(sorted({0., *quantization}))
        m = len(residue)
        self.grade_count = m
        self.soc = np.array([grade * q + shift for grade in range(math.ceil(100 / q) + 1) for shift in residue])
        self.soc_hi = self.soc + np.tile(np.diff(np.r_[residue, q]), math.ceil(100 / q) + 1)
        grade = np.floor(data.battery/q).astype(int)
        rem = data.battery - grade * q
        self.state = grade * m + np.searchsorted(residue, rem + EPS, side='right') - 1
        sources = defaultdict(lambda: defaultdict(list))
        late = defaultdict(lambda: defaultdict(list))
        for bus, arr in enumerate(data.arrival):
            stage = int(np.searchsorted(self.times, arr - EPS))
            ending = int(np.searchsorted(self.boundaries, arr - EPS))
            state = int(self.state[bus])
            if ending < len(self.boundaries) and arr > self.boundaries[ending] - 2 + EPS:
                late[ending][stage, state].append(bus)
            else:
                sources[stage][state].append(bus)

        demand = defaultdict(dict)
        svc_global = model.row(float(force_service) if force_service is not None else -INF, float(data.service_upper)) if last_service else None
        for route, choices in enumerate(allowed_counts):
            if last_service:
                choose = model.row(1., 1.)
                for num in choices:
                    dcount = min(num, int(data.target_deadhead[route]))
                    scount = num - dcount
                    th = float(data.service_soc[route])
                    dh = float(max(dead_soc, data.deadhead_soc[route]))
                    obj = -data.cost_service*scount + data.cost_deadhead*(data.target_deadhead[route]-dcount)
                    if soft_cost:
                        obj += 0.00001 * th * scount
                    var = self.option[route,num] = model.var(obj, lo=float(len(choices)==1), hi=1., integral=len(choices)>1)
                    model.add(choose, var, 1.)
                    if scount:
                        model.add(svc_global, var, scount)
                    for place,stage in enumerate(self.pos[route,num]):
                        req = th if place >= dcount else dh
                        if req not in demand[stage]:
                            demand[stage][req] = self.addnode(('demand', stage, req))
                        model.add(demand[stage][req], var, 1.)
                continue
            possible = sorted({stage for n in choices for stage in self.pos[route, n]})
            counts_by_time = {n: Counter(self.pos[route, n]) for n in choices}
            choose = model.row(1., 1.)
            svc_total = model.row(0., 0.) if service_caps is None else model.row(-INF, float(service_caps[route]))
            dead_total = model.row(float(data.target_deadhead[route]) if force_dead else 0.,
                                   float(data.target_deadhead[route]) if force_dead else 0.)
            allpos = model.row(-INF, 0.)
            if len(choices) > 1 and service_caps is None:
                allpos = None
            def deviation(track, target, weight):
                positive = model.var(cost=weight, hi=data.max_departures)
                negative = model.var(cost=weight, hi=data.max_departures)
                model.rlo[track] = model.rhi[track] = float(target)
                model.add(track, positive, -1.)
                model.add(track, negative, 1.)
            if service_caps is None:
                deviation(svc_total, data.target_service[route], data.cost_service)
            if not force_dead:
                deviation(dead_total, data.target_deadhead[route], data.cost_deadhead)
            for num in choices:
                var = self.option[route,num] = model.var(lo=float(len(choices) == 1), hi=1., integral=len(choices)>1)
                model.add(choose, var, 1.)
                if num:
                    model.add(dead_total, var, num)
            for stage in possible:
                svc_req = float(data.service_soc[route])
                de_req = float(max(dead_soc, data.deadhead_soc[route]))
                for req in (svc_req, de_req):
                    if req not in demand[stage]:
                        demand[stage][req] = self.addnode(('demand', stage, req))
                cap = max(counts_by_time[n].get(stage, 0) for n in choices)
                eligible = not (service_caps is not None and service_caps[route] == 0)
                service = self.service[route,stage] = model.var(cost=(-data.cost_service if service_caps is not None else 0.) + (0.00001*svc_req if soft_cost else 0.),
                                                               hi=cap if eligible else 0., integral=eligible)
                model.add(svc_total, service, 1.)
                model.add(dead_total, service, -1.)
                model.add(demand[stage][svc_req], service, 1.)
                model.add(demand[stage][de_req], service, -1.)
                if len(choices) > 1:
                    caprow = model.row(-INF, 0.)
                    model.add(caprow, service, 1.)
                for num in choices:
                    howmany = counts_by_time[num].get(stage, 0)
                    if howmany:
                        model.add(demand[stage][de_req], self.option[route,num], howmany)
                        if len(choices) > 1:
                            model.add(caprow, self.option[route,num], -howmany)
        if force_service is not None and not last_service:
            row = model.row(float(force_service), INF)
            for var in self.service.values():
                model.add(row, var, 1.)

        self.pool = [dict() for _ in alltimes]
        self.pre = [dict() for _ in alltimes]
        self.pending = {}
        self.chvar = {}
        self.pool_out = {}
        self.service_vars = np.array(list(self.service.values()), dtype=int)
        charges_to = defaultdict(set)
        previous = {}
        parked = {}
        active_late = {stage: {i: tuple((state, buses) for (p, state), buses in stages.items() if p == stage)
                               for i, stages in late.items() if any(p == stage for p, _ in stages)} for stage in range(nd)}
        charge_rows = {i: model.row(float(data.chargers) if all_full else -INF, float(data.chargers)) for i in self.charge_stage.values()}
        for stage in range(nd):
            active = set(previous) | set(sources.get(stage, {})) | charges_to[stage]
            boundary = int(np.searchsorted(self.boundaries, alltimes[stage] - EPS))
            closing = boundary < len(self.boundaries) and abs(self.boundaries[boundary] - alltimes[stage]) <= EPS
            if closing:
                arriving_now = dict(active_late[stage].get(boundary, ()))
                post_states = set(parked) | set(arriving_now)
            else:
                arriving_now = {}
                post_states = set()
            for state in sorted(active | post_states):
                if state in active:
                    u = self.ensure_pre(stage, state)
                    if state in previous:
                        self.addarc(previous[state], u)
                    self.inject(u, sources.get(stage, {}).get(state, []))
                else:
                    u = None
                slot = self.charge_stage.get(stage)
                can_charge = slot is not None and u is not None and self.soc_hi[state] + q <= 100. + EPS
                if can_charge:
                    target_stage = times_idx[float(self.ends_for(slot))]
                    target_state = state + m
                    v = self.ensure_pre(target_stage, target_state)
                    charges_to[target_stage].add(target_state)
                    chvar = self.addarc(u, v, slot, -data.reward_charge * q, charge_integral, float(data.chargers))
                    model.add(charge_rows[slot], chvar, 1.)
                    self.chvar[slot,state] = chvar
                if u is not None and not (state in post_states and can_charge):
                    ready = u
                else:
                    ready = self.addnode(('ready', stage, state))
                    if u is not None:
                        self.addarc(u, ready)
                if state in post_states:
                    if state in parked:
                        self.addarc(parked[state], ready)
                    self.inject(ready, arriving_now.get(state, []))
                self.pool[stage][state] = ready
            if closing:
                parked = {}
            else:
                arriving = dict(active_late[stage].get(boundary, ()))
                next_parked = {}
                for state in sorted(set(parked) | set(arriving)):
                    node = self.addnode(('late', stage, state))
                    self.pending[stage,state] = node
                    self.inject(node, arriving.get(state, []))
                    if state in parked:
                        self.addarc(parked[state], node)
                    next_parked[state] = node
                parked = next_parked
            levels = sorted(demand[stage])
            for i in range(1, len(levels)):
                self.addarc(demand[stage][levels[i]], demand[stage][levels[i-1]])
            for storage in (self.pool[stage], parked):
                for state, node in storage.items():
                    tier = int(np.searchsorted(levels, self.soc[state] + EPS, side='right')) - 1
                    if tier >= 0:
                        self.addarc(node, demand[stage][levels[tier]])
            previous = self.pool[stage]
            if stage == nd-1:
                for node in previous.values():
                    self.addarc(node, None)
        self.demand = demand
        self.mat = model.finalize()

    def ends_for(self, slot):
        return self.data.ends[slot]

    def addnode(self, label):
        node = self.model.row()
        self.sinks[node] = label
        self.next_arc.append(node)
        return node

    def ensure_pre(self, stage, state):
        if state not in self.pre[stage]:
            self.pre[stage][state] = self.addnode(('pre', stage, state))
        return self.pre[stage][state]

    def inject(self, node, buses):
        if buses:
            self.initial[node].extend(buses)
            self.model.rlo[node] += len(buses)
            self.model.rhi[node] += len(buses)

    def addarc(self, start, end, slot=None, cost=0., integral=False, hi=INF):
        var = self.model.var(cost=cost, integral=integral, hi=hi)
        self.model.add(start, var, 1.)
        if end is not None:
            self.model.add(end, var, -1.)
        self.edge[var] = (start, end, slot)
        return var

    def counts(self, vector):
        return [next(n for n in options if vector[self.option[route,n]] > .5) for route, options in enumerate(self.allowed)]

    def recover(self, vector):
        values = np.rint(vector).astype(int)
        if np.max(np.abs(vector - values)) > 1e-4:
            idx = self.model.integers
            vals = np.rint(vector[idx])
            highs = self.model.highs
            highs.changeColsBounds(len(idx), idx, vals, vals)
            result = self.model.optimize(5., lp=True)
            highs.changeColsBounds(len(idx), idx, self.model.lo[idx], self.model.hi[idx])
            if result is None or np.max(np.abs(np.rint(result) - result)) > 1e-4:
                return None
            values = np.rint(result).astype(int)
        count = self.counts(values)
        tasks = defaultdict(list)
        for k,n in enumerate(count):
            groups = defaultdict(list)
            for position, stage in enumerate(self.pos[k,n]):
                groups[stage].append(position)
            for stage, positions in groups.items():
                ns = values[self.service[k,stage]] if not self.last_service else 0
                for j,h in enumerate(positions):
                    service = int(h >= self.data.target_deadhead[k]) if self.last_service else int(j < ns)
                    req = float(self.data.service_soc[k] if service else max(self.dead_soc, self.data.deadhead_soc[k]))
                    tasks[self.demand[stage][req]].append((k,h,service))
        outgoing = defaultdict(list)
        degree = Counter()
        for var,(start,end,slot) in self.edge.items():
            num = values[var]
            if num > 0:
                outgoing[start].append((end, slot, num))
                if end is not None:
                    degree[end] += 1
        remaining = {u:list(buses) for u,buses in self.initial.items()}
        ready = [u for u in self.next_arc if degree[u] == 0]
        charges = np.zeros((self.data.buses, self.data.charge_slots), dtype=bool)
        assignment = []
        while ready:
            node = ready.pop()
            buses = remaining.pop(node, [])
            for k,h,s in tasks.get(node, ()):
                assignment.append((buses.pop(), k,h,s))
            for end, slot, num in outgoing.get(node, ()):
                used = buses[-num:]
                assert len(used) == num
                del buses[-num:]
                if slot is not None:
                    charges[used,slot] = True
                if end is not None:
                    remaining.setdefault(end, []).extend(used)
                    degree[end] -= 1
                    if not degree[end]:
                        ready.append(end)
            assert not buses
        return assignment, charges

    def make_start(self, assignments, charges):
        count = np.bincount([rec[1] for rec in assignments], minlength=self.data.routes)
        if any(n not in self.allowed[k] for k,n in enumerate(count)):
            return None
        trials = np.zeros(len(self.model.cost))
        for route,n in enumerate(count):
            trials[self.option[route,int(n)]] = 1
        for b,k,h,s in assignments:
            if self.last_service and s != int(h >= self.data.target_deadhead[k]):
                return self.partial_counts(trials)
            if s and not self.last_service:
                trials[self.service[k,self.pos[k,count[k]][h]]] += 1
        for b in range(self.data.buses):
            state = self.state[b]
            for i in np.flatnonzero(charges[b]):
                var = self.chvar.get((i,state))
                if var is None:
                    return self.partial_counts(trials)
                trials[var] += 1
                state += self.grade_count
        return self.model.integers, trials[self.model.integers]

    def partial_counts(self, values):
        idx = np.array(sorted(self.option.values()), dtype=np.int32)
        return idx, values[idx]


def save(path, score, arrays):
    buf = io.BytesIO()
    np.savez_compressed(buf, **arrays)
    out = dict(npz_base64=base64.b64encode(buf.getvalue()).decode('ascii'), objective=score)
    temp = str(path) + '.tmp'
    with open(temp, 'w') as stream:
        json.dump(out, stream, separators=(',', ':'), allow_nan=False)
    os.replace(temp, path)


def main():
    started = STARTED
    budget = BUDGET
    deadline = started + max(1, budget - min(15, max(2, budget//10)))
    data = Instance(sys.argv[1])
    out = sys.argv[2]
    best = math.inf
    best_sol = None

    def accept(assignment, charges, post=True):
        nonlocal best, best_sol
        if post:
            charges = data.fill(assignment, charges)
            assignment = data.rematch(assignment, charges)
        score, arrays = data.evaluate(assignment, charges)
        if score < best - 1e-8:
            best = score
            best_sol = assignment, charges
            save(out, score, arrays)
            print(f'{time.monotonic()-started:.1f}s incumbent {score:.6f} | service {int(arrays["service"].sum())} dead {len(assignment)-int(arrays["service"].sum())} slots {len(arrays["charge_bus"])} reward SOC {arrays["phi"].sum():.4f} deficit {arrays["worst_deficit"][0]:.5f}', flush=True)
            return True
        return False

    accept(data.deadhead_start(), np.zeros((data.buses,data.charge_slots),dtype=bool))
    upper = data.service_bound()
    dead_bound, objective_bound = data.deficit_relaxation()
    print(f'service upper {upper}; objective lower {objective_bound:.9f}', flush=True)

    def attempt(allowed, nsec, *, bin_width=0., soc_bins='exact', dead_soc=30., caps=None, force_service=None,
                force_dead=False, all_full=False, charge_integral=True, last_service=False):
        if deadline - time.monotonic() < 1:
            return None
        allowed = [[count for count in counts if data.count_allowance[count] <= data.allowance + EPS]
                   for counts in allowed]
        if not all(allowed):
            return None
        formulation = DepartureFlow(data, allowed, bin_width, soc_bins, dead_soc, caps, force_service=force_service,
                                    force_dead=force_dead, all_full=all_full, charge_integral=charge_integral, last_service=last_service)
        print(f'{time.monotonic()-started:.1f}s model {len(formulation.model.cost)} cols {len(formulation.model.rlo)} rows '
              f'{len(formulation.model.integers)} ints; charge integral {charge_integral}', flush=True)
        init = formulation.make_start(*best_sol) if best_sol is not None else None
        # At the certificate target, the first feasible incumbent suffices:
        # route choices enforce the deviations, and every charging arc yields
        # a full increment. The secondary MIP objective only guides search.
        certificate_search = last_service and force_service == upper and all_full and dead_soc >= dead_bound - EPS
        vector = formulation.model.optimize(min(nsec, deadline-time.monotonic()), init,
                                            first_feasible=certificate_search)
        if vector is None:
            print('no solution', formulation.model.highs.getModelStatus(), flush=True)
            return None
        print(f'MIP value {formulation.model.highs.getObjectiveValue():.6f}, bound {formulation.model.highs.getInfo().mip_dual_bound:.6f}', flush=True)
        try:
            result = formulation.recover(vector)
            if result is not None:
                accept(*result)
            return result
        except (AssertionError, IndexError, StopIteration) as error:
            print(f'Rejected inconsistent flow candidate: {type(error).__name__}', flush=True)
            return None

    def certified():
        if abs(best - objective_bound) <= 2e-7:
            print(f'Objective {best:.9f} matches global lower bound {objective_bound:.9f}', flush=True)
            return True
        return False

    preferred = data.targets_for(upper)
    ranks = np.argsort(data.route_order)
    frontier = int(np.max(ranks[preferred > 0])) if upper else -1
    tight = [list(range(max(int(dead), int(dead+svc-3)),
                        min(data.max_departures, int(dead+target),
                            int(dead+svc+(1 if rank <= frontier+4 else 0)))+1))
             for dead, svc, target, rank in zip(data.target_deadhead, preferred, data.target_service, ranks)]
    if deadline - time.monotonic() > 4.:
        attempt(tight, min(23., (deadline-time.monotonic()) * .9), bin_width=.5,
                dead_soc=dead_bound, last_service=True, force_service=upper, all_full=True)
        if certified():
            return
    allowed = [list(range(max(int(d), int(d+s-4)),
                          min(data.max_departures, int(d+t), int(d+s+(4 if rk <= frontier+4 else 0)))+1))
               for d,s,t,rk in zip(data.target_deadhead, preferred, data.target_service, ranks)]
    attempt(allowed, min(65., max(0., (deadline-time.monotonic()) * .8)), bin_width=.5,
            dead_soc=dead_bound, last_service=True, force_service=upper, all_full=True)
    if certified():
        return
    attempt(allowed, min(45., max(0., (deadline-time.monotonic()) * .55)), bin_width=.5,
            dead_soc=max(0., dead_bound - 6.), last_service=True)
    if certified():
        return
    wide = [list(range(max(int(d), int(d+s-7)),
                       min(data.max_departures, int(d+t), int(d+s+(7 if rk <= frontier+9 else 0)))+1))
            for d,s,t,rk in zip(data.target_deadhead, preferred, data.target_service, ranks)]
    attempt(wide, min(95., max(0., (deadline-time.monotonic()) * .55)),
            dead_soc=dead_bound, last_service=True, force_service=upper, all_full=True)
    if certified():
        return
    center = np.bincount([rec[1] for rec in best_sol[0]], minlength=data.routes)
    center = np.maximum(center, np.minimum(preferred+data.target_deadhead, data.max_departures))
    attempt([list(range(max(0,int(n)-2), min(data.max_departures,int(n)+2)+1)) for n in center],
            deadline-time.monotonic()-1., dead_soc=dead_bound, bin_width=.5)
    certified()


if __name__ == '__main__':
    main()
