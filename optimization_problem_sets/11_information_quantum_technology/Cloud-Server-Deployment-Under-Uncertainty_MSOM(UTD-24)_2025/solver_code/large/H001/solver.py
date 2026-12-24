import base64
import io
import json
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

for variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[variable] = '1'

import gurobipy as gp
import numpy as np
from scipy import sparse as sp
from scipy.optimize._highspy._core import (
    _Highs, HighsLp, HighsModelStatus, MatrixFormat,
)

INF = np.inf
GRB = gp.GRB


def log(*args):
    print(*args, flush=True)


def high_model(matrix, cost, lb, ub, rowlb, rowub, presolve='off', solver='simplex'):
    matrix = matrix.tocsc()
    model = _Highs()
    model.setOptionValue('output_flag', False)
    model.setOptionValue('threads', 1)
    model.setOptionValue('solver', solver)
    model.setOptionValue('presolve', presolve)
    problem = HighsLp()
    problem.num_row_, problem.num_col_ = matrix.shape
    problem.col_cost_ = cost
    problem.col_lower_, problem.col_upper_ = lb, ub
    problem.row_lower_, problem.row_upper_ = rowlb, rowub
    problem.a_matrix_.format_ = MatrixFormat.kColwise
    problem.a_matrix_.start_ = matrix.indptr
    problem.a_matrix_.index_ = matrix.indices
    problem.a_matrix_.value_ = matrix.data
    model.passModel(problem)
    return model


def cvar(expense, mass):
    threshold = float(np.partition(expense, len(expense) - int(np.ceil(mass)))[len(expense) - int(np.ceil(mass))])
    excess = np.maximum(expense - threshold, 0.0)
    return threshold + float(np.sum(excess)) / mass, threshold, excess


class Data:
    def __init__(self, path):
        config = json.loads(path.read_text())
        with np.load(path.parent / config['data_file'], allow_pickle=False) as archive:
            self.__dict__.update({key: archive[key] for key in archive.files})
        self.nl, self.ns = self.free.size, self.inventory.size
        self.ng, self.nt = self.throughput.shape
        self.ne, self.nlate = config['early'], config['late']
        self.nsc, self.nd, self.nc = self.new_center.shape
        self.nw = self.new_supplier.shape[-1]
        self.mass = (1 - config['alpha']) * self.nsc
        self.nres = self.nl + self.ns + self.ng * self.nlate
        self.base = np.r_[self.free, self.inventory, self.throughput[:, self.ne:].ravel()].astype(float)
        self.known_constant = self.known_penalty.sum()
        self.new_constant = self.new_penalty.sum(axis=1)
        self.known = Assignment(self, None)


class Assignment:
    def __init__(self, data, scenario):
        known = scenario is None
        prefix = 'known' if known else 'new'
        index = 0 if known else scenario
        self.center, self.vendor, dock, penalty, ship = (
            getattr(data, prefix + '_' + kind)[index]
            for kind in ('center', 'supplier', 'dock', 'penalty', 'ship')
        )
        orders, self.nc = self.center.shape
        self.orders, self.nt, self.nw = orders, dock.shape[-1], self.vendor.shape[-1]
        self.nz, self.nship = orders * self.nc * self.nt, self.vendor.size
        self.total = self.nz + self.nship
        count = data.nres
        center = np.repeat(self.center.ravel().astype(np.int32), self.nt)
        date = np.tile(np.arange(self.nt, dtype=np.int32), orders * self.nc)
        group = data.groups[center]
        place_cost = np.broadcast_to((dock - penalty[:, None])[:, None, :], (orders, self.nc, self.nt)).ravel()
        self.cost = np.r_[place_cost, ship.ravel()]
        nres = count + (data.nl + data.ng * data.ne if known else 0)
        known_early = date < data.ne if known else np.zeros(self.nz, dtype=bool)
        latedate = date - data.ne if known else date
        group_rows = np.where(known_early[:, None], count + data.nl + group * data.ne + date[:, None],
                              data.nl + data.ns + group * data.nlate + latedate[:, None])
        self.zresources = np.column_stack([center, group_rows]).astype(np.int32)
        self.wresources = data.nl + self.vendor.ravel().astype(np.int32)
        zcols = np.arange(self.nz, dtype=np.int32)
        wcols = np.arange(self.nz, self.total, dtype=np.int32)
        zorder = np.repeat(np.arange(orders, dtype=np.int32), self.nc * self.nt)
        worder = np.repeat(np.arange(orders, dtype=np.int32), self.nw)
        row = np.r_[self.zresources.T.ravel(), self.wresources, center[known_early] + count,
                    nres + zorder, nres + worder, nres + orders + zorder]
        col = np.r_[np.tile(zcols, self.zresources.shape[1]), wcols, zcols[known_early], zcols, wcols, zcols]
        coef = np.ones(row.size)
        coef[-(self.nz + self.nship):-self.nz] = -1
        self.matrix = sp.csc_matrix((coef, (row, col)), shape=(nres + 2 * orders, self.total))
        self.low = np.r_[np.full(nres, -INF), np.zeros(orders), np.full(orders, -INF)]
        self.high = np.r_[np.zeros(nres + orders), np.ones(orders)]
        self.nres = nres
        if not known:
            self.zr = self.zresources.reshape(orders, self.nc * self.nt, -1)
            self.wr = self.wresources.reshape(orders, self.nw)
            self.zcost = place_cost.reshape(orders, self.nc * self.nt)
            self.wcost = ship
            self.profit = -self.zcost.min(axis=1) - self.wcost.min(axis=1)
        else:
            self.high[count:nres] = np.r_[data.free, data.throughput[:, :data.ne].ravel()]

    def round(self, values, resources, dual=None):
        zrel = values[:self.nz].reshape(self.orders, -1)
        wrel = values[self.nz:].reshape(self.orders, -1)
        zsel = zrel.argmax(axis=1)
        wsel = wrel.argmax(axis=1)
        order = np.arange(self.orders)
        both = (zrel[order, zsel] > 1 - 1e-6) & (wrel[order, wsel] > 1 - 1e-6)
        best = np.zeros(self.total, dtype=np.uint8)
        best[order[both] * zrel.shape[1] + zsel[both]] = 1
        best[self.nz + order[both] * wrel.shape[1] + wsel[both]] = 1
        residual = resources.astype(np.int32) - np.bincount(
            np.r_[self.zr[order[both], zsel[both]].ravel(), self.wr[order[both], wsel[both]]], minlength=self.nres
        )
        if np.any(residual < 0):
            best.fill(0)
            residual = resources.astype(np.int32).copy()
            both.fill(False)
        canz = (residual[self.zr] > 0).all(axis=2)
        canw = residual[self.wr] > 0
        todo = np.flatnonzero(~both & canz.any(axis=1) & canw.any(axis=1))
        if not todo.size:
            return best
        priority = (zrel[todo].sum(axis=1) > 1e-6) * 120 + self.profit[todo]
        if dual is None:
            scaledzcost, scaledwcost = self.zcost, self.wcost
        else:
            scaledzcost = self.zcost - 0.45 * dual[self.zr].sum(axis=2)
            scaledwcost = self.wcost - 0.45 * dual[self.wr]
        for request in todo[np.argsort(-priority)]:
            canplace = (residual[self.zr[request]] > 0).all(axis=1)
            canbuy = residual[self.wr[request]] > 0
            if not canplace.any() or not canbuy.any():
                continue
            place = np.where(canplace, scaledzcost[request], INF).argmin()
            buy = np.where(canbuy, scaledwcost[request], INF).argmin()
            if self.zcost[request, place] + self.wcost[request, buy] < 0:
                best[request * zrel.shape[1] + place] = 1
                best[self.nz + request * wrel.shape[1] + buy] = 1
                residual[self.zr[request, place]] -= 1
                residual[self.wr[request, buy]] -= 1
        return best


class Recourse:
    def __init__(self, data):
        self.data = data
        self.assign = [None] * data.nsc
        self.models = [None] * data.nsc
        self.executor = ThreadPoolExecutor(max_workers=2)
        self.prev = np.full((data.nsc, data.nres), np.inf)
        self.usage = np.zeros((data.nsc, data.nres))
        self.values = np.full(data.nsc, INF)
        self.refs = []
        self.max_saving = np.maximum(0.0, data.new_penalty - data.new_dock.min(axis=2) - data.new_ship.min(axis=2)).max(axis=1)

    def evaluate(self, resources, deadline, save_solution=False, lower_planes=None):
        data = self.data
        prices = np.empty((data.nsc, data.nres))
        values = np.empty(data.nsc)
        all_round = np.zeros((data.nsc, data.nd * (data.nc * data.nlate + data.nw)), np.uint8) if save_solution else None
        rhs_values = resources.tolist()
        changed_rows = abs(self.prev - resources) > 1e-8
        skip = np.zeros(data.nsc, dtype=bool)
        if lower_planes is not None and not save_solution and np.all(np.isfinite(self.values)):
            lower, planes = lower_planes
            floor = cvar(lower, data.mass)[1] - 0.01
            upper = np.full(data.nsc, INF)
            for prev_cost, usage in [*self.refs, (self.values, self.usage)]:
                bound = prev_cost + self.max_saving * np.maximum(usage - resources, 0.0).sum(axis=1)
                np.minimum(upper, bound, out=upper)
            skip = upper < floor
            values[skip] = lower[skip].astype(np.float64) - 0.005
            prices[skip] = planes[skip, 1:]
        def batch(begin, end):
            for scenario in range(begin, end):
                if scenario % 32 == 0 and time.monotonic() > deadline:
                    return False
                if skip[scenario]:
                    continue
                if self.models[scenario] is None:
                    assign = Assignment(data, scenario)
                    assign.high[:data.nres] = resources
                    model = high_model(assign.matrix, assign.cost, np.zeros(assign.total), np.full(assign.total, INF),
                                       assign.low, assign.high)
                    model.setOptionValue('simplex_strategy', 4)
                    self.assign[scenario] = assign
                    self.models[scenario] = model
                else:
                    assign = self.assign[scenario]
                    model = self.models[scenario]
                    for rid in np.flatnonzero(changed_rows[scenario]).tolist():
                        model.changeRowBounds(rid, -INF, rhs_values[rid])
                    assign.high[:data.nres] = resources
                model.run()
                model.setOptionValue('simplex_strategy', 1)
                model.setOptionValue('simplex_dual_edge_weight_strategy', 1)
                if model.getModelStatus() != HighsModelStatus.kOptimal:
                    raise RuntimeError('Unexpected recourse LP status: ' + str(model.getModelStatus()))
                result = model.getSolution()
                prices[scenario] = result.row_dual[:data.nres]
                values[scenario] = model.getObjectiveValue() + data.new_constant[scenario]
                self.prev[scenario] = resources
                self.usage[scenario] = result.row_value[:data.nres]
                self.values[scenario] = values[scenario]
                if save_solution:
                    original = np.asarray(result.col_value)
                    if np.max(abs(original - np.rint(original))) < 1e-6:
                        all_round[scenario] = np.rint(original).astype(np.uint8)
                    else:
                        all_round[scenario] = assign.round(original, resources, prices[scenario])
            return True

        half = data.nsc // 2
        pending = self.executor.submit(batch, 0, half)
        finished = batch(half, data.nsc)
        if not pending.result() or not finished:
            return None
        self.refs.append((self.values.copy(), self.usage.copy()))
        if len(self.refs) > 5:
            self.refs.pop(0)
        return values, prices, all_round

    def polish(self, schedule, lp_values, resources, until, env, emit):
        data = self.data
        costs = self.expense(schedule)
        order = np.argsort(-costs)
        gaps = costs - lp_values
        threshold = cvar(lp_values, data.mass)[1]
        pool = order[(gaps[order] > 1e-5) & (costs[order] >= threshold - 1e-6)]
        if not pool.size:
            return schedule, costs
        min_gap = np.zeros(data.nsc)
        for stage in range(4):
            order = pool[np.argsort(-np.minimum(gaps[pool], np.maximum(costs[pool] - threshold, 0.0)))]
            for location, scenario in enumerate(order):
                left = until - time.monotonic()
                if left < 0.15:
                    emit(schedule)
                    return schedule, costs
                if costs[scenario] < threshold + 1e-6 or gaps[scenario] - min_gap[scenario] < 0.00002:
                    continue
                assign = self.assign[scenario]
                solution = self.models[scenario].getSolution()
                rc = np.asarray(solution.col_dual)
                bounds = gaps[scenario]
                take = (rc <= bounds + 0.01) | (schedule[scenario] > 0)
                if take.sum() > 1990:
                    take[:] = False
                    take[np.argsort(rc)[:1750]] = True
                    take |= schedule[scenario] > 0
                if take.sum() > 2000:
                    continue
                start = schedule[scenario, take]
                with gp.Model(env=env) as model:
                    model.Params.Threads = 1
                    model.Params.TimeLimit = min(left - 0.02, (0.08, 0.20, 0.6, 1.8)[stage],
                                                 max(0.025, left / max(2, len(order) - location) * 1.8))
                    model.Params.MIPGap = 0
                    model.Params.MIPGapAbs = 0.00001
                    model.Params.Cuts = 1 if stage > 0 else 0
                    model.Params.Heuristics = 0.1
                    decision = model.addMVar(start.size, vtype=GRB.BINARY, obj=assign.cost[take])
                    matrix = assign.matrix[:, take].tocsr()
                    row_eq = assign.low == assign.high
                    model.addMConstr(matrix[row_eq], decision, '=', assign.high[row_eq])
                    model.addMConstr(matrix[~row_eq], decision, '<', assign.high[~row_eq])
                    decision.Start = start.astype(float)
                    model.optimize()
                    val_lp = lp_values[scenario] - data.new_constant[scenario]
                    if np.all(take | (rc > bounds + 0.01)) and np.isfinite(model.ObjBound):
                        min_gap[scenario] = max(min_gap[scenario], model.ObjBound - val_lp)
                    if model.SolCount and model.ObjVal < assign.cost[take] @ start - 1e-7:
                        schedule[scenario, take] = np.rint(decision.X).astype(np.uint8)
                        costs[scenario] = data.new_constant[scenario] + assign.cost @ schedule[scenario]
                        gaps[scenario] = costs[scenario] - lp_values[scenario]
                if location % 64 == 63:
                    emit(schedule)
            emit(schedule)
            if not np.any((costs[pool] > threshold + 1e-6) & (gaps[pool] - min_gap[pool] > 0.00002)):
                break
        return schedule, costs

    def expense(self, schedule):
        data = self.data
        return data.new_constant + np.fromiter((assign.cost @ row for assign, row in zip(self.assign, schedule)),
                                               float, count=data.nsc)


class FirstStage:
    def __init__(self, data):
        self.data = data
        assign = data.known
        self.nc = data.nl + assign.total
        resource_use = sp.hstack([-sp.eye(data.nres, data.nl), assign.matrix[:data.nres]], format='csr')
        known_limits = sp.hstack([sp.csr_matrix((assign.matrix.shape[0] - data.nres, data.nl)),
                                 assign.matrix[data.nres:]], format='csr')
        self.use = resource_use
        self.design = sp.vstack([resource_use, known_limits], format='csr')
        self.lower = np.r_[data.base, assign.low[data.nres:]]
        self.upper = np.r_[data.base, assign.high[data.nres:]]
        self.nres = data.nres
        self.ngroup = min(24, max(1, data.nsc // 24))
        self.start_eta = self.nc + self.nres
        self.start_group = self.start_eta + 1
        self.dim = self.start_group + self.ngroup
        self.base_matrix = sp.hstack([self.design, sp.eye(self.design.shape[0], self.nres),
                                     sp.csr_matrix((self.design.shape[0], 1 + self.ngroup))], format='csr')
        self.cost_design = np.r_[data.build_cost, assign.cost]
        self.lb = np.zeros(self.dim)
        self.ub = np.r_[data.expansion, np.ones(assign.total), data.free + data.expansion,
                        data.base[data.nl:], INF, np.full(self.ngroup, INF)]
        self.lb[self.start_eta] = 0
        self.cost = np.r_[self.cost_design, np.zeros(self.nres), 1.0, np.ones(self.ngroup)]
        self.groups = None
        self.cuts = []
        self.pool = []
        self.allocate = np.arange(self.nc, self.start_eta, dtype=np.int32)
        self.model = None

    def start(self, first_values):
        self.groups = np.array_split(np.argsort(first_values), self.ngroup)
        self.cost[self.start_group:] = [len(group) / self.data.mass for group in self.groups]
        self.model = high_model(self.base_matrix, self.cost, self.lb, self.ub, self.lower, self.upper)

    def starter(self, env):
        data = self.data
        estimate = np.r_[np.full(data.nl, -18.5), np.full(data.ns, -1.5), np.full(data.ng * data.nlate, -5.0)]
        target = np.r_[np.full(data.nl, 8), np.full(data.ns, 11), data.base[data.nl + data.ns:] - 2].astype(float)
        individual = self.cost_design - self.use.T @ estimate
        assign = data.known
        place = individual[data.nl:data.nl + assign.nz].reshape(assign.orders, -1)
        ship = individual[data.nl + assign.nz:].reshape(assign.orders, -1)
        use = np.r_[np.ones(data.nl, dtype=bool),
                    (place + ship.min(axis=1)[:, None] < 0).ravel(),
                    (ship + place.min(axis=1)[:, None] < 0).ravel()]
        with gp.Model(env=env) as model:
            model.Params.MIPGapAbs = 0.3
            model.Params.TimeLimit = 5.0
            design = model.addMVar(int(use.sum()), lb=0, ub=self.ub[:self.nc][use], obj=individual[use], vtype=GRB.INTEGER)
            short = model.addMVar(self.nres, lb=0, obj=np.r_[np.full(data.nl, 16.5), np.full(data.ns, 3),
                                                            np.full(data.ng * data.nlate, 7)])
            eq = self.lower == self.upper
            eq[:self.nres] = False
            upper = (self.lower < self.upper)
            upper[:self.nres] = True
            model.addMConstr(self.design[eq][:, use], design, '=', self.upper[eq])
            model.addMConstr(self.design[upper][:, use], design, '<', self.upper[upper])
            model.addConstr(self.use[:, use] @ design - short <= data.base - target)
            model.optimize()
            result = np.zeros(self.nc)
            if model.SolCount:
                result[use] = np.rint(design.X)
            return result

    def add_planes(self, resources, values, duals):
        item = np.column_stack([values - duals @ resources, duals])
        self.pool.append(item)

    def oracle(self, resources):
        top = None
        argtop = None
        coordinates = np.r_[1.0, resources]
        for index, plane in enumerate(self.pool):
            values = plane @ coordinates
            if top is None:
                top = values
                argtop = np.zeros(self.data.nsc, dtype=np.int32)
            else:
                better = values > top
                top[better] = values[better]
                argtop[better] = index
        selected = np.empty((self.data.nsc, self.nres + 1))
        for index in np.unique(argtop):
            mask = argtop == index
            selected[mask] = self.pool[index][mask]
        return top, selected

    def separate(self, point, exact=None, full=False):
        resources, eta = point[self.allocate], point[self.start_eta]
        if exact is None:
            values, planes = self.oracle(resources)
        else:
            values = exact[0]
            planes = np.column_stack((values - exact[1] @ resources, exact[1]))
        cutset = []
        group_excess = np.zeros(self.ngroup)
        for idx, group in enumerate(self.groups):
            vals = values[group]
            avg = np.maximum(vals - eta, 0).mean()
            group_excess[idx] = avg
            if not full and avg <= point[self.start_group + idx] + 0.0003:
                continue
            active = group[vals > eta + 1e-7]
            if active.size == 0:
                continue
            co = planes[active].sum(axis=0) / len(group)
            coeff = np.r_[co[1:], -active.size / len(group), -1.0]
            cutset.append((idx, coeff, -co[0] + (1e-8 if exact is None else 0.0)))
        return cutset, group_excess

    def store(self, cuts, add_lp=True):
        if not cuts:
            return
        self.cuts.extend(cuts)
        if add_lp:
            cols = np.array([np.r_[self.allocate, self.start_eta, self.start_group + idx] for idx, _, _ in cuts],
                            dtype=np.int32).ravel()
            rows = np.arange(len(cuts), dtype=np.int32) * (self.nres + 2)
            values = np.asarray([coef for _, coef, _ in cuts]).ravel()
            self.model.addRows(len(cuts), np.full(len(cuts), -INF), np.array([rhs for _, _, rhs in cuts]),
                               values.size, rows, cols, values)

    def initial_cuts(self, design, resources, eval_result):
        values, dual, _ = eval_result
        self.add_planes(resources, values, dual)
        eta = cvar(values, self.data.mass)[1]
        for offset in (-180, -90, -45, -20, 0, 20, 45, 90, 180):
            pt = np.r_[design, resources, eta + offset, np.zeros(self.ngroup)]
            self.store(self.separate(pt, eval_result, full=True)[0])

    def sample(self, recourse, values, seconds, size=None, debug=False):
        data = self.data
        size = size if size is not None else min(26, max(9, round(seconds * 0.9)))
        order = np.argsort(values)[-max(size, int(np.ceil(data.mass))):]
        rng = np.random.default_rng(921158)
        scenarios = [int(rng.choice(block)) for block in np.array_split(order, size)]
        dimension = self.start_eta
        row_sc = []
        left_blocks = [self.base_matrix[:, :dimension]]
        right_blocks = []
        lower_rows, upper_rows = [self.lower], [self.upper]
        cost = [self.cost[:dimension]]
        for scenario in scenarios:
            assign = recourse.assign[scenario]
            left_blocks.append(sp.hstack([sp.csr_matrix((assign.matrix.shape[0], self.nc)),
                                          -sp.eye(assign.matrix.shape[0], self.nres)], format='csr'))
            right_blocks.append(assign.matrix)
            lower_rows.append(assign.low)
            upper_rows.append(np.r_[np.zeros(self.nres), assign.high[self.nres:]])
            cost.append(assign.cost / len(scenarios))
            row_sc.append(assign.total)
        right = sp.vstack([sp.csr_matrix((self.base_matrix.shape[0], sum(row_sc))),
                           sp.block_diag(right_blocks, format='csr')], format='csr')
        matrix = sp.hstack([sp.vstack(left_blocks, format='csr'), right], format='csc')
        model = high_model(matrix, np.concatenate(cost), np.r_[self.lb[:dimension], np.zeros(sum(row_sc))],
                           np.r_[self.ub[:dimension], np.full(sum(row_sc), INF)],
                           np.concatenate(lower_rows), np.concatenate(upper_rows), presolve='on', solver='ipm')
        model.setOptionValue('run_crossover', 'off')
        model.setOptionValue('ipm_optimality_tolerance', 5e-7)
        model.setOptionValue('time_limit', seconds)
        if debug:
            model.setOptionValue('output_flag', True)
        model.run()
        solution = model.getSolution()
        if model.getModelStatus() != HighsModelStatus.kOptimal:
            info = model.getInfo()
            if not solution.value_valid or info.max_primal_infeasibility > 0.0005:
                log(f'Sample LP status {model.getModelStatus()}, primal infeasibility {info.max_primal_infeasibility:.3g}')
                return None
        result = np.asarray(solution.col_value[:dimension])
        design = result[:self.nc]
        return design, np.maximum(self.data.base - self.use @ design, 0)

    def lp(self, center, radius, center_eta, until):
        subset = np.r_[self.allocate, np.int32(self.start_eta)].astype(np.int32)
        if center is not None:
            width = radius * np.r_[np.ones(self.data.nl), np.full(self.data.ns, 1.2),
                                    np.full(self.nres - self.data.nl - self.data.ns, 1.1)]
            width = np.r_[width, 75 * radius + 15]
            central = np.r_[center, center_eta]
            lower = np.maximum(self.lb[subset], central - width)
            upper = np.minimum(self.ub[subset], central + width)
        else:
            lower, upper = self.lb[subset], self.ub[subset]
        self.model.changeColsBounds(len(subset), subset, lower, upper)
        for _ in range(35):
            self.model.setOptionValue('time_limit', max(0.07, until - time.monotonic()))
            self.model.run()
            if self.model.getModelStatus() != HighsModelStatus.kOptimal:
                return None
            sol = self.model.getSolution()
            vec = np.asarray(sol.col_value)
            bound = self.model.getObjectiveValue()
            cuts, _ = self.separate(vec)
            if not cuts or time.monotonic() > until:
                return vec, np.asarray(sol.col_dual), bound
            self.store(cuts)
        return vec, np.asarray(sol.col_dual), bound

    def integer(self, hint, reduced, center, radius, eta, limit, env, variant=0, nsol=3, backup=None):
        data = self.data
        fixed_in = hint > 0.00001
        if backup is not None:
            fixed_in |= backup > 0.00001
        fixed_in[:data.nl] = True
        max_columns = 1998 - (self.dim - self.nc) - self.nres
        threshold = (11, 23, 40, 15)[variant % 4]
        use = (reduced[:self.nc] < threshold) | fixed_in
        if use.sum() > max_columns:
            ranked = np.argsort(np.where(fixed_in, -INF, reduced[:self.nc]), kind='stable')
            use[:] = False
            use[ranked[:max_columns]] = True
        picked = np.r_[use, np.ones(self.dim - self.nc, dtype=bool)]
        design_idx = np.flatnonzero(use)
        nfirst = len(design_idx)
        rstart = nfirst
        estart = rstart + self.nres
        gstart = estart + 1
        lower, upper = self.lb[picked].copy(), self.ub[picked].copy()
        if radius is not None:
            factor = np.r_[np.ones(data.nl), np.full(data.ns, 1.25), np.full(self.nres - data.nl - data.ns, 1.25)]
            lower[rstart:estart] = np.maximum(lower[rstart:estart], np.ceil(center - radius * factor - 1e-7))
            upper[rstart:estart] = np.minimum(upper[rstart:estart], np.floor(center + radius * factor + 1e-7))
        group_number = np.asarray([group for group, _, _ in self.cuts])
        coeff = np.asarray([coef for _, coef, _ in self.cuts])
        rhs = np.asarray([val for _, _, val in self.cuts])
        reduced_cutset = []
        if len(rhs) > 1480:
            evaluate = coeff[:, :-1] @ np.r_[center, eta] - rhs
            for group in range(self.ngroup):
                indices = np.flatnonzero(group_number == group)
                quota = 1460 // self.ngroup
                if len(indices) > quota:
                    recent = min(12, quota // 3)
                    older = indices[:-recent]
                    ranked = np.argsort(evaluate[older])[-(quota - recent):]
                    indices = np.r_[older[ranked], indices[-recent:]]
                reduced_cutset.extend(indices.tolist())
            group_number, coeff, rhs = group_number[reduced_cutset], coeff[reduced_cutset], rhs[reduced_cutset]
        ncuts = len(rhs)
        col = np.column_stack([np.broadcast_to(np.arange(rstart, gstart), (ncuts, gstart - rstart)),
                               gstart + group_number]).ravel()
        rows = np.repeat(np.arange(ncuts), coeff.shape[1])
        cut_matrix = sp.csr_matrix((coeff.ravel(), (rows, col)), shape=(ncuts, len(lower)))
        cut_matrix.eliminate_zeros()
        with gp.Model(env=env) as model:
            model.Params.TimeLimit = limit
            model.Params.MIPGap = 0
            model.Params.MIPGapAbs = 0.05
            model.Params.Heuristics = 0.17
            model.Params.Seed = 31 + variant
            model.Params.Cuts = 1
            model.Params.PoolSolutions = max(nsol, 8)
            model.Params.MIPFocus = 1 if variant % 5 == 3 else 0
            cost = self.cost[picked].copy()
            decision = model.addMVar(len(lower), lb=lower, ub=upper, obj=cost)
            decision[:nfirst].VType = GRB.INTEGER
            root = self.base_matrix[:, picked]
            eq = self.lower == self.upper
            model.addMConstr(root[eq], decision, '=', self.upper[eq])
            model.addMConstr(root[~eq], decision, '<', self.upper[~eq])
            model.addMConstr(cut_matrix, decision, '<', rhs)
            dev = model.addMVar(self.nres, lb=0, obj=(0.08, 0.28, 0.02, 0.45)[variant % 4])
            model.addConstr(dev >= decision[rstart:estart] - center)
            model.addConstr(dev >= center - decision[rstart:estart])
            start_design = hint if np.max(abs(hint - np.rint(hint))) < 1e-6 else backup
            if start_design is not None:
                decision[:nfirst].Start = start_design[use]
            model.optimize()
            status = model.Status
            if not model.SolCount:
                return [], status
            seen = set()
            result = []
            for slot in range(model.SolCount):
                model.Params.SolutionNumber = slot
                values = decision.Xn
                full = np.zeros(self.dim)
                full[picked] = values
                full[:self.nc] = np.rint(full[:self.nc])
                full[self.allocate] = np.rint(data.base - self.use @ full[:self.nc])
                key = full[self.allocate].astype(np.int16).tobytes()
                if key not in seen:
                    result.append(full)
                    seen.add(key)
                if len(result) >= nsol:
                    break
            return result, status


class Incumbent:
    def __init__(self, data, first, outfile):
        self.data, self.first, self.outfile = data, first, outfile
        self.best = INF

    def export(self, design, schedule):
        data, first = self.data, self.first
        extra = np.rint(design[:data.nl]).astype(np.int32)
        known = np.rint(design[data.nl:]).astype(np.uint8)
        remaining = data.base - first.use @ design
        known_z = known[:data.known.nz].reshape(1, *data.known_center.shape[1:], data.nt)
        known_w = known[data.known.nz:].reshape(data.known_supplier.shape)
        new_z = schedule[:, :data.nd * data.nc * data.nlate].reshape(*data.new_center.shape, data.nlate)
        new_w = schedule[:, data.nd * data.nc * data.nlate:].reshape(data.new_supplier.shape)
        assert np.all((extra >= 0) & (extra <= data.expansion))
        assert np.all((known <= 1) & (known >= 0)) and np.max(schedule) <= 1
        assert np.all(remaining >= -1e-6)
        activity = data.known.matrix @ known
        assert np.all(activity[data.nres:] <= data.known.high[data.nres:] + 1e-6)
        assert np.all(activity[data.nres:] >= data.known.low[data.nres:] - 1e-6)
        counts = new_z.sum(axis=(2, 3))
        assert np.all(counts == new_w.sum(axis=2)) and np.max(counts) <= 1
        selected_scenario, selected_order, selected_center, dates = np.nonzero(new_z)
        centers = data.new_center[selected_scenario, selected_order, selected_center]
        row_use = np.bincount(selected_scenario * data.nl + centers, minlength=data.nsc * data.nl).reshape(-1, data.nl)
        scenario, order, vendor = np.nonzero(new_w)
        vendors = data.new_supplier[scenario, order, vendor]
        stock_use = np.bincount(scenario * data.ns + vendors, minlength=data.nsc * data.ns).reshape(-1, data.ns)
        group_indices = (selected_scenario * data.ng * data.nlate + dates)[:, None] + data.groups[centers] * data.nlate
        throughput_use = np.bincount(group_indices.ravel(), minlength=data.nsc * data.ng * data.nlate).reshape(data.nsc, -1)
        assert np.all(np.column_stack((row_use, stock_use, throughput_use)) <= remaining + 1e-6)
        expenses = data.new_constant - np.sum(counts * data.new_penalty, axis=1)
        expenses += np.bincount(selected_scenario, data.new_dock[selected_scenario, selected_order, dates], minlength=data.nsc)
        expenses += np.bincount(scenario, data.new_ship[scenario, order, vendor], minlength=data.nsc)
        risk, eta, excess = cvar(expenses, data.mass)
        objective = float(data.known_constant + first.cost_design @ design + risk)
        if objective >= self.best - 1e-7:
            return objective
        packed = {key: np.packbits(value, bitorder='big') for key, value in (
            ('known_z', known_z), ('known_w', known_w), ('new_z', new_z), ('new_w', new_w))}
        payload = io.BytesIO()
        np.savez_compressed(payload, extra=extra, eta=np.float64(eta), excess=excess, **packed)
        filename = self.outfile.with_name(self.outfile.name + '.tmp')
        with filename.open('w') as stream:
            json.dump({'objective': objective, 'npz_base64': base64.b64encode(payload.getvalue()).decode('ascii')}, stream)
        os.replace(filename, self.outfile)
        self.best = objective
        log(f'Incumbent {objective:.6f} (eta {eta:.4f}, rows {extra.sum()}, served known {known_z.sum()})')
        return objective


def solve(path, output, start, budget):
    finish = start + budget - min(12.0, max(1.0, budget * 0.04))
    data = Data(path)
    first = FirstStage(data)
    incumbent = Incumbent(data, first, output)
    empty = np.zeros((data.nsc, data.nd * (data.nc * data.nlate + data.nw)), np.uint8)
    incumbent.export(np.zeros(first.nc), empty)
    env = gp.Env(empty=True)
    env.setParam('OutputFlag', 0)
    env.setParam('Threads', 1)
    env.start()
    design = first.starter(env)
    res = np.maximum(data.base - first.use @ design, 0)
    incumbent.export(design, empty)
    rec = Recourse(data)
    t0 = time.monotonic()
    ev = rec.evaluate(res, finish, save_solution=True)
    if ev is None:
        return
    full_pass = time.monotonic() - t0
    incumbent.export(design, ev[2])
    first.start(ev[0])
    first.initial_cuts(design, res, ev)
    risk, eta, _ = cvar(ev[0], data.mass)
    starter_cost = float(data.known_constant + first.cost_design @ design + risk)
    lp_best = (starter_cost, design, res, eta)
    int_best = (starter_cost, design, res, eta)
    integer_cache = {res.astype(np.int16).tobytes(): (risk, eta, starter_cost, design.copy(), res.copy())}
    log(f'Initial recourse in {full_pass:.1f}s; relaxation value {starter_cost:.4f}; residual {res.astype(int)}')
    smooth_pass = max(0.5, full_pass / 5)
    reduced = np.zeros(first.dim)
    lp_limit = min(finish, start + 0.51 * budget)
    if lp_limit - time.monotonic() > 2.8 * smooth_pass + 18:
        sample_limit = min(28.0, 0.1 * (lp_limit - time.monotonic()))
        t0 = time.monotonic()
        sampled = first.sample(rec, ev[0], sample_limit, size=11)
        if sampled is not None:
            sample_design, sample_res = sampled
            sampled_eval = rec.evaluate(sample_res, lp_limit)
            if sampled_eval is not None:
                risk, sample_eta, _ = cvar(sampled_eval[0], data.mass)
                val = data.known_constant + first.cost_design @ sample_design + risk
                first.initial_cuts(sample_design, sample_res, sampled_eval)
                if val < lp_best[0]:
                    lp_best = (val, sample_design, sample_res, sample_eta)
                log(f'Stratified sample warm start {val:.6f} in {time.monotonic() - t0:.1f}s')
        else:
            log(f'Stratified sample warm start unavailable after {time.monotonic() - t0:.1f}s')
    radius = 2.8
    last_improve = 0
    global_bound = -INF
    for iteration in range(125):
        if time.monotonic() + 1.25 * smooth_pass + 5.0 > lp_limit:
            break
        use_global = iteration % 13 == 12
        answer = first.lp(None if use_global else lp_best[2], radius, lp_best[3], lp_limit - 1.1 * smooth_pass)
        if answer is None:
            break
        point, reduced, bound = answer
        bound += data.known_constant
        if use_global:
            global_bound = max(global_bound, bound)
        res = np.maximum(point[first.allocate], 0)
        if not use_global and np.max(abs(res - lp_best[2])) < 0.0002 and lp_best[0] - bound < 0.04:
            answer = first.lp(None, radius, lp_best[3], lp_limit - 1.1 * smooth_pass)
            if answer is None:
                break
            point, reduced, bound = answer
            bound += data.known_constant
            global_bound = max(global_bound, bound)
            res = np.maximum(point[first.allocate], 0)
            use_global = True
        if lp_best[0] - global_bound < 0.19:
            break
        t0 = time.monotonic()
        ev = rec.evaluate(res, lp_limit, lower_planes=first.oracle(res))
        if ev is None:
            break
        smooth_pass = 0.75 * smooth_pass + 0.25 * (time.monotonic() - t0)
        risk, eta, _ = cvar(ev[0], data.mass)
        obj = data.known_constant + first.cost_design @ point[:first.nc] + risk
        first.add_planes(res, ev[0], ev[1])
        first.store(first.separate(point, ev, full=True)[0])
        if abs(point[first.start_eta] - eta) > 4:
            point[first.start_eta] = eta
            first.store(first.separate(point, ev, full=True)[0])
        if obj < lp_best[0] - 1e-4:
            improvement = lp_best[0] - obj
            lp_best = (obj, point[:first.nc].copy(), res.copy(), eta)
            last_improve = iteration
            if not use_global:
                radius = min(3.8, radius * (1.12 if improvement > 1 else 1.025))
        elif not use_global:
            radius = max(0.15, radius * 0.62)
        if iteration % 4 == 0 or use_global:
            log(f'LP {iteration}: evaluated {obj:.5f}; best {lp_best[0]:.5f}; lower {global_bound:.5f}; '
                f'model {bound:.5f}; radius {radius:.3f}; recourse {smooth_pass:.2f}s')
        if iteration - last_improve > 18 and (lp_best[0] - global_bound < 0.75 or radius <= 0.15):
            break
    log(f'LP phase over: relaxation incumbent {lp_best[0]:.5f}; lower bound {global_bound:.5f}')

    t0 = time.monotonic()
    remaining = finish - t0
    mip_until = finish - min(360.0, max(36.0, remaining * 0.30))
    if remaining < 47:
        mip_until = finish - max(6.0, remaining * 0.25)
    last_int_improve = -1
    base_radius = 1.5
    for iteration in range(120):
        remaining_mip = mip_until - time.monotonic()
        if remaining_mip < smooth_pass + 2:
            break
        around_lp = iteration < 3 or iteration % 5 == 4
        if iteration == 0 and not np.isfinite(global_bound) and len(first.pool) == 1:
            base_radius = 3.2
        central, eta = (lp_best[2], lp_best[3]) if around_lp else (int_best[2], int_best[3])
        radius_mip = base_radius if around_lp else (1.02 if iteration % 4 <= 1 else 2.02)
        if iteration % 9 == 8:
            radius_mip = 3.1
        if not np.all(np.isfinite(reduced)):
            reduced = np.nan_to_num(reduced, nan=0.0)
        mip_time = min(4.2 + 0.75 * iteration, 18.0, max(0.3, remaining_mip - smooth_pass))
        hint = lp_best[1] if around_lp else int_best[1]
        points, status = first.integer(hint, reduced, central, radius_mip, eta, mip_time, env, iteration, 8, backup=int_best[1])
        if not points:
            base_radius = min(6.0, base_radius + 0.6)
            log(f'MIP {iteration}: no candidate, status {status}')
            continue
        queue = []
        for point in points:
            resources = point[first.allocate]
            split = np.r_[point[:first.nc], resources, point[first.start_eta], point[first.start_group:]]
            cuts, _ = first.separate(split)
            first.store(cuts)
            lower_vals, _ = first.oracle(resources)
            lower_risk, center_eta, _ = cvar(lower_vals, data.mass)
            lower_obj = data.known_constant + first.cost_design @ point[:first.nc] + lower_risk
            key = resources.astype(np.int16).tobytes()
            if key in integer_cache:
                known_risk, exact_eta, old_obj, _, _ = integer_cache[key]
                val = data.known_constant + first.cost_design @ point[:first.nc] + known_risk
                if val < old_obj - 1e-6:
                    integer_cache[key] = (known_risk, exact_eta, val, point[:first.nc].copy(), resources.copy())
                if val < int_best[0] - 1e-6:
                    int_best = (val, point[:first.nc].copy(), resources.copy(), exact_eta)
                    last_int_improve = iteration
                continue
            queue.append((lower_obj, point))
        queue.sort(key=lambda pair: pair[0])
        evaluated = 0
        for predicted, point in queue:
            if evaluated >= (2 if iteration % 3 == 1 else 1) or time.monotonic() + smooth_pass > mip_until:
                break
            if predicted > int_best[0] + max(6.0, 45.0 / (iteration + 1)) and iteration > 1:
                break
            resources = point[first.allocate]
            if not np.all(resources >= 0):
                continue
            t0 = time.monotonic()
            ev = rec.evaluate(resources, mip_until, lower_planes=first.oracle(resources))
            if ev is None:
                break
            smooth_pass = 0.75 * smooth_pass + 0.25 * (time.monotonic() - t0)
            evaluated += 1
            risk, eta, _ = cvar(ev[0], data.mass)
            first.add_planes(resources, ev[0], ev[1])
            first.store(first.separate(point, ev, full=True)[0])
            point[first.start_eta] = eta
            first.store(first.separate(point, ev, full=True)[0])
            val = data.known_constant + first.cost_design @ point[:first.nc] + risk
            integer_cache[resources.astype(np.int16).tobytes()] = (risk, eta, val, point[:first.nc].copy(), resources.copy())
            log(f'MIP {iteration}: lower prediction {predicted:.5f}; exact LP {val:.5f}; best {min(val, int_best[0]):.5f}')
            if val < int_best[0] - 1e-6:
                int_best = (val, point[:first.nc].copy(), resources.copy(), eta)
                last_int_improve = iteration
        if evaluated == 0 and iteration % 4 == 0:
            log(f'MIP {iteration}: searched {len(points)} first stages, no promising new reserves')
        if int_best[0] - global_bound < 0.02:
            break
        if iteration >= 17 and iteration - last_int_improve >= 17:
            if int_best[0] - lp_best[0] < 4 or iteration >= 36:
                break

    candidates = sorted(integer_cache.values(), key=lambda item: item[2])
    log(f'Polishing recourse; best first-stage relaxation score {int_best[0]:.5f}; {len(candidates)} candidates')
    for index, (_, _, value, design, resources) in enumerate(candidates[:6]):
        available = finish - time.monotonic()
        if available < smooth_pass + 2 or value >= incumbent.best - 1e-5:
            break
        ev = rec.evaluate(resources, finish, save_solution=True)
        if ev is None:
            break
        incumbent.export(design, ev[2])
        closest = sum(entry[2] < value + 2.5 for entry in candidates[index + 1:])
        span = available if closest == 0 else (0.58 if index == 0 else 0.72) * available
        log(f'Polishing candidate {index}, score floor {value:.5f}, allowance {span:.1f}s')
        rec.polish(ev[2], ev[0], resources, min(finish, time.monotonic() + span - 1), env,
                   lambda schedule: incumbent.export(design, schedule))
    log(f'Final objective {incumbent.best:.8f}; elapsed {time.monotonic() - start:.1f}s')


if __name__ == '__main__':
    start_time = time.monotonic()
    time_budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    solve(Path(sys.argv[1]), Path(sys.argv[2]), start_time, time_budget)
