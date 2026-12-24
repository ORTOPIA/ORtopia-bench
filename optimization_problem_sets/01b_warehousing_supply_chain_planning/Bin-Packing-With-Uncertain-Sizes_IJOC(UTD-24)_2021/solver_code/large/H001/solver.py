import os
import sys
import time

START = time.monotonic()
if __name__ == '__main__':
    SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for thread_variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[thread_variable] = '1'

import base64
import io
import itertools
import json
import warnings
from pathlib import Path
from typing import NamedTuple

import numpy as np
from scipy import sparse
from scipy.optimize import Bounds, LinearConstraint, OptimizeWarning, linprog, milp, minimize


class State(NamedTuple):
    cost: float
    opened: np.ndarray
    modes: np.ndarray
    price: np.ndarray
    loads: np.ndarray
    error: float


class Solver:
    def __init__(self, source, destination, deadline):
        self.deadline = deadline
        self.destination = Path(destination)
        source = Path(source)
        config = json.loads(source.read_text())
        with np.load(source.parent / config['data_file'], allow_pickle=False) as arrays:
            self.sz = arrays['size']
            self.prob = arrays['probability']
            self.opening = arrays['opening']
            self.quote = arrays['quote']
            self.cap = arrays['capacity']
        self.eps = config['epsilon']
        self.count, self.bins = self.quote.shape
        self.scenarios = len(self.prob)
        self.items = np.arange(self.count)
        self.bin_ids = np.arange(self.bins)
        self.size = np.ascontiguousarray(self.sz.T, dtype=np.float64) / 16.
        self.size_f = self.size.astype('f')
        self.quote_f = self.quote.astype('f')
        self.cap_f = self.cap / 16.
        self.total_size = self.sz.sum(axis=1)
        self.rng = np.random.default_rng(211091)
        self.best_cost = float('inf')
        self.best_assign = None
        self.best_state = None
        self.all_open = np.ones(self.bins, dtype=bool)
        bitset = (np.arange(1 << self.scenarios)[:, None] & (1 << np.arange(self.scenarios))) != 0
        violation_prob = bitset @ self.prob
        maximal = (violation_prob <= self.eps + 1.e-12) & np.all(
            bitset | (violation_prob[:, None] + self.prob > self.eps + 1.e-12), axis=1)
        self.cert = np.ascontiguousarray(~bitset[maximal])
        self.mode_count = len(self.cert)
        self.all_cert = np.vstack((self.cert, np.ones((1, self.scenarios), dtype=bool)))
        self.safe_mode = np.argmin(np.where(self.cert, self.total_size, 0).max(axis=1))
        self.pool = {}
        self.explored_edges = set()
        self.examined = {}
        self.cut_masks = None
        self.cut_bounds = None
        self.cut_seen = set()
        self.global_seen = set()
        self.sampled_openings = {}
        self.ranking_cache = None

    def left(self):
        return self.deadline - time.monotonic()

    def log(self, *message):
        print(f'{time.monotonic()-START:7.2f}', *message, flush=True)

    def loads(self, assignment):
        return np.array([np.bincount(assignment, weights=row, minlength=self.bins)
                         for row in self.sz], dtype=np.int64).T

    def save(self, assignment, opened, state=None):
        if assignment is None or np.any(assignment < 0) or not opened[assignment].all():
            return False
        satisfied = (self.loads(assignment) <= self.cap[:, None]).T.copy()
        reliability = self.prob @ satisfied
        if not (reliability >= 1. - self.eps - 1.e-12).all():
            return False
        cost = float(self.opening @ opened + self.quote[self.items, assignment].sum())
        if cost >= self.best_cost - 1.e-8:
            return False
        archive = io.BytesIO()
        np.savez_compressed(archive, opened=opened.astype(bool), assignment=assignment.astype(np.int16),
                            satisfied=satisfied)
        tmp = self.destination.with_name(self.destination.name + '.tmp')
        with tmp.open('w') as handle:
            json.dump({'npz_base64': base64.b64encode(archive.getvalue()).decode('ascii'),
                       'objective': cost}, handle, separators=(',', ':'))
        os.replace(tmp, self.destination)
        self.best_cost, self.best_assign, self.best_state = cost, assignment.copy(), state
        self.log('incumbent', f'{cost:.8f}', 'closed', self.bin_ids[~opened].tolist(),
                 'min-cert', f'{reliability.min():.5f}')
        return True

    def fallback(self):
        assignment = self.quote.argmin(axis=1)
        loads = self.loads(assignment)
        difficulty = self.sz.max(axis=0)
        for container in np.argsort(-(loads.max(axis=1) - self.cap)):
            if np.max(loads[container]) <= self.cap[container]:
                continue
            affected = np.flatnonzero(assignment == container)
            options = self.quote[affected].copy()
            options[:, container] = np.inf
            alternatives = np.argsort(options, axis=1)
            unit_cost = ((options.min(axis=1) - self.quote[affected, container]) / difficulty[affected])
            for item_index in np.argsort(unit_cost):
                if np.max(loads[container]) <= self.cap[container]:
                    break
                item = affected[item_index]
                sizes = self.sz[:, item]
                for other in alternatives[item_index]:
                    if other != container and np.all(loads[other] + sizes <= self.cap[other]):
                        assignment[item] = other
                        loads[other] += sizes
                        loads[container] -= sizes
                        break
        if self.save(assignment, self.all_open):
            return
        order = np.argsort(-difficulty)
        free = np.broadcast_to(self.cap[:, None], (self.bins, self.scenarios)).copy()
        trial = np.full(self.count, -1)
        for item in order:
            sizes = self.sz[:, item]
            allowed = (free >= sizes).all(axis=1)
            if not allowed.any():
                break
            container = np.argmin(np.where(allowed, self.quote[item], np.inf))
            trial[item] = container
            free[container] -= sizes
        self.save(trial, self.all_open)

    def prices(self, price, opened):
        result = self.quote_f + self.size_f @ np.ascontiguousarray(price.T, dtype='f')
        result[:, ~opened] = np.inf
        return result

    def dual(self, opened, modes, initial=None, effort=1, reserve=0.):
        idx = self.bin_ids[opened]
        mask = self.all_cert[modes[idx]]
        row_bin, row_scen = np.where(mask)
        capacity = (self.cap[idx[row_bin]] - reserve) / 16.
        quote = self.quote_f[:, idx].copy(order='C')
        if initial is None:
            initial = np.zeros((self.bins, self.scenarios))
        start = np.maximum(initial[idx][row_bin, row_scen], 0.)
        dense = np.zeros((self.scenarios, len(idx)), dtype='f')
        last = None

        def evaluate(values, tau):
            nonlocal last
            dense[row_scen, row_bin] = values
            scores = self.size_f @ dense
            scores += quote
            labels = scores.argmin(axis=1)
            minimum = scores[self.items, labels]
            totals = np.array([np.bincount(labels, weights=weights, minlength=len(idx))
                               for weights in self.sz], dtype=float).T / 16.
            term = minimum.sum(dtype=np.float64)
            if tau > 0.:
                scores[self.items, labels] = np.inf
                close = np.flatnonzero(scores.min(axis=1) < minimum + tau)
                if len(close):
                    gaps = scores[close] - minimum[close, None]
                    gaps[np.arange(len(close)), labels[close]] = 0.
                    active = gaps < tau
                    gaps = np.where(active, gaps, 0.)
                    while True:
                        level = (tau + gaps.sum(axis=1)) / active.sum(axis=1)
                        new_active = active & (gaps <= level[:, None])
                        if np.array_equal(new_active, active):
                            break
                        active = new_active
                        gaps *= active
                    weights = np.where(active, (level[:, None] - gaps) / tau, 0.)
                    term += (weights * gaps).sum() + .5 * tau * ((weights * weights).sum() - len(close))
                    weights[np.arange(len(close)), labels[close]] -= 1.
                    totals += weights.T @ self.size[close]
            value = capacity @ values - term
            gradient = capacity - totals[row_bin, row_scen]
            last = totals
            return value, gradient

        if effort <= 0:
            schedule = ((.042, 55, .12),)
        elif effort == 1:
            schedule = ((.035, 90, .06), (.006, 50, .026))
        else:
            schedule = ((.038, 125, .05), (.006, 90, .015), (.0015, 85, .008))
        for tau, iterations, tolerance in schedule:
            if self.left() < 1. and tau != schedule[0][0]:
                break
            result = minimize(evaluate, start, args=(tau,), method='L-BFGS-B', jac=True,
                              bounds=[(0., 9.)] * len(start), options={
                                  'maxiter': iterations, 'maxls': 18, 'maxcor': 12,
                                  'ftol': 1.e-12, 'gtol': tolerance})
            start = result.x
        value, gradient = evaluate(start, 0.)
        price = np.zeros((self.bins, self.scenarios))
        price[idx[row_bin], row_scen] = start
        loads = np.zeros_like(price)
        loads[idx] = last * 16.
        error = float(np.maximum(-gradient, 0.).max(initial=0.)) * 16.
        return State(float(-value + self.opening @ opened), opened.copy(), modes.copy(), price, loads, error)

    def sparse_model(self, opened, modes, scores, gap, reserve=0., alternatives=None):
        best = scores.argmin(axis=1)
        if alternatives is None:
            alternatives = scores < scores[self.items, best, None] + gap
        alternatives[self.items, best] = True
        flexible = alternatives.sum(axis=1) > 1
        fixed_load = np.array([np.bincount(best[~flexible], weights=row[~flexible], minlength=self.bins)
                               for row in self.sz]).T
        items = self.items[flexible]
        positions, bins = np.where(alternatives[flexible])
        included = self.all_cert[modes] & opened[:, None]
        row_map = np.full(included.shape, -1, dtype=int)
        row_map[included] = np.arange(included.sum())
        resource = row_map[bins]
        variable, scen = np.where(resource >= 0)
        requested = (self.cap[:, None] - reserve - fixed_load)[included]
        entries = self.sz[scen, items[positions[variable]]].astype(float)
        var_count = len(bins)
        eq = sparse.coo_matrix((np.ones(var_count), (positions, np.arange(var_count))),
                               shape=(len(items), var_count)).tocsc()
        ub = sparse.coo_matrix((entries, (resource[variable, scen], variable)),
                               shape=(len(requested), var_count)).tocsc()
        obj = self.quote[items[positions], bins]
        return best.copy(), items, positions, bins, eq, ub, obj, requested

    def round_lp(self, model, values, randomize=False):
        best, items, positions, bins, eq, ub, obj, requested = model
        starts = np.r_[0, np.cumsum(np.bincount(positions, minlength=len(items)))]
        headroom = requested.copy()
        integral = np.flatnonzero(values > 1 - 1.e-7)
        headroom -= np.asarray(ub[:, integral].sum(axis=1)).ravel()
        best[items[positions[integral]]] = bins[integral]
        todo = np.ones(len(items), dtype=bool)
        todo[positions[integral]] = False
        todo = np.flatnonzero(todo)
        if randomize:
            self.rng.shuffle(todo)
        else:
            todo = todo[np.argsort(-np.maximum.reduceat(values, starts[:-1])[todo])]
        for position in todo:
            opts = np.arange(starts[position], starts[position+1])
            for choice in opts[np.argsort(-values[opts])]:
                slc = slice(ub.indptr[choice], ub.indptr[choice+1])
                resources, use = ub.indices[slc], ub.data[slc]
                if np.all(headroom[resources] >= use - 1.e-8):
                    headroom[resources] -= use
                    best[items[position]] = bins[choice]
                    break
            else:
                return None
        return best.copy()

    def mip_round(self, model, values, price_cost, limit=1.2):
        best, items, positions, bins, eq, ub, obj, requested = model
        active = (values > 1.e-8) & (values < 1. - 1.e-8)
        fractional = np.unique(positions[active])
        if not len(fractional):
            return self.round_lp(model, values)
        edge_scores = price_cost[items[positions], bins]
        cost_gap = edge_scores - np.minimum.reduceat(edge_scores, np.r_[0, np.cumsum(np.bincount(positions))[:-1]])[positions]
        integral_item = np.ones(len(items), dtype=bool)
        integral_item[fractional] = False
        alt = np.flatnonzero((values < .5) & integral_item[positions])
        count = min(len(alt), 390)
        if count:
            cheap = alt[np.argpartition(cost_gap[alt], count-1)[:count]]
            fractional = np.union1d(fractional, positions[cheap])
        choose = np.isin(positions, fractional)
        fixed = ~choose & (values > .5)
        evaluation = sparse.vstack((eq[fractional][:, choose], ub[:, choose]), format='csc')
        required = requested - np.asarray(ub[:, fixed].sum(axis=1)).ravel()
        high = np.r_[np.ones(len(fractional)), required]
        low = np.r_[np.ones(len(fractional)), np.full(len(required), -np.inf)]
        if self.left() < .7:
            return None
        try:
            with warnings.catch_warnings():
                warnings.simplefilter('ignore', RuntimeWarning)
                result = milp(obj[choose], integrality=np.ones(choose.sum()),
                              bounds=Bounds(0., 1.), constraints=LinearConstraint(evaluation, low, high),
                              options={'threads': 1, 'time_limit': min(limit, max(.15, self.left()-.45)),
                                       'mip_rel_gap': .00001})
        except ValueError:
            return None
        if result.x is None:
            return None
        winners = np.r_[np.flatnonzero(fixed), np.flatnonzero(choose)[result.x > .5]]
        if len(winners) != len(items) or len(np.unique(positions[winners])) != len(items):
            return None
        best[items[positions[winners]]] = bins[winners]
        return best.copy()

    def recover(self, state, thorough=False):
        if self.left() < .4:
            return
        scores = self.prices(state.price, state.opened)
        self.save(scores.argmin(axis=1), state.opened, state)
        if self.best_cost <= state.cost + .015:
            return
        settings = ((0., .018), (0., .06), (10., .07), (22., .13), (46., .22)) if thorough else (
            (0., .04), (16., .07), (29., .13), (50., .22))
        for reserve, gap in settings:
            if self.left() < .7:
                break
            model = self.sparse_model(state.opened, state.modes, scores, gap, reserve)
            best, items, positions, bins, eq, ub, obj, requested = model
            if not len(items) or requested.min(initial=0.) < 0.:
                continue
            with warnings.catch_warnings():
                warnings.simplefilter('ignore', OptimizeWarning)
                lp = linprog(obj, A_ub=ub, b_ub=requested, A_eq=eq, b_eq=np.ones(len(items)),
                             bounds=(0, None), method='highs', options={'threads': 1,
                             'time_limit': min(max(self.left()-.45, .15), 2.0 if thorough else 1.)})
            if not lp.success:
                continue
            if reserve:
                model = (*model[:-1], requested + reserve)
            for attempt in range(1 if reserve == 0 else 5):
                trial = self.round_lp(model, lp.x, bool(attempt))
                if trial is not None:
                    self.save(trial, state.opened, state)
                    if not thorough or reserve > 0.:
                        return
                    break
            if reserve == 0. and self.left() > 1.1:
                trial = self.mip_round(model, lp.x, scores, limit=2.2 if thorough else .7)
                if trial is not None:
                    self.save(trial, state.opened, state)
                    if not thorough or self.best_cost <= state.cost + .20:
                        return

    def tighten(self, state):
        if self.left() < 2.:
            return state
        scores = self.prices(state.price, state.opened)
        support = scores <= (scores.min(axis=1) + .036)[:, None]
        include = self.all_cert[state.modes] & state.opened[:, None]
        output = state
        for iteration in range(4):
            if self.left() < 1.2:
                break
            model = self.sparse_model(state.opened, state.modes, np.where(support, scores, np.inf),
                                      0., alternatives=support)
            best, items, positions, bins, eq, ub, obj, requested = model
            if len(items) and requested.min(initial=0.) >= 0.:
                with warnings.catch_warnings():
                    warnings.simplefilter('ignore', OptimizeWarning)
                    lp = linprog(obj, A_ub=ub, b_ub=requested, A_eq=eq, b_eq=np.ones(len(items)),
                                 bounds=(0, None), method='highs', options={'threads': 1,
                                 'time_limit': max(.15, min(3., self.left()-.6))})
            else:
                lp = None
            if lp is None or not lp.success:
                if iteration > 0:
                    break
                support |= scores <= (scores.min(axis=1) + .12)[:, None]
                continue
            price = np.zeros_like(state.price)
            price[include] = -16. * lp.ineqlin.marginals
            scores = self.quote + self.size @ price.T
            scores[:, ~state.opened] = np.inf
            minimum = scores.min(axis=1)
            labels = self.loads(scores.argmin(axis=1))
            lower = minimum.sum() - self.cap_f @ price.sum(axis=1) + self.opening @ state.opened
            if lower >= output.cost - .004:
                output = State(lower, state.opened, state.modes, price, labels,
                               float(np.maximum(labels - self.cap[:, None], 0.)[include].max(initial=0.)))
            best_inside = np.min(np.where(support, scores, np.inf), axis=1)
            improve = (~support) & (scores < best_inside[:, None] - 2.e-8)
            if not improve.any():
                trial = self.round_lp(model, lp.x)
                if trial is not None:
                    self.save(trial, state.opened, output)
                break
            support |= improve
        return output

    def polish_integer(self, attempt, seconds=5.):
        state, incumbent = self.best_state, self.best_assign
        if state is None or incumbent is None or self.left() < 2.:
            return
        try:
            import gurobipy as gb
        except ImportError:
            return
        opened = state.opened
        key = np.packbits(opened).tobytes()
        current = self.pool.get(key, state)
        if attempt <= 1 or current.cost < state.cost - .2:
            current = self.tighten(current)
        loads = self.loads(incumbent)
        valid = loads <= self.cap[:, None]
        certify = self.all_cert[current.modes].copy()
        for container in self.bin_ids[opened]:
            if not np.all(valid[container] | ~certify[container]):
                admissible = np.all(~self.cert | valid[container], axis=1)
                mode = np.argmax(np.where(admissible, self.cert @ current.price[container], -np.inf))
                certify[container] = self.cert[mode]
        include = np.broadcast_to(opened[:, None], valid.shape)
        score = self.prices(current.price, opened)
        diff = score - score[self.items, incumbent, None]
        diff[self.items, incumbent] = np.inf
        limit = min(1150, 520 + 105 * (attempt % 6))
        if attempt > 1:
            diff -= .034 * self.rng.random(diff.shape)
        switches = np.argpartition(diff.ravel(), limit)[:limit]
        chosen_item, chosen_bin = np.unravel_index(np.sort(switches), diff.shape)
        old_bin = incumbent[chosen_item]
        delta = self.quote[chosen_item, chosen_bin] - self.quote[chosen_item, old_bin]
        row_mask = np.full_like(loads, -1)
        row_mask[include] = np.arange(include.sum())
        source_edge, source_scenario = np.where(row_mask[old_bin] >= 0)
        target_edge, target_scenario = np.where(row_mask[chosen_bin] >= 0)
        row = np.r_[row_mask[old_bin[source_edge], source_scenario],
                    row_mask[chosen_bin[target_edge], target_scenario]]
        data = np.r_[-self.sz[source_scenario, chosen_item[source_edge]],
                      self.sz[target_scenario, chosen_item[target_edge]]]
        resource = sparse.coo_matrix((data, (row, np.r_[source_edge, target_edge])),
                                     shape=(include.sum(), len(delta))).tocsr()
        headroom = (self.cap[:, None] - loads)[include]
        allowance = np.asarray(resource.maximum(0).sum(axis=1)).ravel() - headroom
        can_bind = allowance > 0.
        change_certificates = attempt % 3 == 2
        counts = np.bincount(chosen_item, minlength=self.count)
        conflicting = np.flatnonzero(counts > 1)
        row_map = np.full(self.count, -1)
        row_map[conflicting] = np.arange(len(conflicting))
        edges = np.flatnonzero(row_map[chosen_item] >= 0)
        conflict = sparse.coo_matrix((np.ones(len(edges)), (row_map[chosen_item[edges]], edges)),
                                     shape=(len(conflicting), len(delta))).tocsr()
        try:
            with gb.Env(empty=True) as env:
                env.setParam('OutputFlag', 0)
                env.start()
                with gb.Model(env=env) as model:
                    model.Params.Threads = 1
                    model.Params.TimeLimit = min(seconds, max(.25, self.left()-.75))
                    model.Params.MIPFocus = 1
                    model.Params.MIPGapAbs = .008
                    switch = model.addMVar(len(delta), obj=delta, vtype=gb.GRB.BINARY)
                    if change_certificates:
                        enforced_bin, enforced_scenario = np.where(include)
                        risk_bin = enforced_bin[can_bind]
                        risk_scenario = enforced_scenario[can_bind]
                        violation = model.addMVar(len(risk_bin), vtype=gb.GRB.BINARY)
                        model.addConstr(resource[can_bind] @ switch - allowance[can_bind] * violation
                                        <= headroom[can_bind])
                        mass = sparse.coo_matrix((self.prob[risk_scenario],
                                                (risk_bin, np.arange(len(risk_bin)))),
                                                shape=(self.bins, len(risk_bin))).tocsr()
                        model.addConstr(mass @ violation <= self.eps)
                        violation.Start = (headroom[can_bind] < 0).astype(float)
                    else:
                        constrain = can_bind & certify[include]
                        model.addConstr(resource[constrain] @ switch <= headroom[constrain])
                    if len(conflicting):
                        model.addConstr(conflict @ switch <= 1.)
                    switch.Start = 0.
                    model.optimize()
                    if model.SolCount:
                        mask = switch.X > .5
                        trial = incumbent.copy()
                        trial[chosen_item[mask]] = chosen_bin[mask]
                        self.save(trial, opened, current)
        except gb.GurobiError:
            return

    def mode_choices(self, container, alternative, current=-1, price=None, depth=2, max_evals=14,
                     with_bound=False):
        capacity = self.cap_f[container]
        full_profit = alternative.astype('d') - self.quote[:, container]
        take = full_profit > 0.
        base = full_profit[take]
        sizes = np.ascontiguousarray(self.size[take].T)
        totals = sizes.sum(axis=1)
        if totals.max(initial=0.) <= capacity:
            result = [(float(base.sum()), self.safe_mode if current < 0 else current,
                       np.zeros(self.scenarios))]
            return (result, result[0][0]) if with_bound else result
        solutions = []
        tau = .003

        def evaluate(values, selected_sizes):
            utility = base - values @ selected_sizes
            weight = np.clip(utility / tau + .5, 0., 1.)
            score = weight @ utility + .5 * tau * (weight @ (1. - weight))
            gradient = capacity - selected_sizes @ weight
            return float(score + capacity * values.sum()), gradient

        single_value = np.empty(self.scenarios)
        single_price = np.zeros(self.scenarios)
        for scenario in range(self.scenarios):
            row = sizes[scenario]
            if totals[scenario] <= capacity:
                single_value[scenario] = base.sum()
                continue
            ratio = base / row
            cutoff = np.argsort(-ratio)
            cumulative = np.cumsum(row[cutoff])
            pivot = cumulative.searchsorted(capacity)
            value = ratio[cutoff[pivot]]
            single_price[scenario] = value
            single_value[scenario] = np.maximum(base - value * row, 0.).sum() + capacity * value
        mode_bound = np.where(self.cert, single_value, np.inf).min(axis=1) + .035
        done = np.zeros(self.mode_count, dtype=bool)
        best_value = -np.inf
        price = np.zeros(self.scenarios) if price is None else price
        for iteration in range(max_evals):
            if iteration == 0 and 0 <= current < self.mode_count:
                mode = current
            else:
                mode = int(np.argmax(np.where(done, -np.inf, mode_bound)))
                if done[mode] or (len(solutions) >= depth and mode_bound[mode] < best_value - .09):
                    break
            if self.left() < .5:
                break
            chosen = np.flatnonzero(self.cert[mode])
            dims = chosen[np.argsort(single_value[chosen])[:1]]
            start = single_price[dims]
            if np.any(price[chosen] > .00001):
                dims = np.union1d(dims, chosen[price[chosen] > .00001])
                start = price[dims].copy()
            for _ in range(8):
                selected_sizes = sizes[dims]
                opt = minimize(evaluate, start, args=(selected_sizes,), jac=True,
                               method='L-BFGS-B', bounds=[(0., 8.)]*len(dims),
                               options={'ftol': 1.e-12, 'gtol': .005, 'maxiter': 42, 'maxls': 16})
                chosen_value = opt.fun
                last_used = np.zeros(self.scenarios)
                last_used[dims] = opt.x
                weights = np.clip((base - opt.x @ selected_sizes) / tau + .5, 0., 1.)
                loads = sizes @ weights
                excess = np.where(self.cert[mode], loads - capacity, -np.inf)
                excess[dims] = -np.inf
                worst = excess.argmax()
                if excess[worst] < .03:
                    break
                dims = np.r_[dims, worst]
                start = np.r_[opt.x, 0.]
            supported = last_used > 1.e-8
            covers = np.all(self.cert | ~supported, axis=1)
            feasible = np.all(~self.cert | (loads <= capacity + .075), axis=1)
            mode_bound[covers] = np.minimum(mode_bound[covers], chosen_value)
            equivalent = np.flatnonzero(covers & feasible)
            done[equivalent] = True
            if mode != current and len(equivalent):
                candidate_count = (self.cert[equivalent] & (loads > capacity - 20.)).sum(axis=1)
                mode = int(equivalent[candidate_count.argmin()])
            done[mode] = True
            benefit = np.maximum(base - last_used @ sizes, 0.).sum() + capacity * last_used.sum()
            if not any(np.array_equal(last_used > .000001, other[2] > .000001) and
                       abs(benefit - other[0]) < .055 for other in solutions):
                solutions.append((float(benefit), int(mode), last_used))
                best_value = max(benefit, best_value)
        if not solutions:
            solutions = [(float(base.sum()), self.safe_mode if current < 0 else current, price)]
        result = sorted(solutions, key=lambda record: -record[0])[:depth]
        return (result, float(mode_bound.max())) if with_bound else result

    def suggest_modes(self, state, show_all=False, bins=None, depth=2):
        scores = self.prices(state.price, state.opened)
        labels = scores.argmin(axis=1)
        minimum = scores[self.items, labels]
        scores[self.items, labels] = np.inf
        second = scores.min(axis=1)
        results = {}
        if bins is None:
            bins = self.bin_ids[state.opened]
        for container in bins:
            if self.left() < 1.:
                break
            if state.opened[container] and not show_all and state.price[container].max() < 1.e-6:
                continue
            other = np.where(labels == container, second, minimum)
            oldmode = state.modes[container] if state.opened[container] else -1
            choices = self.mode_choices(container, other, oldmode, state.price[container], depth=depth)
            if oldmode >= 0:
                benefit = np.maximum(other - self.quote[:, container] - self.size @ state.price[container],
                                     0.).sum() + self.cap_f[container] * state.price[container].sum()
            else:
                benefit = 0.
            results[container] = [(value - benefit, mode, price) for value, mode, price in choices]
        return results

    def mode_descent(self, state, passes=6, precision=1):
        for _ in range(passes):
            if self.left() < 2.:
                break
            results = self.suggest_modes(state, depth=1)
            moves = sorted([(choices[0][0], container, choices[0][1], choices[0][2])
                            for container, choices in results.items()
                            if choices[0][1] != state.modes[container] and choices[0][0] > .028], reverse=True)
            if not moves:
                break
            found = False
            for count in dict.fromkeys((len(moves), (len(moves)+1)//2, 1)):
                modes, price = state.modes.copy(), state.price.copy()
                for _, container, mode, start in moves[:count]:
                    modes[container] = mode
                    price[container] = start
                trial = self.dual(state.opened, modes, price, effort=precision)
                if trial.cost < state.cost - .015 and trial.error < max(170., 2 * state.error):
                    state, found = trial, True
                    self.add_state(state)
                    break
            if not found:
                for _, container, mode, start in moves[1:5]:
                    modes, price = state.modes.copy(), state.price.copy()
                    modes[container] = mode
                    price[container] = start
                    trial = self.dual(state.opened, modes, price, effort=precision)
                    if trial.cost < state.cost - .016 and trial.error < max(150., 2 * state.error):
                        state, found = trial, True
                        self.add_state(state)
                        break
            if not found:
                break
        return state

    def add_state(self, state):
        key = np.packbits(state.opened).tobytes()
        previous = self.pool.get(key)
        if state.error < 180. and (previous is None or state.cost < previous.cost):
            self.pool[key] = state

    def open_candidates(self, state, radius=2, shortlist=24, preserve=()):
        opened = state.opened
        idx = self.bin_ids[opened]
        closed = self.bin_ids[~opened]
        possible_modes, price = state.modes.copy(), state.price.copy()
        for container, choices in self.suggest_modes(state, True, closed, depth=1).items():
            _, possible_modes[container], price[container] = choices[0]
        all_scores = self.prices(price, self.all_open)
        scores = np.where(opened, all_scores, np.inf)
        order = np.argsort(scores, axis=1, kind='stable')[:, :radius+1]
        ordered = scores[self.items[:, None], order]
        active_min = ordered[:, 0].copy()
        carry = self.opening - self.cap_f * price.sum(axis=1)
        filtered = [val for val in idx if val not in preserve]
        groups = {container: np.flatnonzero(order[:, 0] == container) for container in idx}
        proposals = []
        total_cap = self.cap @ opened
        threshold = self.total_size[self.total_size.argsort()[-4]]
        close_options = [sub for number in range(radius+1) for sub in itertools.combinations(filtered, number)]
        open_options = [(tuple(), None)]
        for container in closed:
            if container in preserve:
                continue
            open_options.append(((container,), all_scores[:, container]))
        for first, second in itertools.combinations([bin_id for bin_id in closed if bin_id not in preserve], 2):
            open_options.append(((first, second), np.minimum(all_scores[:, first], all_scores[:, second])))
        old_key = np.packbits(opened).tobytes()
        for reopen, new_scores in open_options:
            if self.left() < .7:
                break
            new_min = active_min if new_scores is None else np.minimum(new_scores, active_min)
            base = new_min.sum(dtype='d') + carry @ opened + sum(carry[bin_id] for bin_id in reopen)
            reopen_cap = sum(self.cap[bin_id] for bin_id in reopen)
            if reopen:
                new_groups = {bin_id: members[active_min[members] < new_scores[members]] for bin_id, members in groups.items()}
            else:
                new_groups = groups
            for close in close_options:
                if not 0 < len(close) + len(reopen) <= radius:
                    continue
                close_cap = sum(self.cap[bin_id] for bin_id in close)
                room = total_cap + reopen_cap - close_cap
                if room < max(0.954 * self.total_size.mean(), .957 * threshold):
                    continue
                opened_alt = opened.copy()
                opened_alt[list(close)] = False
                opened_alt[list(reopen)] = True
                key = np.packbits(opened_alt).tobytes()
                edge = (old_key, key)
                if edge in self.explored_edges:
                    continue
                if not close:
                    loss = 0.
                elif len(close) == 1:
                    members = new_groups[close[0]]
                    use = ordered[members, 1]
                    if new_scores is not None:
                        use = np.minimum(use, new_scores[members])
                    loss = (use - active_min[members]).sum(dtype='d')
                else:
                    members = np.concatenate([new_groups[bin_id] for bin_id in close])
                    excluded = np.isin(order[members, 1:radius], close)
                    first_ok = np.argmin(np.column_stack((excluded, np.zeros(len(members), dtype=bool))), axis=1) + 1
                    use = ordered[members, first_ok]
                    if new_scores is not None:
                        use = np.minimum(use, new_scores[members])
                    loss = (use - active_min[members]).sum(dtype='d')
                estimate = base + loss - sum(carry[bin_id] for bin_id in close)
                if room < threshold + 2000:
                    estimate += .008 * (threshold + 2000 - room)
                old = self.examined.get(key)
                if old is not None:
                    estimate = .32 * estimate + .68 * old
                proposals.append((estimate, close, reopen, opened_alt, edge))
        proposals.sort(key=lambda record: record[0])
        return [(proposal, possible_modes, price) for proposal in proposals[:shortlist]]

    def opening_search(self, state, radius=2, trials=10, precision=0, max_children=3, preserve=(0,)):
        result = state
        candidates = []
        for proposal, modes, price in self.open_candidates(state, radius, trials, preserve):
            if self.left() < 2.:
                break
            estimate, close, reopen, opened, edge = proposal
            self.explored_edges.add(edge)
            key = edge[1]
            if key in self.pool and self.pool[key].cost < self.best_cost + 1.:
                candidates.append(self.pool[key])
                continue
            trial = self.dual(opened, modes, price, effort=precision)
            if trial.error > 95. and trial.cost < result.cost + 250. and trial.error < 1200. and self.left() > 5.:
                trial = self.dual(opened, modes, trial.price, effort=1)
            if trial.error < 280.:
                candidates.append(trial)
            self.examined[key] = min(trial.cost, self.examined.get(key, np.inf)) if trial.error < 240 else max(
                self.examined.get(key, 0.), self.best_cost + 1200.)
            if trial.cost < result.cost - .03 and trial.error < 175.:
                self.add_state(trial)
                result = trial
                if trial.cost < self.best_cost - 1.:
                    self.recover(trial)
            elif trial.error < 160.:
                self.add_state(trial)
        candidates.sort(key=lambda trial: trial.cost)
        for trial in candidates[:max_children]:
            if self.left() < 2.:
                break
            if trial.cost > result.cost + 240.:
                continue
            trial = self.mode_descent(trial, passes=3)
            self.add_state(trial)
            if trial.cost < result.cost:
                result = trial
            if trial.cost < self.best_cost - .1:
                self.recover(trial)
        return result

    def initialize_patterns(self):
        if self.cut_masks is None:
            bit = np.uint64(1) << self.bin_ids.astype('uint64')
            pattern = np.fromiter((sum(1 << bin_id for bin_id in closed)
                                   for count in range(7)
                                   for closed in itertools.combinations(range(self.bins), count)), dtype='uint64')
            opened = (pattern[:, None] & bit) == 0
            keep = opened @ self.cap >= .957 * np.sort(self.total_size)[-4]
            self.cut_masks = np.ascontiguousarray(opened[keep])
            self.cut_keys = np.packbits(self.cut_masks, axis=1)
            self.cut_bounds = np.full(len(self.cut_masks), -np.inf)
            accumulated = [[], []]
            for index, encoded in enumerate(pattern[keep]):
                mask = int(encoded)
                submask = mask
                while submask:
                    accumulated[0].append(submask)
                    accumulated[1].append(index)
                    submask = (submask - 1) & mask
            self.submasks, self.subpositions = np.array(accumulated, dtype='int32')
            self.unique_sub, self.sub_index = np.unique(self.submasks, return_inverse=True)

    def add_cut(self, state, shift=0., evaluations=9):
        if self.left() < 4.:
            return
        self.initialize_patterns()
        scores = self.quote + self.size @ state.price.T
        alpha = scores[:, state.opened].min(axis=1)
        if shift:
            central = self.size[:, np.argsort(self.total_size)[-7:-2]].mean(axis=1)
            alpha += shift * central
        coef = self.opening.copy()
        for container in self.bin_ids:
            if self.left() < 2.:
                return
            _, bound = self.mode_choices(container, alpha, state.modes[container], state.price[container],
                                         depth=1, max_evals=evaluations, with_bound=True)
            coef[container] -= bound
        bound = alpha.sum() + self.cut_masks @ coef - .001
        np.maximum(self.cut_bounds, bound, out=self.cut_bounds)

    def cut_search(self, anchor, count=8):
        if self.cut_masks is None or self.left() < 5.:
            return anchor
        optimum = anchor
        tested = 0
        while self.left() > 5. and tested < count:
            order = np.argsort(self.cut_bounds)
            for position in order:
                if self.cut_bounds[position] > self.best_cost + .03:
                    break
                key = self.cut_keys[position].tobytes()
                if key not in self.global_seen:
                    break
            else:
                break
            if self.cut_bounds[position] > self.best_cost + .03:
                break
            opened = self.cut_masks[position]
            tested += 1
            self.global_seen.add(key)
            leading = sorted(self.pool.values(), key=lambda rec: rec.cost)[:14]
            base = self.pool.get(key, min(leading, key=lambda rec: np.count_nonzero(rec.opened != opened)))
            modes, price = base.modes.copy(), base.price.copy()
            suggestions = self.suggest_modes(base, True, self.bin_ids[opened & ~base.opened], depth=1)
            for container, choices in suggestions.items():
                _, modes[container], price[container] = choices[0]
            state = self.dual(opened, modes, price, effort=0 if key not in self.pool else 1)
            if state.cost < self.best_cost + 295. and self.left() > 7.:
                if state.error > 95.:
                    state = self.dual(opened, modes, state.price, effort=2)
                if state.error < 300.:
                    state = self.mode_descent(state, passes=5)
                    self.add_state(state)
                    if state.cost < self.best_cost - .2:
                        self.recover(state)
                    if state.cost < optimum.cost and state.error < 140.:
                        optimum = state
            if self.left() > 5.:
                self.add_cut(state, evaluations=6)
        if tested:
            self.log('cut search', tested, 'tested;', len(self.global_seen), 'total;',
                     'family bound', round(float(self.cut_bounds.min()), 3))
        return optimum

    def pattern_costs(self, adjusted, carry):
        top = np.argsort(adjusted, axis=1, kind='stable')[:, :7]
        best = adjusted[self.items[:, None], top]
        prefix = np.bitwise_or.accumulate((1 << top[:, :-1]).astype('int32'), axis=1)
        delta = (best[:, 1:] - best[:, :-1]).ravel()
        location = np.searchsorted(self.unique_sub, prefix.ravel())
        location = np.minimum(location, len(self.unique_sub)-1)
        weights = np.bincount(location, weights=np.where(self.unique_sub[location] == prefix.ravel(), delta, 0.),
                              minlength=len(self.unique_sub))
        return (best[:, 0].sum(dtype='d') + self.cut_masks @ carry +
                np.bincount(self.subpositions, weights=weights[self.sub_index], minlength=len(self.cut_masks)))

    def prepare_ranking(self, anchor):
        self.initialize_patterns()
        if self.ranking_cache is not None and self.ranking_cache[0] is anchor:
            return self.ranking_cache[1:]
        modes = anchor.modes.copy()
        price = anchor.price.copy()
        closed = self.bin_ids[~anchor.opened]
        for container, choices in self.suggest_modes(anchor, True, closed, depth=1).items():
            _, modes[container], price[container] = choices[0]
        magnitude = price.sum(axis=1)
        shape = price / np.maximum(magnitude[:, None], 1.e-20)
        raw = self.prices(price, self.all_open)
        available = np.where(anchor.opened, raw, np.inf)
        labels = available.argmin(axis=1)
        typical = self.total_size / self.count
        for container in np.flatnonzero(magnitude < 1.e-9):
            if anchor.opened[container]:
                estimated_load = anchor.loads[container]
            else:
                wants = raw[:, container] < available[self.items, labels]
                estimated_load = self.sz[:, wants].sum(axis=1)
                if wants.sum() < 200:
                    estimated_load = typical
            enforced = self.all_cert[modes[container]]
            max_load = estimated_load[enforced].max()
            values = np.where(enforced, np.exp(np.clip((estimated_load-max_load) / max(1., .012*max_load), -100., 0.)), 0.)
            shape[container] = values / values.sum()
        equivalent_size = np.ascontiguousarray(self.size_f @ shape.T.astype('f'), dtype='f')
        best = np.full(len(self.cut_masks), -np.inf)
        shifts = np.zeros(len(self.cut_masks))
        for shift in (0., -.16, .14, .30, .50, .77, 1.12, 1.65, 2.45, 3.5):
            if self.left() < 3.:
                break
            weight = np.maximum(magnitude + shift, 0.)
            scores = self.quote_f + equivalent_size * weight.astype('f')
            costs = self.pattern_costs(scores, self.opening - weight * self.cap_f)
            shifts[costs > best] = shift
            best = np.maximum(best, costs)
        self.ranking_cache = (anchor, best, shifts, modes, shape, magnitude, equivalent_size)
        return self.ranking_cache[1:]

    def scalar_prices(self, opened, sizes, initial):
        count = int(opened.sum())
        capacity = self.cap_f[opened]
        quote = self.quote_f[:, opened].copy(order='C')
        selected_sizes = sizes[:, opened].copy(order='C')

        def fun(magnitude):
            score = quote + selected_sizes * magnitude.astype('f')
            labels = score.argmin(axis=1)
            loads = np.bincount(labels, weights=selected_sizes[self.items, labels], minlength=count)
            result = capacity @ magnitude - score[self.items, labels].sum(dtype='d')
            return result, capacity - loads

        result = minimize(fun, initial[opened], jac=True, method='L-BFGS-B', bounds=[(0., 8.)]*count,
                          options={'gtol': .9, 'ftol': 2.e-9, 'maxiter': 30, 'maxls': 12, 'maxcor': 9})
        weight = np.zeros(self.bins)
        weight[opened] = result.x
        return float(-result.fun + self.opening @ opened), weight

    def rank_search(self, anchor, count=30, children=5):
        if self.left() < 8.:
            return anchor
        rank, shifts, modes, shape, initial, sizes = self.prepare_ranking(anchor)
        rank = np.maximum(self.cut_bounds, rank)
        order = np.argsort(rank)
        tested = 0
        trials = []
        for position in order:
            if self.left() < 10. or tested >= count or rank[position] > self.best_cost + 500.:
                break
            key = self.cut_keys[position].tobytes()
            if key in self.sampled_openings:
                continue
            opened = self.cut_masks[position]
            if key in self.pool and self.pool[key].cost < self.best_cost + 2.:
                self.sampled_openings[key] = self.pool[key].cost
                continue
            start = np.maximum(initial + shifts[position], 0.)
            value, weights = self.scalar_prices(opened, sizes, start)
            self.sampled_openings[key] = value
            trials.append((value, position, weights))
            tested += 1
        result = anchor
        for value, position, weights in sorted(trials, key=lambda record: record[0])[:children]:
            if self.left() < 7. or value > self.best_cost + 370.:
                break
            opened = self.cut_masks[position]
            trial = self.dual(opened, modes, weights[:, None] * shape, effort=1)
            if trial.error > 160. and trial.cost < self.best_cost + 240.:
                trial = self.dual(opened, modes, trial.price, effort=2)
            if trial.cost < self.best_cost + 270. and trial.error < 220.:
                trial = self.mode_descent(trial, passes=5)
                self.add_state(trial)
                if trial.cost < self.best_cost -.07:
                    self.recover(trial)
                if trial.cost < result.cost and trial.error < 155.:
                    result = trial
        if tested:
            self.log('rank search', tested, 'screened;', len(self.sampled_openings), 'total;',
                     'best surrogate', round(min(trial[0] for trial in trials), 3))
        return result

    def run(self):
        self.fallback()
        if self.left() < 1.:
            return
        default = np.full(self.bins, self.safe_mode, dtype=int)
        state = self.dual(self.all_open, default, effort=1)
        self.recover(state)
        self.add_state(state)
        state = self.mode_descent(state, passes=4)
        self.recover(state)
        self.log('initial mode cost', round(state.cost, 4), 'mode counts', np.unique(state.modes, return_counts=True))
        largest = int(self.cap.argmax())
        if self.left() > 4.:
            smaller = state.opened.copy()
            smaller[largest] = False
            without_large = self.dual(smaller, state.modes, state.price, effort=2)
            if without_large.error < 230.:
                without_large = self.mode_descent(without_large, passes=6)
                self.add_state(without_large)
                self.recover(without_large)
                self.log('without largest', round(without_large.cost, 4), 'error', without_large.error)
        for trials in (10, 10, 12, 13, 13):
            if self.left() < 5.:
                break
            result = self.opening_search(state, radius=1, trials=trials, preserve=(0, largest))
            self.log('opening pass', round(result.cost, 4), 'closed', self.bin_ids[~result.opened].tolist(),
                     'pool', len(self.pool))
            if result.cost >= state.cost - .05:
                break
            state = result
        if self.pool:
            state = min(self.pool.values(), key=lambda record: record.cost)
        self.finish_search(state)

    def finish_search(self, state):
        if self.left() < 1.:
            return
        state = self.dual(state.opened, state.modes, state.price, effort=2)
        state = self.mode_descent(state, passes=10)
        self.recover(state, thorough=True)
        self.add_state(state)
        self.polish_integer(0, 5.)
        self.add_cut(state)

        round_num = 0
        while self.left() > 19.:
            round_num += 1
            leading = sorted(self.pool.values(), key=lambda val: val.cost)[:10]
            if not leading:
                break
            anchor = leading[0]
            if round_num % 6 in (1, 3, 5):
                result = self.rank_search(anchor, count=28, children=5)
            elif round_num % 6 == 2 and round_num <= 8:
                result = self.cut_search(anchor, count=5)
            elif round_num % 6 == 0:
                result = self.opening_search(anchor, radius=3, trials=22, max_children=3)
                if self.left() > 12.:
                    other = next((record for record in leading if record.opened[-1] != anchor.opened[-1]), None)
                    if other is not None:
                        compare = self.opening_search(other, radius=2, trials=12, max_children=2, preserve=(0,))
                        if compare.cost < result.cost:
                            result = compare
            elif round_num % 6 == 4:
                parent = leading[min(len(leading)-1, (round_num // 5 + 1) % 7)]
                result = self.opening_search(parent, radius=2, trials=16, max_children=3)
            else:
                parent = leading[0] if self.rng.random() < .78 else leading[self.rng.integers(len(leading))]
                result = self.perturb(parent, round_num)
            if result.cost < self.best_cost + 2.:
                result = self.dual(result.opened, result.modes, result.price, effort=2)
                self.recover(result, thorough=True)
                self.add_state(result)
                signature = result.opened.tobytes() + result.modes.tobytes()
                if signature not in self.cut_seen:
                    self.cut_seen.add(signature)
                    self.add_cut(result)
            self.log('refine', round_num, round(result.cost, 5), 'best', round(self.best_cost, 5))
            if round_num % 4 == 0 and self.left() > 16.:
                self.polish_integer(round_num // 4, 5.)
        for attempt in range(5):
            if self.left() < 2.:
                break
            self.polish_integer(attempt + 8, min(9., (self.left() - 1.) / (5 - attempt)))

    def perturb(self, state, iteration):
        modes, price = state.modes.copy(), state.price.copy()
        group = self.bin_ids[state.opened & (price.max(axis=1) > .0002)]
        count = min(len(group), 2 + (iteration % 4) * 2)
        if not count:
            return state
        group = self.rng.choice(group, size=count, replace=False)
        options = self.suggest_modes(state, True, group, depth=5)
        for container in group:
            choices = [entry for entry in options.get(container, []) if entry[1] != modes[container]]
            if choices and (choices[0][0] >= -30. or iteration % 3 == 0):
                _, modes[container], price[container] = choices[self.rng.integers(min(len(choices), 2))]
            elif iteration % 3 == 0:
                modes[container] = self.rng.integers(self.mode_count)
                price[container] *= self.cert[modes[container]]
        if np.array_equal(modes, state.modes):
            return state
        trial = self.dual(state.opened, modes, price, effort=1)
        trial = self.mode_descent(trial, passes=7)
        self.add_state(trial)
        return trial


if __name__ == '__main__':
    solver = Solver(sys.argv[1], sys.argv[2], START + max(1., SECONDS - min(30., max(2., .08 * SECONDS))))
    solver.run()
