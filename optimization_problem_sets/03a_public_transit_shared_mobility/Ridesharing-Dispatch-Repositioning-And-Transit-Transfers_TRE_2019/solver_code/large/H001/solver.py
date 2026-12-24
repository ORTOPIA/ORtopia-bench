#!/usr/bin/env python3
"""Snapshot replay and capacitated relocation with overlapping MIP neighborhoods.

Zone-to-zone distance is Euclidean. Directional road times use the source
speed, and the relocation tariff is charged per unit distance at the source.
"""

import os
import sys
import time

STARTED = time.monotonic()
BUDGET = int(os.environ["ORTOPIA_SECONDS_LEFT"]) if "ORTOPIA_SECONDS_LEFT" in os.environ else 120
for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "2"

import base64
import io
import json
import warnings
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, vstack
from scipy.spatial.distance import cdist

try:
    import gurobipy as gp
except ImportError:
    gp = None


def snapshot(instance, data, distance, travel):
    """Replay the single trigger, with stops at zone centers and no past waiting constants."""
    idle = data['idle_before'].copy()
    demand = (data['street_arrivals'] + data['train_exit_arrivals']).mean(0) / instance['period']
    rates = (data['completed_rides'] / data['ride_minutes']).mean(0)
    origin, dest = map(int, data['request'])
    gamma, beta = instance['gamma'], instance['lookahead']
    seats, radius = instance['car_seats'], instance['nearby']
    headway = instance['headway']
    booked = data['booked']
    stops = data['stations']
    train_time = data['train_time']
    infinity = float('inf')

    def cost(duration, sum_elapsed):
        return gamma * duration + (1 - gamma) * (beta * duration**2 + sum_elapsed)

    def tour(position, positions, sequence, release):
        elapsed, occupancy, elapsed_sum = 0., 1, 0.
        pickup, dropoff = infinity, infinity
        for stop_id in sequence:
            stop = positions[stop_id]
            elapsed += travel[position, stop]
            position = stop
            occupancy += 1 if stop_id in (1, 3) else -1
            if occupancy > seats or occupancy < 0:
                return (infinity, infinity, infinity)
            if stop_id == 3:
                elapsed = pickup = max(release, elapsed)
            if stop_id in (0, 2, 4):
                elapsed_sum += elapsed
            if stop_id == 4:
                dropoff = elapsed
        return (cost(elapsed, elapsed_sum), pickup, dropoff)

    previous_tours = [order for order in permutations(range(3)) if order.index(1) < order.index(2)]
    updated_tours = [order for order in permutations(range(5))
                     if order.index(1) < order.index(2) and order.index(3) < order.index(4)]
    baseline = [min(tour(row[0], row[1:], order, 0.)[0] for order in previous_tours) for row in booked]

    def ride(start, end, release=0.):
        best = (infinity, infinity, infinity, -1)
        for source in np.flatnonzero((idle > 0) & (travel[:, start] <= radius + 1e-10)):
            arrival = max(travel[source, start], release)
            completion = arrival + travel[start, end]
            best = min(best, (cost(completion, completion), completion, arrival, int(source)))
        for vehicle in np.flatnonzero(travel[booked[:, 0], start] <= radius + 1e-10):
            position, first_drop, next_pickup, next_drop = booked[vehicle]
            positions = (first_drop, next_pickup, next_drop, start, end)
            value, pickup, dropoff = min(tour(position, positions, order, release) for order in updated_tours)
            best = min(best, (value - baseline[vehicle], dropoff, pickup, -1))
        return best

    direct = ride(origin, dest)
    nearest_entry = np.argsort(travel[origin, stops], kind='stable')[:instance['near_stations']]
    nearest_exit = np.argsort(travel[stops, dest], kind='stable')[:instance['near_stations']]
    station_modes = {}
    walk_speed = instance.get('walk_speed', 0.25)
    for entry in nearest_entry:
        access = int(stops[entry])
        car_access = ride(origin, access)
        walk_access = distance[origin, access] / walk_speed
        for exit_idx in nearest_exit:
            if entry == exit_idx:
                continue
            egress = int(stops[exit_idx])
            running = abs(train_time[entry] - train_time[exit_idx])
            phase = train_time[entry] if entry < exit_idx else train_time[-1] - train_time[entry]
            train_score = headway / 2 + running
            walk_egress = distance[egress, dest] / walk_speed
            for mode in ('RTR', 'RTW', 'WTR'):
                entry_time = walk_access if mode == 'WTR' else car_access[1]
                if not np.isfinite(entry_time):
                    continue
                exit_time = phase + headway * np.ceil((entry_time - phase - 1e-10) / headway) + running
                if mode == 'RTW':
                    score = car_access[0] + train_score + walk_egress
                    offer = (exit_time + walk_egress, score, car_access[3], -1)
                elif mode == 'RTR':
                    estimate = ride(egress, dest)
                    score = car_access[0] + train_score + estimate[0]
                    offer = (exit_time + estimate[1], score, car_access[3], egress)
                else:
                    car_egress = ride(egress, dest, exit_time)
                    score = walk_access + train_score + car_egress[0]
                    offer = (car_egress[1], score, car_egress[3], -1)
                station_modes[mode] = min(station_modes.get(mode, offer), offer)
    choices = [(direct[0], 'R', direct[3], -1)]
    choices += [(offer[1], mode, offer[2], offer[3]) for mode, offer in station_modes.items()]
    score, mode, source, pending = min(choices)
    if not np.isfinite(score):
        raise ValueError('P1 trigger has no eligible offer')
    if source >= 0:
        idle[source] -= 1
    if pending >= 0:
        demand[pending] += 1. / instance['period']
    print(f'P1: mode={mode}, idle source={source}, pending exit={pending}, idle fleet={idle.sum()}', flush=True)
    return idle, demand, rates


def binsum(ids, weights, count):
    return np.bincount(ids, weights=weights, minlength=count)


def prefix_envelope(rho, limit):
    """Upper concave hull of the prefix points with length at least one."""
    hull = []
    for count in range(1, limit + 1):
        while len(hull) >= 2:
            left, middle = hull[-2:]
            if (rho[middle] - rho[left]) * (count - middle) > (rho[count] - rho[middle]) * (middle - left):
                break
            hull.pop()
        hull.append(count)
    return np.r_[0., np.interp(np.arange(1, limit + 1), hull, rho[hull])], hull


class Relocation:
    def __init__(self, instance, data, deadline):
        self.xy = data['xy']
        self.size = len(self.xy)
        self.ids = np.arange(self.size)
        self.space = data['space'].copy()
        self.distance = cdist(self.xy, self.xy)
        self.travel = self.distance / data['speed'][:, None]
        self.idle, self.demand, self.rates = snapshot(instance, data, self.distance, self.travel)
        self.zonal_cost = self.demand[:, None] * self.travel
        self.move_cost = instance['theta'] * self.distance * data['relocation_tariff'][:, None]
        self.rho = np.r_[0., data['rho']]
        self.capacity = np.zeros((self.size, len(self.rho)))
        self.hulls = []
        for index, limit in enumerate(self.space):
            envelope, hull = prefix_envelope(self.rho, limit)
            self.capacity[index, :limit + 1] = self.rates[index] * envelope
            self.capacity[index, limit + 1:] = self.capacity[index, limit]
            self.hulls.append(hull)
        self.capacity -= 1e-8
        self.capacity[:, 0] = 0.
        self.support = np.sum(self.demand[:, None, None] > self.capacity[None, :, :], axis=2)
        self.near = np.argsort(self.distance, axis=1, kind='stable')
        self.active_sources = np.flatnonzero(self.idle)
        self.supply_order = self.active_sources[np.argsort(self.move_cost[self.active_sources, :], axis=0).T]
        self.deadline = deadline
        self.rng = np.random.default_rng(instance.get('seed', 2026))
        self.environment = None
        if gp is not None:
            try:
                self.environment = gp.Env(empty=True)
                self.environment.setParam('OutputFlag', 0)
                self.environment.start()
            except gp.GurobiError:
                self.environment = None
        self.assign = np.full(self.size, -1, dtype=np.int64)
        self.flow = np.diag(self.idle)
        self.best_value = np.inf
        self.best = None
        self.prices = []
        self.source_price = None
        self.groups = [dict() for _ in self.ids]
        self.group_clock = 0

    def solve_mip(self, objective, upper, integrality, matrix, lower_rows, upper_rows,
                  initial, time_limit):
        """Solve a sparse neighborhood; keep a Gurobi-free HiGHS path."""
        if time_limit <= .025:
            return None
        if self.environment is not None and len(objective) <= 2000 and matrix.shape[0] <= 2000:
            try:
                with gp.Model(env=self.environment) as model:
                    model.Params.Threads = 1
                    model.Params.TimeLimit = time_limit
                    model.Params.MIPGap = 1e-5
                    model.Params.FeasibilityTol = 1e-8
                    model.Params.IntFeasTol = 1e-8
                    values = model.addMVar(len(objective), lb=0., ub=upper,
                                           vtype=np.where(integrality, 'B', 'C').tolist(), obj=objective)
                    eq = np.isfinite(lower_rows)
                    model.addMConstr(matrix[eq], values, '=', upper_rows[eq])
                    if np.any(~eq):
                        model.addMConstr(matrix[~eq], values, '<', upper_rows[~eq])
                    if initial is not None:
                        values.Start = initial
                    model.optimize()
                    return values.X if model.SolCount else None
            except gp.GurobiError:
                pass
        if initial is not None:
            objective_row = coo_matrix(objective.reshape(1, -1)).tocsr()
            matrix = vstack((matrix, objective_row), format='csc')
            upper_rows = np.r_[upper_rows, np.dot(objective, initial) - 1e-7]
            lower_rows = np.r_[lower_rows, -np.inf]
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', RuntimeWarning)
            result = milp(objective, integrality=integrality, bounds=Bounds(0., upper),
                          constraints=LinearConstraint(matrix, lower_rows, upper_rows),
                          options={'time_limit': time_limit, 'mip_rel_gap': 1e-5, 'threads': 2})
        return result.x

    def neighborhood(self, core, time_limit, dense=False, initialize=False, priced=False):
        """Free local car counts and routes; nearby fixed centers can accept local demand."""
        left = self.deadline - time.monotonic()
        if left <= .075:
            return 0.
        core = np.sort(np.asarray(core, dtype=int))
        core_size = len(core)
        is_core = np.zeros(self.size, dtype=bool)
        is_core[core] = True
        current_count = self.required_counts() if priced else self.flow.sum(axis=0)
        if initialize:
            customers = core
            target = core
            residual = np.zeros(self.size)
            fixed_user_count = np.zeros(self.size)
        else:
            customers = np.flatnonzero(is_core | is_core[self.assign])
            movable = np.zeros(self.size, dtype=bool)
            movable[customers] = True
            residual = binsum(self.assign[~movable], self.demand[~movable], self.size)
            fixed_user_count = binsum(self.assign[~movable], np.ones(np.count_nonzero(~movable)), self.size)
            if core_size == self.size:
                target = core
            else:
                nearby_outside = self.near[customers, :10].ravel()
                extra = np.unique(np.r_[self.assign[customers], nearby_outside])
                extra = extra[(current_count[extra] > 0) & ~is_core[extra]]
                target = np.r_[core, extra]
        num_customers, num_targets = len(customers), len(target)
        assignment_cost = self.zonal_cost[np.ix_(customers, target)]
        allowed = self.support[np.ix_(customers, target)] <= self.space[target]
        if num_targets > core_size:
            allowed[:, core_size:] &= (self.demand[customers, None] + residual[target[core_size:]]
                                       <= self.capacity[target[core_size:], current_count[target[core_size:]]] + 1e-9)
        if not dense:
            max_near = min(num_targets, max(8, min(24, 850 // num_customers)))
            eligible_cost = np.where(allowed, assignment_cost, np.inf)
            near_idx = np.argpartition(eligible_cost, max_near - 1, axis=1)[:, :max_near]
            chosen = np.zeros_like(allowed)
            chosen[np.arange(num_customers)[:, None], near_idx] = True
            if not initialize:
                chosen |= self.assign[customers, None] == target
            allowed &= chosen
        ar, ac = np.nonzero(allowed)
        if np.any(np.bincount(ar, minlength=num_customers) == 0):
            return -np.inf if initialize else 0.

        if priced:
            sources = self.ids[:0]
        else:
            sources = core[self.idle[core] > 0] if initialize else np.flatnonzero(self.flow[:, core].sum(axis=1) > 0)
        source_size = len(sources)
        previous_flow = self.flow[np.ix_(sources, core)]
        supply = self.idle[sources] if initialize else previous_flow.sum(axis=1)
        flow_cost = self.move_cost[np.ix_(sources, core)]
        if dense or not source_size:
            flow_allowed = np.ones_like(flow_cost, dtype=bool)
        else:
            span = min(core_size, max(6, min(16, 400 // source_size)))
            flow_allowed = previous_flow > 0
            cheapest = np.argpartition(flow_cost, span - 1, axis=1)[:, :span]
            flow_allowed[np.arange(source_size)[:, None], cheapest] = True
            from_best = min(span, source_size)
            cheapest_in = np.argpartition(flow_cost, from_best - 1, axis=0)[:from_best, :]
            flow_allowed[cheapest_in, np.arange(core_size)[None, :]] = True
        fr, fc = np.nonzero(flow_allowed)

        max_spaces = int(self.space[core].max())
        levels = np.arange(1, max_spaces + 1)
        indicator_columns = np.full((core_size, max_spaces + 1), -1, dtype=int)
        br, bm0 = np.nonzero(levels <= self.space[core, None])
        bm = bm0 + 1
        num_a, num_f, num_b = len(ar), len(fr), len(br)
        num_vars = num_a + num_f + num_b + int(priced)
        a_vars = np.arange(num_a)
        f_vars = num_a + np.arange(num_f)
        b_vars = num_a + num_f + np.arange(num_b)
        indicator_columns[br, bm] = b_vars
        objective = np.r_[self.zonal_cost[customers[ar], target[ac]], self.move_cost[sources[fr], core[fc]],
                          np.zeros(num_b)]
        ub = np.r_[np.ones(num_a), np.minimum(supply[fr], self.space[core[fc]]), np.ones(num_b)]
        binary = np.r_[np.ones(num_a, dtype=np.uint8), np.zeros(num_f, dtype=np.uint8),
                       np.ones(num_b, dtype=np.uint8)]
        if priced:
            objective = np.r_[objective, 1.]
            ub = np.r_[ub, np.inf]
            binary = np.r_[binary, np.uint8(0)]

        mat_row, mat_col, mat_val = [], [], []
        row_bound = []

        def push(rows, columns, values):
            if len(columns):
                mat_row.append(np.asarray(rows, dtype=np.int32))
                mat_col.append(np.asarray(columns, dtype=np.int32))
                mat_val.append(np.broadcast_to(values, (len(columns),)))

        def add_rows(rhs):
            offset = sum(len(bounds) for bounds in row_bound)
            row_bound.append(np.atleast_1d(rhs))
            return offset

        push(add_rows(np.ones(num_customers)) + ar, a_vars, 1.)
        num_eq = num_customers
        if not priced:
            push(add_rows(supply) + fr, f_vars, 1.)
            offset = add_rows(np.zeros(core_size))
            push(offset + br, b_vars, 1.)
            push(offset + fc, f_vars, -1.)
            num_eq += source_size + core_size
        else:
            offset = add_rows(self.idle.sum() - current_count[~is_core].sum())
            push(np.full(num_b, offset), b_vars, 1.)
            cuts = self.prices[-12:]
            for intercept, marginal in cuts:
                offset = add_rows(-intercept - np.dot(marginal[~is_core], current_count[~is_core]))
                push(np.full(num_b, offset), b_vars, marginal[core[br]])
                push([offset], [num_vars - 1], -1.)
        offset = add_rows(np.r_[-residual[core], self.capacity[target[core_size:], current_count[target[core_size:]]]
                                - residual[target[core_size:]]])
        increments = self.capacity[core[br], bm] - self.capacity[core[br], bm - 1]
        push(offset + ac, a_vars, self.demand[customers[ar]])
        push(offset + br, b_vars, -increments)
        deeper = bm > 1
        offset = add_rows(np.zeros(np.count_nonzero(deeper)))
        monotonic = offset + np.arange(np.count_nonzero(deeper))
        push(monotonic, b_vars[deeper], 1.)
        push(monotonic, indicator_columns[br[deeper], bm[deeper] - 1], -1.)
        inside = ac < core_size
        need = np.maximum(1, self.support[customers[ar[inside]], target[ac[inside]]])
        cover_cols = indicator_columns[ac[inside], need]
        offset = add_rows(np.zeros(len(cover_cols)))
        link = offset + np.arange(len(cover_cols))
        push(link, a_vars[inside], 1.)
        push(link, cover_cols, -1.)
        offset = add_rows(np.zeros(core_size))
        push(offset + ac[inside], a_vars[inside], 1.)
        accumulated_sizes = np.zeros((core_size, max_spaces + 1))
        sorted_idx = np.lexsort((self.demand[customers[ar[inside]]], ac[inside]))
        inside_target = ac[inside][sorted_idx]
        inside_load = self.demand[customers[ar[inside][sorted_idx]]]
        cut_points = np.searchsorted(inside_target, np.arange(core_size + 1))
        for index in range(core_size):
            cumulative = np.cumsum(inside_load[cut_points[index]:cut_points[index + 1]])
            accumulated_sizes[index] = np.searchsorted(cumulative, self.capacity[core[index]][:max_spaces + 1], side='right')
        push(offset + br, b_vars, -(accumulated_sizes[br, bm] - accumulated_sizes[br, bm - 1]))
        upper_rows = np.concatenate(row_bound).astype(float)
        lower_rows = np.r_[upper_rows[:num_eq], np.full(len(upper_rows) - num_eq, -np.inf)]
        matrix = coo_matrix((np.concatenate(mat_val), (np.concatenate(mat_row), np.concatenate(mat_col))),
                            shape=(len(upper_rows), num_vars)).tocsr()
        initial = None
        if not initialize:
            initial = np.r_[target[ac] == self.assign[customers[ar]], previous_flow[fr, fc],
                            current_count[core[br]] >= bm].astype(float)
            if priced:
                initial = np.r_[initial, self.transfer_value() + 1e-7]
        result = self.solve_mip(objective, ub, binary, matrix, lower_rows, upper_rows,
                                initial, min(time_limit, self.deadline - time.monotonic() - .04))
        if result is None:
            return -np.inf if initialize else 0.
        picked = result[:num_a] > .5
        if np.count_nonzero(picked) != num_customers or not np.array_equal(ar[picked], np.arange(num_customers)):
            return -np.inf if initialize else 0.
        assign = target[ac[picked]]
        if priced and np.array_equal(assign, self.assign[customers]):
            return 0.
        new_count = binsum(br, result[b_vars] > .5, core_size).astype(int)
        new_flow = np.zeros_like(previous_flow)
        new_flow[fr, fc] = np.rint(result[f_vars]).astype(int)
        if not priced and not (np.array_equal(new_flow.sum(axis=1), supply) and np.array_equal(new_flow.sum(axis=0), new_count)):
            new_flow = self.integral_transport(sources, core, supply, new_count, fr, fc)
            if new_flow is None:
                return -np.inf if initialize else 0.
        target_counts = np.r_[new_count, current_count[target[core_size:]]]
        loads = binsum(ac[picked], self.demand[customers], num_targets) + residual[target]
        counts = binsum(ac[picked], np.ones(len(customers)), num_targets) + fixed_user_count[target]
        if np.any(loads > self.capacity[target, target_counts] + 8e-9) or np.any((counts > 0) & (target_counts == 0)):
            return -np.inf if initialize else 0.
        if priced:
            if self.deadline - time.monotonic() < .4:
                return 0.
            previous_assignment = self.assign[customers].copy()
            old_value = self.value()
            self.assign[customers] = assign
            self.remember_groups(np.unique(np.r_[previous_assignment, assign]))
            candidate_flow = self.optimal_transport(enrich=True)
            if candidate_flow is not None:
                gain = old_value - (self.zonal_cost[self.ids, self.assign].sum() + self.transfer_value(candidate_flow))
                if gain > 1e-8:
                    self.flow = candidate_flow
                    return gain
            self.assign[customers] = previous_assignment
            return 0.
        local_move_cost = self.move_cost[np.ix_(sources, core)]
        value = self.zonal_cost[customers, assign].sum() + np.sum(local_move_cost * new_flow)
        if not initialize:
            old_value = self.zonal_cost[customers, self.assign[customers]].sum() + np.sum(local_move_cost * previous_flow)
            gain = old_value - value
            if gain <= 1e-8:
                return 0.
        else:
            gain = 0.
        self.flow[np.ix_(sources, core)] = new_flow
        self.assign[customers] = assign
        if not initialize:
            self.remember_groups(target)
        return gain

    def integral_transport(self, sources, targets, supply, count, from_idx, to_idx):
        if np.min(count) < 0:
            return None
        size = len(sources)
        variable = np.arange(len(from_idx))
        matrix = coo_matrix((np.ones(2 * len(variable)), (np.r_[from_idx, size + to_idx], np.tile(variable, 2))),
                            shape=(size + len(targets), len(variable))).tocsc()
        if count.sum() == 0:
            return np.zeros((size, len(targets)), dtype=int)
        if len(variable) == 0:
            return None
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            result = linprog(self.move_cost[sources[from_idx], targets[to_idx]], A_eq=matrix, b_eq=np.r_[supply, count],
                             method='highs-ds', options={'threads': 2, 'time_limit': min(4., max(.05, self.deadline - time.monotonic()))})
        if not result.success:
            return None
        flow = np.zeros((size, len(targets)), dtype=int)
        flow[from_idx, to_idx] = np.rint(result.x).astype(int)
        if not np.array_equal(flow.sum(axis=0), count) or not np.array_equal(flow.sum(axis=1), supply):
            return None
        return flow

    def required_counts(self):
        load = binsum(self.assign, self.demand, self.size)
        has_users = np.bincount(self.assign, minlength=self.size) > 0
        return np.maximum(has_users, np.sum(self.capacity < load[:, None] - 1e-10, axis=1))

    def transfer_value(self, flow=None):
        return float(np.sum(self.move_cost * (self.flow if flow is None else flow)))

    def optimal_transport(self, enrich=False):
        """Price the full transportation network on an adaptive sparse arc set."""
        required = self.required_counts()
        if np.any(required > self.space) or required.sum() > self.idle.sum():
            return None
        current_from, current_to = np.nonzero(self.flow)
        active_sources = self.active_sources
        active_count = len(active_sources)
        number = min(24, self.size)
        cost_rows = self.move_cost[active_sources]
        can_serve = required > 0
        allowed = np.zeros_like(cost_rows, dtype=bool)
        nearest_all = np.argpartition(cost_rows, number - 1, axis=1)[:, :number]
        allowed[np.arange(active_count)[:, None], nearest_all] = True
        number = min(number, len(active_sources))
        nearest_source = np.argpartition(cost_rows[:, can_serve], number - 1, axis=0)[:number]
        allowed[nearest_source, np.flatnonzero(can_serve)] = True
        allowed[np.searchsorted(active_sources, current_from), current_to] = True
        if enrich and self.source_price is not None:
            reduced_origin = cost_rows - self.source_price[:, None]
            top = np.argpartition(reduced_origin, 7, axis=0)[:8, :]
            allowed[top, np.arange(self.size)[None, :]] = True
        size = self.size
        best_flow = None
        for iteration in range(5 if enrich else 1):
            left = self.deadline - time.monotonic()
            if left < .12:
                break
            source_index, to_idx = np.nonzero(allowed)
            num_flow = len(source_index)
            var_ids = np.arange(num_flow)
            matrix_src = coo_matrix((np.ones(num_flow), (source_index, var_ids)), shape=(active_count, num_flow)).tocsc()
            matrix_dst = coo_matrix((np.ones(num_flow), (to_idx, var_ids)), shape=(size, num_flow)).tocsc()
            with warnings.catch_warnings():
                warnings.simplefilter('ignore')
                result = linprog(cost_rows[source_index, to_idx], A_eq=matrix_src, b_eq=self.idle[active_sources],
                                 A_ub=vstack((matrix_dst, -matrix_dst), format='csc'), b_ub=np.r_[self.space, -required],
                                 method='highs-ds', options={'threads': 2, 'time_limit': min(4., left - .05)})
            if not result.success:
                if enrich and iteration == 0 and result.status == 2:
                    allowed[:, can_serve] = True
                    continue
                break
            flow = np.zeros_like(self.flow)
            flow[active_sources[source_index], to_idx] = np.rint(result.x).astype(int)
            if (not np.array_equal(flow.sum(axis=1), self.idle) or np.any(flow.sum(axis=0) < required)
                    or np.any(flow.sum(axis=0) > self.space)):
                break
            best_flow = flow
            source_price = result.eqlin.marginals
            upper_dual = result.ineqlin.marginals[:size]
            lower_dual = -result.ineqlin.marginals[size:]
            available_cost = cost_rows - source_price[:, None]
            price_limit = available_cost.min(axis=0) - 1e-8
            full_upper = np.minimum(upper_dual, price_limit)
            full_lower = np.maximum(0., price_limit - full_upper)
            intercept = float(self.idle[active_sources] @ source_price + self.space @ full_upper)
            self.prices.append((intercept, full_lower))
            self.source_price = source_price
            if not enrich:
                break
            reduced_cost = available_cost - (upper_dual + lower_dual)
            new_arc = (reduced_cost < -1e-7) & ~allowed
            if not np.any(new_arc):
                break
            top = np.argpartition(reduced_cost, 9, axis=0)[:10, :]
            allowed[top, np.arange(size)[None, :]] |= new_arc[top, np.arange(size)[None, :]]
        return best_flow

    def transport_polish(self, enrich=False):
        flow = self.optimal_transport(enrich)
        if flow is None:
            return 0.
        gain = self.transfer_value() - self.transfer_value(flow)
        if gain > 1e-8:
            self.flow = flow
        return max(gain, 0.)

    def remember_groups(self, sites):
        self.group_clock += 1
        for site in sites:
            group = tuple(np.flatnonzero(self.assign == site))
            if not group:
                continue
            bank = self.groups[site]
            bank.pop(group, None)
            bank[group] = self.group_clock
            if len(bank) > 32:
                del bank[next(iter(bank))]

    def recombine(self, allowance):
        """Select complete site configurations from the local-search history."""
        try:
            from scipy.optimize._highspy import _core as highs
        except ImportError:
            return 0.
        size = self.size
        sources = self.active_sources
        active_count = len(sources)
        if not active_count:
            return 0.
        costs = self.move_cost[sources]
        delivered = costs if self.source_price is None else costs - self.source_price[:, None]
        allowed = np.zeros_like(costs, dtype=bool)
        nearest = min(14, active_count)
        cheap_to = np.argpartition(delivered, nearest - 1, axis=0)[:nearest]
        allowed[cheap_to, self.ids] = True
        current_from, current_to = np.nonzero(self.flow)
        allowed[np.searchsorted(sources, current_from), current_to] = True
        allowed[np.arange(active_count), sources] = True
        supplier_ids, destination_ids = np.nonzero(allowed)
        inbound_count = len(supplier_ids)
        column_start = []
        row_indices, coefficients, config_cost, selected = [], [], [], []
        sites, bundles = [], []
        rank_neighbors = np.argsort(self.zonal_cost, axis=0)[:13].T
        for site in self.ids:
            incumbent = tuple(np.flatnonzero(self.assign == site))
            pool = set(self.groups[site])
            if incumbent:
                pool.add(incumbent)
                pool.update(tuple(member for member in incumbent if member != omitted) for omitted in incumbent)
            for customer in rank_neighbors[site, :6]:
                pool.add((customer,))
            for customer in rank_neighbors[site, :8]:
                if incumbent and customer not in incumbent:
                    pool.add(tuple(sorted((*incumbent, customer))))
            if not incumbent:
                close = rank_neighbors[site, :7]
                for partner in close[1:]:
                    pool.add(tuple(sorted((close[0], partner))))
            for group in sorted(pool):
                if not group:
                    continue
                members = np.asarray(group, dtype=int)
                load = self.demand[members].sum()
                count = max(1, int(np.searchsorted(self.capacity[site], load - 1e-10)))
                if count > self.space[site]:
                    continue
                column_start.append(len(row_indices))
                row_indices.extend(group)
                row_indices.extend((size + site, 2 * size + site))
                coefficients.extend([1.] * (len(group) + 1))
                coefficients.append(float(count))
                config_cost.append(self.zonal_cost[members, site].sum())
                selected.append(float(group == incumbent))
                sites.append(site)
                bundles.append(members)
        config_count = len(config_cost)
        start_array = np.r_[column_start, len(row_indices) + 3 * np.arange(inbound_count + 1)].astype(np.int32)
        transport_rows = np.column_stack((3 * size + supplier_ids, 2 * size + destination_ids,
                                           3 * size + active_count + destination_ids)).ravel()
        matrix = highs.HighsSparseMatrix()
        matrix.format_ = highs.MatrixFormat.kColwise
        matrix.num_col_ = config_count + inbound_count
        matrix.num_row_ = 4 * size + active_count
        matrix.start_ = start_array
        matrix.index_ = np.r_[row_indices, transport_rows].astype(np.int32)
        matrix.value_ = np.r_[coefficients, np.tile([1., -1., 1.], inbound_count)]
        lp = highs.HighsLp()
        lp.num_col_, lp.num_row_, lp.a_matrix_ = matrix.num_col_, matrix.num_row_, matrix
        lp.col_cost_ = np.r_[config_cost, costs[supplier_ids, destination_ids]]
        lp.col_lower_ = np.zeros(lp.num_col_)
        lp.col_upper_ = np.r_[np.ones(config_count), self.idle[sources[supplier_ids]]]
        lp.row_lower_ = np.r_[np.ones(size), np.full(2 * size, -np.inf), self.idle[sources], np.full(size, -np.inf)]
        lp.row_upper_ = np.r_[np.ones(2 * size), np.zeros(size), self.idle[sources], self.space]
        lp.integrality_ = [highs.HighsVarType.kInteger] * config_count + [highs.HighsVarType.kContinuous] * inbound_count
        engine = highs._Highs()
        engine.setOptionValue('output_flag', False)
        engine.setOptionValue('threads', 2)
        engine.setOptionValue('mip_rel_gap', .001)
        engine.setOptionValue('mip_feasibility_tolerance', 1e-8)
        engine.setOptionValue('time_limit', min(allowance, max(.05, self.deadline - time.monotonic() - 1.)))
        if engine.passModel(lp) != highs.HighsStatus.kOk:
            return 0.
        initial = np.r_[selected, self.flow[sources[supplier_ids], destination_ids]].astype(float)
        engine.setSolution(lp.num_col_, np.arange(lp.num_col_, dtype=np.int32), initial)
        engine.run()
        solution = engine.getSolution()
        if not solution.value_valid:
            return 0.
        values = np.asarray(solution.col_value)
        if np.dot(values, lp.col_cost_) >= self.value() - 1e-8:
            return 0.
        assigned = np.full(size, -1, dtype=int)
        for column in np.flatnonzero(values[:config_count] > .5):
            if np.any(assigned[bundles[column]] >= 0):
                return 0.
            assigned[bundles[column]] = sites[column]
        if np.any(assigned < 0):
            return 0.
        old_assign = self.assign
        old_value = self.value()
        self.assign = assigned
        flow = self.optimal_transport(enrich=True)
        if flow is not None:
            improvement = old_value - (self.zonal_cost[self.ids, assigned].sum() + self.transfer_value(flow))
            if improvement > 1e-8:
                self.flow = flow
                self.remember_groups(self.ids)
                return improvement
        self.assign = old_assign
        return 0.

    def partition(self, block_size, angle, jitter):
        rotation = np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])
        coordinates = self.xy @ rotation
        if jitter:
            coordinates += self.rng.normal(0., jitter, size=coordinates.shape)
        blocks = []

        def split(zones):
            if len(zones) <= block_size:
                blocks.append(np.sort(zones))
                return
            axis = np.argmax(np.ptp(coordinates[zones], axis=0))
            ordered = zones[np.argsort(coordinates[zones, axis], kind='stable')]
            split_at = len(zones) // 2
            split(ordered[:split_at])
            split(ordered[split_at:])

        split(self.ids)
        return blocks

    def greedily_initialize(self, order, provisioning, future_factor):
        count = np.zeros(self.size, dtype=int)
        left = self.idle.copy()
        load = np.zeros(self.size)
        flow = np.zeros_like(self.flow)
        assign = np.full(self.size, -1, dtype=int)
        fast = np.flatnonzero(self.rates > np.quantile(self.rates, .55))
        near_fast = fast[np.argsort(self.zonal_cost[:, fast], axis=1)[:, :45]]
        near_initial = self.active_sources[np.argsort(self.zonal_cost[:, self.active_sources], axis=1)[:, :25]]
        options = np.c_[self.near[:, :50], near_fast, near_initial]
        max_slots = int(self.space.max())
        rows = np.arange(self.size)
        mean_demand = self.demand.mean()
        for customer in order:
            for target in (np.unique(options[customer]), rows):
                need = np.maximum(1, np.sum(self.capacity[target] < load[target, None] + self.demand[customer] - 1e-10,
                                            axis=1))
                usable = (need <= self.space[target]) & (need <= count[target] + left.sum())
                target, need = target[usable], need[usable]
                if not len(target):
                    continue
                buy = np.maximum(0, need - count[target])
                estimate = self.zonal_cost[customer, target].copy()
                buying = np.flatnonzero(buy > 0)
                if len(buying):
                    buying_targets = target[buying]
                    ordered_sources = self.supply_order[buying_targets]
                    cumul = np.cumsum(left[ordered_sources], axis=1, dtype=np.int16)
                    expenses = np.zeros(len(buying))
                    for slot in range(1, int(buy.max()) + 1):
                        bidders = np.flatnonzero(buy[buying] >= slot)
                        positions = (cumul[bidders] < slot).sum(axis=1)
                        expenses[bidders] += self.move_cost[ordered_sources[bidders, positions], buying_targets[bidders]]
                    new_capacity = self.capacity[buying_targets, need[buying]]
                    old_capacity = self.capacity[buying_targets, count[buying_targets]]
                    reuse = np.maximum(1., (new_capacity - old_capacity) / (mean_demand * future_factor))
                    estimate[buying] += (expenses + provisioning * buy[buying]) / reuse
                winner = int(np.argmin(estimate))
                site = target[winner]
                units = buy[winner]
                if units:
                    suppliers = self.supply_order[site]
                    for source in suppliers[left[suppliers] > 0]:
                        take = min(left[source], units)
                        left[source] -= take
                        flow[source, site] += take
                        units -= take
                        if units == 0:
                            break
                    count[site] += buy[winner]
                load[site] += self.demand[customer]
                assign[customer] = site
                break
            if assign[customer] < 0:
                return False
        flow[rows, rows] += left
        if np.any(flow.sum(axis=0) > self.space):
            return False
        self.assign, self.flow = assign, flow
        return True

    def initialize(self, output):
        """Find a feasible incumbent by solving strips spanning supply and demand."""
        center = np.average(self.xy, axis=0, weights=self.idle)
        direction = self.xy.mean(axis=0) - center
        angle = np.arctan2(direction[1], direction[0])
        horizontal = self.xy @ np.array([np.cos(angle), np.sin(angle)])
        for index, (order, penalty, future) in enumerate((
            (np.argsort(-horizontal), 7., 1.05), (np.argsort(-self.demand), 9., 1.12),
            (np.argsort(horizontal), 5., 1.1), (self.rng.permutation(self.size), 5., .96),
            (np.argsort(-horizontal), 2., .84), (np.argsort(-self.demand), 2., .9),
        )):
            if index and self.deadline - time.monotonic() < 1.:
                break
            if self.greedily_initialize(order, penalty, future):
                self.save(output)
                self.transport_polish()
                self.save(output)
        if self.best is not None:
            self.assign, self.flow = (array.copy() for array in self.best)
            return True
        for round_id in range(5):
            if self.deadline - time.monotonic() < .1:
                break
            self.assign[:] = -1
            self.flow = np.diag(self.idle)
            tilt = angle + [0., -.1, .1, -.2, .2][round_id]
            order = np.argsort((self.xy - center) @ np.array([-np.sin(tilt), np.cos(tilt)]))
            blocks = np.array_split(order, max(1, self.size // (25 if round_id < 2 else 34)))
            unfinished = []
            allowance = min(.75, max(.16, (self.deadline - time.monotonic()) / (len(blocks) + 3)))
            for block in blocks:
                gain = self.neighborhood(block, allowance, dense=round_id < 2, initialize=True)
                if not np.isfinite(gain):
                    unfinished.append(block)
            for block in unfinished:
                if self.deadline - time.monotonic() < .1:
                    break
                if np.all(self.assign[block] >= 0):
                    continue
                index = next(index for index, group in enumerate(blocks) if np.array_equal(block, group))
                neighbors = blocks[max(0, index - 1):index + 2]
                merged = np.unique(np.concatenate(neighbors))
                self.neighborhood(merged, max(allowance, 2.), dense=False, initialize=True)
            if np.all(self.assign >= 0):
                return True
        return False

    def value(self):
        return float(self.zonal_cost[self.ids, self.assign].sum() + self.transfer_value())

    def save(self, output):
        assign, flow = self.assign, self.flow
        if np.any(assign < 0) or np.any(assign >= self.size) or np.any(flow < 0):
            raise ValueError('Invalid assignment or relocation quantities')
        value = self.value()
        if value >= self.best_value - 1e-8:
            return False
        dispatched = flow.sum(axis=1) - flow.diagonal()
        received = flow.sum(axis=0) - flow.diagonal()
        counts = self.idle - dispatched + received
        assert np.array_equal(flow.sum(axis=1), self.idle) and np.all(dispatched <= self.idle)
        assert np.all((counts >= 0) & (counts <= self.space)) and np.all(counts[assign] >= 1)
        loads = binsum(assign, self.demand, self.size)
        slot_arrays = []
        for zone, number in enumerate(counts):
            limit = self.space[zone]
            lower = upper = number
            if number > 0 and loads[zone] > self.rates[zone] * self.rho[number] - 1e-9:
                hull = self.hulls[zone]
                index = np.searchsorted(hull, number)
                if index < len(hull) and hull[index] != number:
                    lower, upper = hull[index - 1], hull[index]
            mix = (number - lower) / (upper - lower) if upper > lower else 0.
            slots = np.r_[np.ones(lower), np.full(upper - lower, mix), np.zeros(limit - upper)]
            assert abs(slots.sum() - number) <= 1e-8
            assert loads[zone] <= self.rates[zone] * np.dot(np.diff(self.rho[:limit + 1]), slots) + 2e-8
            slot_arrays.append(slots)
        from_idx, to_idx = np.nonzero((flow > 0) & (~np.eye(self.size, dtype=bool)))
        archive = io.BytesIO()
        np.savez_compressed(archive, assignment=assign.astype(np.int64), from_zone=from_idx.astype(np.int64),
                            to_zone=to_idx.astype(np.int64), cars=flow[from_idx, to_idx].astype(np.int64),
                            servers=np.concatenate(slot_arrays), dispatched=dispatched, received=received)
        payload = {'objective': value, 'npz_base64': base64.b64encode(archive.getvalue()).decode('ascii')}
        temporary = output.with_name(output.name + '.tmp')
        temporary.write_text(json.dumps(payload, separators=(',', ':')) + '\n')
        os.replace(temporary, output)
        self.best_value = value
        self.best = (assign.copy(), flow.copy())
        print(f'{time.monotonic() - STARTED:7.2f}s objective {value:.8f}, moved {dispatched.sum()}', flush=True)
        return True

    def optimize(self, output):
        if not self.initialize(output):
            raise RuntimeError('No feasible initial relocation found')
        self.save(output)
        self.transport_polish()
        self.save(output)
        sweep = 0
        while self.deadline - time.monotonic() > .35:
            allowance = [.25, .45, .65, 1.15, 1.7, 2.1][min(sweep // 3, 5)]
            gain = 0.
            if sweep % 3 != 2:
                block_size = 37 if sweep % 2 == 0 else 65
                blocks = self.partition(block_size, self.rng.uniform(0., np.pi / 2), self.rng.uniform(0., 1.8))
                self.rng.shuffle(blocks)
            else:
                block_size = [35, 47, 58, 30, 64][(sweep // 3) % 5]
                rounds = self.size // (block_size // 2)
                centers = self.rng.choice(self.size, rounds, replace=False)
                blocks = [self.near[center, :block_size] for center in centers]
            for index, block in enumerate(blocks):
                if self.deadline - time.monotonic() < .3:
                    break
                improvement = self.neighborhood(block, allowance, dense=len(block) <= 29)
                gain += improvement
                if improvement > 1e-8 and (index % 7 == 6 or self.deadline - time.monotonic() < 2.):
                    self.save(output)
            if self.deadline - time.monotonic() > .4:
                gain += self.transport_polish(enrich=True)
            if sweep >= 3 and self.deadline - time.monotonic() > 4.:
                centers = self.rng.choice(self.size, 16 + min(sweep // 3, 8), replace=False)
                if sweep >= 7:
                    expensive = self.zonal_cost[self.ids, self.assign]
                    likely = np.maximum(expensive - np.quantile(expensive, .55), 0.) + .1
                    focused = self.rng.choice(self.size, len(centers) // 3, p=likely / likely.sum(), replace=False)
                    centers[-len(focused):] = focused
                for index, center in enumerate(centers):
                    if self.deadline - time.monotonic() < 1.2:
                        break
                    core = self.near[center, :[32, 49, 63][sweep % 3]]
                    if sweep >= 7 and index >= len(centers) - len(focused):
                        serving = self.assign[center]
                        core = np.unique(np.r_[core[:24], self.near[serving, :24]])
                    elif index % 3 == 2:
                        other_half = self.ids[np.abs(self.xy[:, 0] - self.xy[center, 0]) > 19.]
                        if len(other_half):
                            other = other_half[np.argmin(np.abs(self.xy[other_half, 1] - self.xy[center, 1]) +
                                                        self.rng.uniform(0., 7., len(other_half)))]
                            core = np.unique(np.r_[core[:28], self.near[other, :24]])
                    gain += self.neighborhood(core, min(1.4, allowance), priced=True)
                    if index % 6 == 5:
                        self.save(output)
            self.save(output)
            sweep += 1
            if sweep in (7, 15, 27, 42, 62) and self.deadline - time.monotonic() > 90.:
                self.remember_groups(self.ids)
                gain += self.recombine(36. if sweep == 7 else 64.)
                self.save(output)
            if sweep >= 35 and gain <= 1e-7:
                break


def main():
    source, output = map(Path, sys.argv[1:])
    instance = json.loads(source.read_text())
    reserve = min(20., max(2., .012 * BUDGET))
    with np.load(source.parent / instance['data_file'], allow_pickle=False) as data:
        model = Relocation(instance, data, STARTED + max(.5, BUDGET - reserve))
    model.optimize(output)


if __name__ == '__main__':
    main()
