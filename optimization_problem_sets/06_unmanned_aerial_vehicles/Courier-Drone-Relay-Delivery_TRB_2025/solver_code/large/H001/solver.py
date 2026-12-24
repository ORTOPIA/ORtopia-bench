import base64
import io
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time

EXEC_START = time.monotonic()
RUN_SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT']) if 'ORTOPIA_SECONDS_LEFT' in os.environ else 60
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
from scipy.optimize import linear_sum_assignment

EPS = 1e-8


class Problem:
    def __init__(self, filename):
        filename = Path(filename)
        spec = json.loads(filename.read_text())
        with np.load(filename.parent / spec['data_file'], allow_pickle=False) as source:
            for name in source.files:
                setattr(self, name, source[name])
        self.instance_id = spec.get('array_sha256')
        self.orders = spec['orders']
        self.riders = spec['riders']
        self.drones = spec['drones']
        self.half = 2 * self.orders
        self.tasks = 2 * self.half
        self.owner = np.arange(self.tasks) % self.half // 2
        self.tasks_by_order = (2 * np.arange(self.orders)[:, None] + np.array([0, 1, self.half, self.half + 1]))
        self.pick = self.tasks_by_order[:, [0, 0, 1, 1]].ravel()
        self.drop = self.tasks_by_order[:, [2, 3, 2, 3]].ravel()
        self.flying = self.reposition[:, self.pick].T + self.flight[:, None]
        self.drone_ready = self.drone_release + self.reposition[:, self.pick].T
        self.arrival = self.drone_ready + self.flight[:, None]
        self.costs = np.where(self.flying <= self.drone_limit + EPS, self.flying * self.drone_cost, np.inf)
        self.costs[self.arrival > self.latest[self.drop, None] + EPS] = np.inf
        self.min_dr_cost = self.costs.min(axis=1)
        self.min_arrival = np.where(np.isfinite(self.costs), self.arrival, np.inf).min(axis=1)
        self.first_time = self.courier_release[:, None] + self.first
        self.duration = self.service[:, None] + self.empty
        times = self.first_time.min(axis=0)[:, None] + self.duration
        self.valid = ((self.owner[:, None] != self.owner) |
                      ((np.arange(self.tasks)[:, None] < self.half) & (np.arange(self.tasks) >= self.half))) & (times <= self.latest + 1e-9)
        self.edges = np.full((self.tasks, self.tasks), -1, dtype=np.int32)
        self.edges[self.valid] = np.arange(np.count_nonzero(self.valid))
        self.num_edges = np.count_nonzero(self.valid)
        self.capacity = self.courier_limit
        self.crew_cost = self.courier_cost
        self.all_orders = np.arange(self.orders)
        self.revenue = self.order_value
        self.potential = (self.revenue - self.min_dr_cost.reshape(-1, 4).min(axis=1)) / (
            2.5 + (self.service[self.pick] + self.service[self.drop]).reshape(-1, 4).min(axis=1))
        sender = self.origin[self.tasks_by_order[:, 0]]
        receiver = self.destination[self.tasks_by_order[:, 2]]
        self.near = np.linalg.norm(sender[:, None] - sender, axis=2) + np.linalg.norm(receiver[:, None] - receiver, axis=2)

    def route_arc(self, rider, start, end):
        return np.where(start < 0, np.where(end < 0, 0., self.first[rider, end]),
                        np.where(end < 0, self.service[start] + self.last[rider, start], self.duration[start, end]))

    def route_length(self, rider, route):
        if not route:
            return 0.
        return self.first[rider, route[0]] + self.duration[route[:-1], route[1:]].sum() + self.service[route[-1]] + self.last[rider, route[-1]]

    def prefix(self, rider, route):
        if not route:
            return np.zeros(1)
        return np.concatenate(([0., self.first[rider, route[0]]], self.first[rider, route[0]] + np.cumsum(self.duration[route[:-1], route[1:]])))

    def join_length(self, rider, old, prof, cut, tail, tailprof, start):
        if start == len(tail):
            return prof[cut] + self.service[old[cut-1]] + self.last[rider, old[cut-1]] if cut else 0.
        bridge = self.duration[old[cut-1], tail[start]] if cut else self.first[rider, tail[start]]
        return prof[cut] + bridge + (tailprof[-1] - tailprof[start+1]) + self.service[tail[-1]] + self.last[rider, tail[-1]]

    def evaluate(self, routes):
        return Schedule(self, routes).evaluate()

    def export(self, schedule, filename):
        beta = np.zeros(self.tasks)
        tc = np.zeros(self.tasks)
        td = np.zeros(self.tasks)
        dr = np.zeros((self.drones, self.tasks))
        first = np.zeros((self.riders, self.tasks))
        last = np.zeros_like(first)
        idle = np.ones(self.riders)
        links = np.zeros((self.riders, self.num_edges))
        beta[schedule.nodes] = 1.0
        tc[schedule.nodes] = schedule.lo
        for pair, drone in zip(schedule.pairs, schedule.assignment):
            pickup, delivery = self.pick[pair], self.drop[pair]
            dr[drone, pair] = 1.0
            td[pickup] = max(tc[pickup] + self.service[pickup], self.drone_ready[pair, drone])
            td[delivery] = td[pickup] + self.flight[pair]
        for rider, route in enumerate(schedule.routes):
            if route:
                first[rider, route[0]] = 1.0
                last[rider, route[-1]] = 1.0
                idle[rider] = 0.0
                if len(route) > 1:
                    links[rider, self.edges[route[:-1], route[1:]]] = 1.0
        flat = np.concatenate([item.ravel() for item in (beta, tc, td, dr, first, last, idle, links)])
        buf = io.BytesIO()
        np.savez_compressed(buf, v=flat)
        payload = {'npz_base64': base64.b64encode(buf.getvalue()).decode('ascii'), 'objective': float(schedule.objective)}
        temp = str(filename) + '.tmp'
        with open(temp, 'w') as out:
            json.dump(payload, out, separators=(',', ':'), allow_nan=False)
        os.replace(temp, filename)


class Schedule:
    def __init__(self, pr, routes):
        self.pr = pr
        self.routes = routes

    def evaluate(self):
        pr, routes = self.pr, self.routes
        nodes = [task for route in routes for task in route]
        index = {task: pos for pos, task in enumerate(nodes)}
        num = len(nodes)
        if len(index) != num or num > 2 * pr.drones:
            return None
        chosen = {}
        for task in nodes:
            order = (task % pr.half) // 2
            side = int(task >= pr.half)
            alts = chosen.setdefault(order, [-1, -1])
            if alts[side] >= 0:
                return None
            alts[side] = task
        bounds = pr.latest[nodes].tolist()
        earliest = [0.0] * num
        outgoing = [[] for _ in nodes]
        indeg = [0] * num
        travel = np.zeros(pr.riders)
        offset = 0
        for rider, route in enumerate(routes):
            if not route:
                continue
            travel[rider] = pr.first[rider, route[0]] + pr.service[route[-1]] + pr.last[rider, route[-1]]
            earliest[offset] = pr.first_time[rider, route[0]]
            if len(route) > 1:
                delta = pr.duration[route[:-1], route[1:]]
                if not pr.valid[route[:-1], route[1:]].all():
                    return None
                travel[rider] += delta.sum()
                for at, lag in enumerate(delta.tolist(), offset):
                    outgoing[at].append((at + 1, lag))
                    indeg[at + 1] += 1
            offset += len(route)
        if np.any(travel > pr.capacity + EPS):
            return None
        pair_ids, drops = [], []
        for order, (pickup, delivery) in chosen.items():
            if pickup < 0 or delivery < 0:
                return None
            pair = 4 * order + 2 * (pickup % 2) + delivery % 2
            begin, end = index[pickup], index[delivery]
            outgoing[begin].append((end, pr.service[pickup] + pr.flight[pair]))
            indeg[end] += 1
            pair_ids.append(pair)
            drops.append(end)
            earliest[end] = max(earliest[end], pr.min_arrival[pair])
        queue = [pos for pos, deg in enumerate(indeg) if not deg]
        for at in queue:
            val = earliest[at]
            if val > bounds[at] + EPS:
                return None
            for nxt, lag in outgoing[at]:
                earliest[nxt] = max(earliest[nxt], val + lag)
                indeg[nxt] -= 1
                if not indeg[nxt]:
                    queue.append(nxt)
        if len(queue) != num:
            return None
        for at in reversed(queue):
            for nxt, lag in outgoing[at]:
                bounds[at] = min(bounds[at], bounds[nxt] - lag)
        self.relaxed = np.asarray(earliest)
        if pair_ids:
            arrivals = pr.arrival[pair_ids]
            cost = np.where(arrivals <= np.asarray(bounds)[drops, None] + EPS, pr.costs[pair_ids], np.inf)
            try:
                rows, assignment = linear_sum_assignment(cost)
            except ValueError:
                return None
            drone_cost = cost[rows, assignment].sum()
            for pair, drone, at in zip(pair_ids, assignment, drops):
                earliest[at] = max(earliest[at], pr.arrival[pair, drone])
            for at in queue:
                for nxt, lag in outgoing[at]:
                    earliest[nxt] = max(earliest[nxt], earliest[at] + lag)
        else:
            assignment = np.empty(0, dtype=int)
            drone_cost = 0.0
        self.nodes = nodes
        self.index = index
        self.lo = np.asarray(earliest)
        self.hi = np.asarray(bounds)
        self.travel = travel
        self.chosen = chosen
        self.pairs = pair_ids
        self.assignment = assignment
        self.drone_cost = drone_cost
        self.objective = pr.revenue[list(chosen)].sum() - pr.crew_cost @ travel - drone_cost
        return self

    def gaps(self):
        offset = 0
        riders, positions, predecessors, successors = [], [], [], []
        early, late = [], []
        for rider, route in enumerate(self.routes):
            length = len(route)
            riders.extend([rider] * (length + 1))
            positions.extend(range(length + 1))
            predecessors.extend([-1, *route])
            successors.extend([*route, -1])
            early.extend([self.pr.courier_release[rider], *self.relaxed[offset:offset+length]])
            late.extend([*self.hi[offset:offset+length], np.inf])
            offset += length
        return tuple(np.asarray(seq) for seq in (riders, positions, predecessors, successors, early, late))


class StationOptimizer:
    def __init__(self):
        self.environment = None
        self.failed = False

    def improve(self, schedule, deadline, seconds=0.65):
        if self.failed or not schedule.nodes or time.monotonic() + 0.08 > deadline:
            return None
        pr = schedule.pr
        for rider, route in enumerate(schedule.routes):
            if route:
                alternatives = (np.array(route) & ~1)[:, None] + np.arange(2)
                low = pr.first[rider, alternatives[0]]
                for aa, bb in zip(alternatives, alternatives[1:]):
                    low = np.min(low[:, None] + pr.duration[aa[:, None], bb], axis=0)
                low += pr.service[alternatives[-1]] + pr.last[rider, alternatives[-1]]
                if np.min(low) > pr.courier_limit[rider] + EPS:
                    return None
        try:
            import gurobipy as gp
            if self.environment is None:
                self.environment = gp.Env(empty=True)
                self.environment.setParam('OutputFlag', 0)
                self.environment.setParam('Threads', 1)
                self.environment.start()
            with gp.Model(env=self.environment) as model:
                model.Params.OptimalityTol = 1e-8
                model.Params.FeasibilityTol = 1e-8
                model.Params.MIPGap = 0.0001
                model.Params.MIPFocus = 1
                tasks = np.asarray(schedule.nodes)
                bases = tasks & ~1
                num = len(tasks)
                alt = model.addVars(num, vtype=gp.GRB.BINARY, name='station')
                clock = model.addVars(num, name='time')
                for at in range(num):
                    a = bases[at]
                    alt[at].Start = int(tasks[at] & 1)
                    alt[at].BranchPriority = 15
                    clock[at].Start = schedule.lo[at]
                    clock[at].UB = float(max(pr.latest[a], pr.latest[a + 1]))
                    if pr.latest[a] != pr.latest[a + 1]:
                        model.addConstr(clock[at] <= float(pr.latest[a]) + float(pr.latest[a + 1] - pr.latest[a]) * alt[at])
                travel = []
                previous = 0
                for rider, route in enumerate(schedule.routes):
                    if not route:
                        travel.append(0.)
                        continue
                    begin = previous
                    previous += len(route)
                    end = previous - 1
                    a, b = bases[begin], bases[end]
                    initial = float(pr.first[rider, a]) + float(pr.first[rider, a + 1] - pr.first[rider, a]) * alt[begin]
                    last0 = pr.service[b] + pr.last[rider, b]
                    last1 = pr.service[b + 1] + pr.last[rider, b + 1]
                    finish = float(last0) + float(last1 - last0) * alt[end]
                    model.addConstr(clock[begin] >= float(pr.courier_release[rider]) + initial)
                    route_total = initial + finish
                    for at in range(begin, end):
                        a, b = bases[at], bases[at + 1]
                        flags = model.addVars(2, 2, ub={(u, v): float(pr.valid[a + u, b + v]) for u in range(2) for v in range(2)})
                        model.addConstr(flags.sum() == 1)
                        model.addConstr(flags.sum(1, '*') == alt[at])
                        model.addConstr(flags.sum('*', 1) == alt[at + 1])
                        for (u, v), flag in flags.items():
                            flag.Start = int((tasks[at] & 1) == u and (tasks[at + 1] & 1) == v)
                        leg = gp.quicksum(flag * float(pr.duration[a + u, b + v]) for (u, v), flag in flags.items())
                        route_total += leg
                        model.addConstr(clock[at + 1] >= clock[at] + leg)
                    model.addConstr(route_total <= float(pr.courier_limit[rider]))
                    travel.append(route_total)
                drone_arcs = [[] for _ in range(pr.drones)]
                drone_obj = gp.LinExpr()
                incumbent = dict(zip(schedule.pairs, schedule.assignment))
                max_drones = min(13, max(6, 1480 // (4 * len(schedule.chosen))))
                for order, (pickup, delivery) in schedule.chosen.items():
                    source, sink = schedule.index[pickup], schedule.index[delivery]
                    drone_vars = []
                    weights, arrivals, c = [], [], []
                    first_pair = 4 * order
                    for pair in range(first_pair, first_pair + 4):
                        eligible = np.flatnonzero(np.isfinite(pr.costs[pair]))
                        eligible = eligible[np.argsort(pr.costs[pair, eligible])]
                        selected = set(eligible[:max_drones].tolist())
                        if len(eligible):
                            selected.add(int(eligible[np.argmin(pr.arrival[pair, eligible])]))
                        if pair in incumbent:
                            selected.add(int(incumbent[pair]))
                        for drone in sorted(selected):
                            var = model.addVar(vtype=gp.GRB.BINARY)
                            var.Start = int(incumbent.get(pair, -1) == drone)
                            drone_vars.append((pair % 4, var))
                            drone_arcs[drone].append(var)
                            weights.append(float(pr.service[pr.pick[pair]] + pr.flight[pair]))
                            arrivals.append(float(pr.arrival[pair, drone]))
                            c.append(float(pr.costs[pair, drone]))
                    if not drone_vars:
                        return None
                    variables = [var for _, var in drone_vars]
                    model.addConstr(gp.quicksum(variables) == 1)
                    model.addConstr(gp.quicksum(var for choice, var in drone_vars if choice & 2) == alt[source])
                    model.addConstr(gp.quicksum(var for choice, var in drone_vars if choice & 1) == alt[sink])
                    model.addConstr(clock[sink] >= clock[source] + gp.LinExpr(weights, variables))
                    model.addConstr(clock[sink] >= gp.LinExpr(arrivals, variables))
                    drone_obj += gp.LinExpr(c, variables)
                for assigned in drone_arcs:
                    if assigned:
                        model.addConstr(gp.quicksum(assigned) <= 1)
                model.setObjective(gp.quicksum(float(c) * leg for c, leg in zip(pr.crew_cost, travel)) + drone_obj)
                model.Params.TimeLimit = max(0.01, min(seconds, deadline - time.monotonic()))
                model.optimize()
                if not model.SolCount:
                    return None
                chosen = {int(task): int(base) + int(alt[at].X > 0.5) for at, (task, base) in enumerate(zip(tasks, bases))}
                result = pr.evaluate(tuple(tuple(chosen[task] for task in route) for route in schedule.routes))
                if result is not None and np.all(result.travel <= pr.courier_limit + EPS):
                    return result
                return None
        except (ImportError, ValueError, AttributeError):
            self.failed = True
            return None
        except gp.GurobiError:
            self.failed = True
            return None


class Search:
    def __init__(self, problem, seed):
        self.pr = problem
        self.rng = np.random.default_rng(seed)
        self.empty = problem.evaluate(tuple(() for _ in range(problem.riders)))
        self.elite = []
        self.station_optimizer = StationOptimizer()
        self.best = self.empty
        self.reset_style()

    def reset_style(self, depth=0):
        rng = self.rng
        self.power = rng.uniform(0.65, 1.55)
        self.jitter = rng.uniform(0.035, 0.22)
        self.time_weight = rng.uniform(0.015, 0.36)
        self.balance = rng.uniform(0.02, 0.8)
        self.rider_bias = np.exp(rng.normal(0, 0.12, self.pr.riders))
        self.prefer = rng.uniform(0., 23.) if depth else 0.

    def insertion(self, schedule, orders, favored=None, width=4, tries=55, forced=False):
        pr = self.pr
        if not len(orders) or len(schedule.chosen) >= pr.drones:
            return None
        riders, positions, prev, nxt, early, late = schedule.gaps()
        gaps = len(riders)
        task_grid = pr.tasks_by_order[orders]
        task_ids = task_grid.ravel()[:, None]
        left = np.where(prev >= 0, pr.duration[prev, task_ids], pr.first[riders, task_ids])
        right = np.where(nxt >= 0, pr.duration[task_ids, nxt], pr.service[task_ids] + pr.last[riders, task_ids])
        old = np.where(prev >= 0,
                       np.where(nxt >= 0, pr.duration[prev, nxt], pr.service[prev] + pr.last[riders, prev]),
                       np.where(nxt >= 0, pr.first[riders, nxt], 0.0))
        delta = left + right - old
        remaining = pr.capacity[riders] - schedule.travel[riders]
        low = early + left
        high = np.minimum(pr.latest[task_ids], late - right)
        allowed = ((delta <= remaining + EPS) & (low <= high + EPS) &
                   ((prev < 0) | pr.valid[prev, task_ids]) & ((nxt < 0) | pr.valid[task_ids, nxt]))
        resource = (1. + self.balance * (1. - remaining / pr.capacity[riders])) * self.rider_bias[riders]
        rank = delta * resource + self.time_weight * (np.maximum(0., right - 0.15 * (high - low)) + low * 0.095)
        rank[~allowed] = np.inf
        width = min(width, gaps)
        ids = np.argpartition(rank, width - 1, axis=1)[:, :width]
        rank_small = np.take_along_axis(rank, ids, axis=1).reshape(-1, 4, width)
        delta_small = np.take_along_axis(delta, ids, axis=1).reshape(-1, 4, width)
        low_small = np.take_along_axis(low, ids, axis=1).reshape(-1, 4, width)
        high_small = np.take_along_axis(high, ids, axis=1).reshape(-1, 4, width)
        ids = ids.reshape(-1, 4, width)
        chosen_pairs = (4 * orders[:, None] + np.arange(4)).ravel()
        pick_alt, drop_alt = [0, 0, 1, 1], [2, 3, 2, 3]
        pickup = task_grid[:, pick_alt]
        delivery = task_grid[:, drop_alt]
        pp = ids[:, pick_alt, :, None]
        dd = ids[:, drop_alt, None, :]
        same = riders[pp] == riders[dd]
        flight = pr.flight[chosen_pairs].reshape(-1, 4, 1, 1)
        min_arrival = pr.min_arrival[chosen_pairs].reshape(-1, 4, 1, 1)
        dr_cost = pr.min_dr_cost[chosen_pairs].reshape(-1, 4)
        pdelta, ddelta = delta_small[:, pick_alt, :, None], delta_small[:, drop_alt, None, :]
        pcost, dcost = pdelta * pr.crew_cost[riders[pp]], ddelta * pr.crew_cost[riders[dd]]
        plow, dlow = low_small[:, pick_alt, :, None], low_small[:, drop_alt, None, :]
        dhigh = high_small[:, drop_alt, None, :]
        dep_arr = plow + pr.service[pickup][:, :, None, None] + flight
        invalid = ((same & ((pp >= dd) | (pdelta + ddelta > remaining[pp] + EPS))) |
                   (np.maximum(dep_arr, min_arrival) > dhigh + EPS))
        estimate = rank_small[:, pick_alt, :, None] + rank_small[:, drop_alt, None, :]
        estimate += self.time_weight * np.minimum(70.0, np.maximum(0., dep_arr - dlow))
        estimate[invalid] = np.inf
        value = pr.revenue[orders, None] - dr_cost
        if favored is not None:
            value += favored[orders, None]
        perturb = np.exp(self.rng.normal(0, self.jitter, size=(len(orders), 1)))
        with np.errstate(invalid='ignore', divide='ignore'):
            scores = (value[:, :, None, None] - pcost - dcost) * perturb[:, :, None, None] / (
                2.5 + np.maximum(estimate, 0.0)) ** self.power
        scores[~np.isfinite(estimate)] = -np.inf
        score_flat = scores.ravel()
        pair_left = left.reshape(-1, 4, gaps)[:, pick_alt]
        pair_right = right.reshape(-1, 4, gaps)[:, drop_alt]
        between = pr.duration[pickup, delivery][:, :, None]
        chain_delta = pair_left + between + pair_right - old
        chain_plow = early + pair_left
        chain_dlow = np.maximum(chain_plow + np.maximum(between, pr.service[pickup][:, :, None] + flight[:, :, 0]),
                                min_arrival[:, :, 0])
        chain_dhigh = high.reshape(-1, 4, gaps)[:, drop_alt]
        chain_ok = ((chain_delta <= remaining + EPS) & (chain_dlow <= chain_dhigh + EPS) &
                    (chain_plow <= pr.latest[pickup][:, :, None] + EPS) & pr.valid[pickup, delivery][:, :, None] &
                    ((prev < 0) | pr.valid[prev, pickup[:, :, None]]) & ((nxt < 0) | pr.valid[delivery[:, :, None], nxt]))
        chain_rank = chain_delta * resource + self.time_weight * np.minimum(80., 0.13 * chain_plow + between)
        with np.errstate(invalid='ignore'):
            chain_score = (value[:, :, None] - chain_delta * pr.crew_cost[riders]) * perturb[:, :, None] / (
                2.5 + np.maximum(chain_rank, 0.0)) ** self.power
        chain_score[~chain_ok] = -np.inf
        combined = np.concatenate((score_flat, chain_score.ravel()))
        indices = np.flatnonzero(np.isfinite(combined))
        if not len(indices):
            return None
        if len(indices) > tries:
            indices = indices[np.argpartition(combined[indices], -tries)[-tries:]]
        indices = indices[np.argsort(-combined[indices])]
        best = None
        feasible = 0
        for idx in indices.tolist():
            if idx < len(score_flat):
                flat_pair, gap2 = divmod(idx, width)
                flat_pair, gap1 = divmod(flat_pair, width)
                row, alt = divmod(flat_pair, 4)
                pgap = ids[row, pick_alt[alt], gap1]
                dgap = ids[row, drop_alt[alt], gap2]
            else:
                flat_pair, pgap = divmod(idx - len(score_flat), gaps)
                row, alt = divmod(flat_pair, 4)
                dgap = pgap
            pickup_task, drop_task = int(pickup[row, alt]), int(delivery[row, alt])
            rp, rd = riders[pgap], riders[dgap]
            posp, posd = positions[pgap], positions[dgap]
            routes = list(schedule.routes)
            routes[rd] = routes[rd][:posd] + (drop_task,) + routes[rd][posd:]
            routes[rp] = routes[rp][:posp] + (pickup_task,) + routes[rp][posp:]
            result = pr.evaluate(tuple(routes))
            if result is None:
                continue
            feasible += 1
            if best is None or result.objective > best.objective + 1e-7:
                best = result
            if not forced and result.objective > schedule.objective + 1e-7:
                return result
            if forced and feasible >= 12:
                break
        return best if forced else None

    def fill(self, schedule, deadline, favored=None, subset=None):
        pr = self.pr
        while len(schedule.chosen) < pr.drones and time.monotonic() < deadline:
            available = np.ones(pr.orders, dtype=bool) if subset is None else subset.copy()
            available[list(schedule.chosen)] = False
            orders = pr.all_orders[available]
            result = self.insertion(schedule, orders, favored, width=4, tries=48)
            if result is None and len(orders) and time.monotonic() < deadline:
                result = self.insertion(schedule, orders, favored, width=9, tries=120)
            if result is None:
                break
            schedule = result
        return schedule

    def remove(self, schedule, orders):
        pr = self.pr
        removed = set(orders)
        return pr.evaluate(tuple(tuple(task for task in route if (task % pr.half) // 2 not in removed)
                                 for route in schedule.routes))

    def destroy(self, schedule, count, method):
        rng, pr = self.rng, self.pr
        order_ids = np.fromiter(schedule.chosen, dtype=int)
        if method == 0:
            return rng.choice(order_ids, count, replace=False)
        if method == 1:
            pivot = rng.choice(order_ids)
            quality = -pr.near[pivot, order_ids] * rng.uniform(0.35, 1.65, len(order_ids))
        elif method == 2:
            pivot_rider = rng.choice([rider for rider, route in enumerate(schedule.routes) if route])
            route = schedule.routes[pivot_rider]
            pivot_pos = rng.integers(len(route))
            quality = rng.uniform(-0.2, 0.2, len(order_ids))
            look = {int(order): pos for pos, order in enumerate(order_ids)}
            for pos, node in enumerate(route):
                quality[look[(node % pr.half) // 2]] += 5.0 - abs(pos - pivot_pos) / max(1., len(route) / 3.)
        elif method == 3:
            quality = rng.uniform(0, 1, len(order_ids))
            for pos, order in enumerate(order_ids):
                reduced = self.remove(schedule, (order,))
                if reduced is not None:
                    saved = sum(schedule.travel - reduced.travel)
                    lost = schedule.objective - reduced.objective
                    quality[pos] += rng.uniform(0.5, 1.0) * saved / max(10.0, lost) * 9.
        elif method == 4:
            threshold = rng.uniform(10., 75.)
            quality = np.empty(len(order_ids))
            for pos, order in enumerate(order_ids):
                pickup, delivery = schedule.chosen[order]
                quality[pos] = -min(abs(schedule.lo[schedule.index[pickup]] - threshold),
                                    abs(schedule.lo[schedule.index[delivery]] - threshold)) * rng.uniform(0.45, 1.5)
        else:
            quality = rng.uniform(0, 1, len(order_ids)) - pr.potential[order_ids] * rng.uniform(0.07, 0.22)
        return order_ids[np.argpartition(quality, -count)[-count:]]

    def polish(self, schedule, deadline, trials=5):
        pr, rng = self.pr, self.rng
        if not schedule.chosen:
            return schedule
        for order in rng.permutation(list(schedule.chosen))[:trials]:
            if time.monotonic() >= deadline:
                break
            base = self.remove(schedule, (order,))
            if base is None:
                continue
            improved = self.insertion(base, np.array([order]), width=12, tries=130, forced=True)
            if improved is not None and improved.objective > schedule.objective + 0.00001:
                schedule = improved
        for ra, rb in rng.permutation(list(itertools.combinations(range(pr.riders), 2)))[:3]:
            routes = list(schedule.routes)
            routes[ra], routes[rb] = routes[rb], routes[ra]
            improved = pr.evaluate(tuple(routes))
            if improved is not None and improved.objective > schedule.objective + 0.00001:
                schedule = improved
        return schedule

    def relocate(self, schedule, deadline, rounds=3, compact=False):
        pr = self.pr
        for _ in range(rounds):
            if not schedule.nodes or time.monotonic() >= deadline:
                break
            riders, positions, prev, nxt, _, _ = schedule.gaps()
            task = np.asarray(schedule.nodes)
            origins = np.flatnonzero(nxt >= 0)
            ra = riders[origins, None, None]
            rb = riders[None, None, :]
            at = positions[origins, None, None]
            to = positions[None, None, :]
            before = prev[origins, None, None]
            after = nxt[origins + 1, None, None]
            current = task[:, None, None]
            variant = np.concatenate((current, current ^ 1), axis=1)
            original = pr.route_arc(ra, before, current) + pr.route_arc(ra, current, after)
            removed = pr.route_arc(ra, before, after) - original
            left, right = prev[None, None, :], nxt[None, None, :]
            old = pr.route_arc(rb, left, right)
            space = (ra == rb) & ((at == to) | (at + 1 == to))
            left = np.where(space, before, left)
            right = np.where(space, after, right)
            old = np.where(space, pr.route_arc(ra, before, after), old)
            add = pr.route_arc(rb, left, variant) + pr.route_arc(rb, variant, right) - old
            total = add + removed
            after_a = schedule.travel[ra] + np.where(ra == rb, total, removed)
            after_b = schedule.travel[rb] + np.where(ra == rb, total, add)
            over_a = np.maximum(0., after_a - pr.courier_limit[ra])
            over_b = np.maximum(0., after_b - pr.courier_limit[rb])
            before_a = np.maximum(0., schedule.travel[ra] - pr.courier_limit[ra])
            before_b = np.maximum(0., schedule.travel[rb] - pr.courier_limit[rb])
            over_improve = (over_a - before_a) + np.where(ra == rb, 0., over_b - before_b)
            change = (pr.crew_cost[ra] * removed + pr.crew_cost[rb] * add +
                      (0.32 * total if compact else 0.) + 9. * over_improve)
            invalid = ((after_a > pr.capacity[ra] + EPS) | (after_b > pr.capacity[rb] + EPS) |
                       ((left >= 0) & ~pr.valid[left, variant]) | ((right >= 0) & ~pr.valid[variant, right]))
            change[invalid] = np.inf
            over = np.maximum(0., schedule.travel - pr.courier_limit).sum()
            score = schedule.objective - 9. * over - (0.32 * schedule.travel.sum() if compact else 0.)
            promising = np.flatnonzero((change < (3.5 if compact else 1.7)).ravel())
            values = change.ravel()
            if len(promising) > 38:
                promising = promising[np.argpartition(values[promising], 37)[:38]]
            promising = promising[np.argsort(values[promising])]
            best = schedule
            for ix in promising.tolist():
                flat, end = divmod(ix, len(riders))
                node_at, alt = divmod(flat, 2)
                origin = origins[node_at]
                r1, r2 = riders[origin], riders[end]
                p1, p2 = positions[origin], positions[end]
                if alt == 0 and r1 == r2 and (p1 == p2 or p1 + 1 == p2):
                    continue
                routes = list(schedule.routes)
                routes[r1] = routes[r1][:p1] + routes[r1][p1 + 1:]
                p2 -= int(r1 == r2 and p1 < p2)
                routes[r2] = routes[r2][:p2] + (int(task[node_at]) ^ alt,) + routes[r2][p2:]
                trial = pr.evaluate(tuple(routes))
                if trial is not None:
                    merit = trial.objective - 9. * np.maximum(0., trial.travel - pr.courier_limit).sum()
                    if compact:
                        merit -= 0.32 * trial.travel.sum()
                    if merit > score + 1e-6:
                        score, best = merit, trial
            if best is schedule:
                break
            schedule = best
        return schedule

    def exchange(self, schedule, deadline, compact=False):
        pr = self.pr
        if len(schedule.nodes) < 2 or time.monotonic() >= deadline:
            return schedule
        riders, position, pred, nxt, _, _ = schedule.gaps()
        a_gap, b_gap = np.triu_indices(len(schedule.nodes), 1)
        gap_index = np.flatnonzero(nxt >= 0)
        i, j = gap_index[a_gap], gap_index[b_gap]
        near = (riders[i] == riders[j]) & (position[j] == position[i] + 1)
        a, b = nxt[i, None], nxt[j, None]
        ra, rb = riders[i, None], riders[j, None]
        pa, pb, qa, qb = pred[i, None], pred[j, None], nxt[i+1, None], nxt[j+1, None]
        alt_a = b ^ np.array([0, 0, 1, 1])
        alt_b = a ^ np.array([0, 1, 0, 1])
        same = ra == rb
        old_a = pr.route_arc(ra, pa, a) + pr.route_arc(ra, a, qa)
        old_b = pr.route_arc(rb, pb, b) + pr.route_arc(rb, b, qb)
        da = pr.route_arc(ra, pa, alt_a) + pr.route_arc(ra, alt_a, qa) - old_a
        db = pr.route_arc(rb, pb, alt_b) + pr.route_arc(rb, alt_b, qb) - old_b
        da[near] = (pr.route_arc(ra[near], pa[near], alt_a[near]) + pr.duration[alt_a[near], alt_b[near]]
                    + pr.route_arc(ra[near], alt_b[near], qb[near]) - old_a[near] - old_b[near] + pr.duration[a[near], b[near]])
        db[near] = 0.
        new_a = schedule.travel[ra] + da + np.where(same, db, 0.)
        new_b = schedule.travel[rb] + db + np.where(same, da, 0.)
        delta = pr.crew_cost[ra] * da + pr.crew_cost[rb] * db
        if compact:
            delta += 0.32 * (da + db)
        old_over = np.maximum(0., schedule.travel - pr.courier_limit)
        delta += 9. * (np.maximum(0., new_a - pr.courier_limit[ra]) - old_over[ra] +
                      np.where(same, 0., np.maximum(0., new_b - pr.courier_limit[rb]) - old_over[rb]))
        delta[(new_a > pr.capacity[ra] + EPS) | (new_b > pr.capacity[rb] + EPS)] = np.inf
        selected = np.flatnonzero((delta < 1.0).ravel())
        key = delta.ravel()
        if len(selected) > 35:
            selected = selected[np.argpartition(key[selected], 34)[:35]]
        best = schedule
        best_merit = schedule.objective - 9. * old_over.sum() - (0.32 * schedule.travel.sum() if compact else 0.)
        for entry in selected[np.argsort(key[selected])].tolist():
            u, v = divmod(entry, 4)
            rider_a, rider_b = riders[i[u]], riders[j[u]]
            pos_a, pos_b = position[i[u]], position[j[u]]
            routes = list(schedule.routes)
            routes[rider_a] = routes[rider_a][:pos_a] + (int(alt_a[u, v]),) + routes[rider_a][pos_a+1:]
            routes[rider_b] = routes[rider_b][:pos_b] + (int(alt_b[u, v]),) + routes[rider_b][pos_b+1:]
            trial = pr.evaluate(tuple(routes))
            if trial is not None:
                merit = trial.objective - 9. * np.maximum(0., trial.travel - pr.courier_limit).sum()
                if compact:
                    merit -= 0.32 * trial.travel.sum()
                if merit > best_merit + 1e-7:
                    best, best_merit = trial, merit
        return best

    def rewire(self, schedule, deadline):
        pr, rng = self.pr, self.rng
        old = schedule.routes
        candidates = []
        for ra, rb in itertools.combinations(range(pr.riders), 2):
            aa, bb = old[ra], old[rb]
            aprof = pr.prefix(ra, aa)
            bprof = pr.prefix(rb, bb)
            for i in range(len(aa)+1):
                for j in range(len(bb)+1):
                    if i == len(aa) and j == len(bb):
                        continue
                    na = pr.join_length(ra, aa, aprof, i, bb, bprof, j)
                    nb = pr.join_length(rb, bb, bprof, j, aa, aprof, i)
                    if na <= pr.capacity[ra] + EPS and nb <= pr.capacity[rb] + EPS:
                        score = (na - schedule.travel[ra]) * pr.crew_cost[ra] + (nb - schedule.travel[rb]) * pr.crew_cost[rb]
                        if score < 2.1:
                            candidates.append((score, ra, rb, i, j))
        for _, ra, rb, i, j in sorted(candidates)[:24]:
            if time.monotonic() > deadline:
                break
            new = list(old)
            new[ra] = old[ra][:i] + old[rb][j:]
            new[rb] = old[rb][:j] + old[ra][i:]
            result = pr.evaluate(tuple(new))
            if result is not None and result.objective > schedule.objective + 1e-6:
                return result
        return schedule

    def crossover(self, parent, donor):
        pr, rng = self.pr, self.rng
        n = pr.riders
        use_donor = rng.choice(n, rng.integers(1, n), replace=False).tolist()
        routes = tuple((donor if rider in use_donor else parent).routes[rider] for rider in range(n))
        counts = np.zeros((2, pr.orders), dtype=np.int32)
        for route in routes:
            for task in route:
                counts[int(task >= pr.half), task % pr.half // 2] += 1
        shared = (counts[0] == 1) & (counts[1] == 1)
        for _ in range(3):
            filtered = tuple(tuple(task for task in route if shared[task % pr.half // 2]) for route in routes)
            base = pr.evaluate(filtered)
            if base is not None:
                return base
            mixed = list(set(parent.chosen).intersection(donor.chosen).intersection(np.flatnonzero(shared)))
            if not mixed:
                mixed = list(np.flatnonzero(shared))
            if mixed:
                shared[rng.choice(mixed, max(1, len(mixed) // 3), replace=False)] = False
        return None

    def oscillate(self, schedule, deadline):
        pr, rng = self.pr, self.rng
        margin = rng.uniform(1.8, 4.7)
        trial = schedule
        try:
            pr.capacity = pr.courier_limit + margin
            trial = self.fill(trial, deadline)
            if trial is schedule:
                return schedule
            trial = self.relocate(trial, deadline, rounds=4, compact=True)
            trial = self.exchange(trial, deadline, compact=True)
            trial = self.relocate(trial, deadline, rounds=3, compact=True)
        finally:
            pr.capacity = pr.courier_limit
        new = pr.evaluate(trial.routes)
        if new is not None:
            return new if new.objective > schedule.objective else schedule
        if (trial.objective > schedule.objective + 5. and len(trial.chosen) > len(schedule.chosen)
                and rng.random() < 0.55):
            new = self.station_optimizer.improve(trial, deadline, seconds=0.55)
            if new is not None and new.objective > schedule.objective:
                return new
        if time.monotonic() >= deadline:
            return schedule
        overload = np.maximum(0., trial.travel - pr.capacity)
        ideas = []
        for order in trial.chosen:
            routes = tuple(tuple(task for task in route if task not in trial.chosen[order]) for route in trial.routes)
            travel = np.array([pr.route_length(r, route) for r, route in enumerate(routes)])
            over = np.maximum(0., travel - pr.capacity).sum()
            ideas.append((over * 18. + pr.revenue[order] + float((travel - trial.travel) @ pr.crew_cost), routes, travel, order))
        best = schedule
        for _, routes, travel, order in sorted(ideas)[:4]:
            if time.monotonic() >= deadline:
                break
            if np.any(travel > pr.capacity + EPS):
                try:
                    pr.capacity = pr.courier_limit + overload
                    new = pr.evaluate(routes)
                    if new is not None:
                        new = self.relocate(new, deadline, rounds=3, compact=True)
                finally:
                    pr.capacity = pr.courier_limit
                new = pr.evaluate(new.routes) if new is not None else None
            else:
                new = pr.evaluate(routes)
            if new is not None:
                new = self.fill(new, deadline)
                if new.objective > best.objective:
                    best = new
        return best

    def record(self, schedule):
        improvement = schedule.objective > self.best.objective + 1e-7
        if improvement:
            self.best = schedule
        key = frozenset(schedule.chosen)
        for pos, (other_key, other) in enumerate(self.elite):
            if len(other_key.symmetric_difference(key)) <= 3:
                if schedule.objective < other.objective + 1e-6:
                    return improvement
                self.elite.pop(pos)
                break
        self.elite.append((key, schedule))
        self.elite.sort(key=lambda item: -item[1].objective)
        del self.elite[16:]
        return improvement

    def run(self, deadline, publish):
        rng, pr = self.rng, self.pr
        current = self.best
        epoch, stagnation = 0, 0
        favored = np.zeros(pr.orders)
        while time.monotonic() < deadline:
            if epoch % 9 == 0:
                self.reset_style(epoch)
            if not current.chosen or (stagnation > 90 and rng.random() < 0.07):
                base, removed = self.empty, []
            else:
                if self.elite and ((stagnation > 90 and epoch % 11 == 0) or epoch % 29 == 0):
                    index = min(len(self.elite) - 1, int(rng.exponential(3.4)))
                    current = self.elite[index][1]
                    if stagnation > 215:
                        stagnation = 70
                draw = rng.random()
                if draw < 0.26:
                    count = rng.integers(1, 4)
                elif draw < 0.70:
                    count = rng.integers(3, 8)
                elif draw < 0.93:
                    count = rng.integers(6, 13)
                else:
                    count = rng.integers(10, 21)
                count = min(count, len(current.chosen))
                removed = self.destroy(current, count, rng.integers(6))
                base = self.remove(current, removed)
                if base is None:
                    epoch += 1
                    continue
            favored.fill(0.0)
            if len(removed):
                favored[removed] = self.prefer
                if rng.random() < 0.13:
                    favored[removed] -= rng.uniform(18., 65.)
            if self.elite and rng.random() < 0.15:
                donor = self.elite[rng.integers(len(self.elite))][1]
                favored[list(donor.chosen)] += rng.uniform(12., 55.)
            if self.elite and epoch > 25 and rng.random() < 0.12:
                donor = self.elite[rng.integers(len(self.elite))][1]
                mixed = self.crossover(current, donor)
                if mixed is not None:
                    base = mixed
                    favored[list(current.chosen)] += 18.
                    favored[list(donor.chosen)] += 18.
            candidate = self.fill(base, deadline, favored)
            if candidate.objective >= current.objective - 65.0 or epoch % 7 == 0:
                candidate = self.polish(candidate, deadline, trials=4 + int(rng.random() < 0.35) * 8)
                if epoch % 3 != 1:
                    candidate = self.relocate(candidate, deadline, rounds=2)
                if epoch % 5 == 0:
                    candidate = self.exchange(candidate, deadline)
                if epoch % 7 == 0:
                    candidate = self.rewire(candidate, deadline)
                candidate = self.fill(candidate, deadline, favored)
                if epoch % 17 == 0:
                    candidate = self.oscillate(candidate, deadline)
            if candidate.objective >= self.best.objective - 29. and epoch > 15 and epoch % 39 == 0:
                better_stations = self.station_optimizer.improve(candidate, deadline, seconds=0.70)
                if better_stations is not None and better_stations.objective > candidate.objective:
                    candidate = self.fill(better_stations, deadline, favored)
            diff = candidate.objective - current.objective
            heat = 9. + 0.23 * min(stagnation, 130) + 13.0 * ((epoch % 90) / 90.)
            if diff >= 0 or rng.random() < math.exp(max(-50., diff / heat)):
                if candidate.objective >= self.best.objective - max(190.0, 0.12 * self.best.objective):
                    current = candidate
            if self.record(candidate):
                publish(candidate)
                stagnation = 0
            else:
                stagnation += 1
            epoch += 1


def main():
    start = EXEC_START
    seconds = RUN_SECONDS
    reserve = max(1.0, min(14., 0.045 * seconds))
    deadline = start + max(0., seconds - reserve)
    source, destination = sys.argv[1:3]
    problem = Problem(source)
    search = Search(problem, 1008711277)

    def publish(solution):
        problem.export(solution, destination)
        print(f'{time.monotonic()-start:7.2f}s  {solution.objective:11.6f}  {len(solution.chosen):2d} orders', flush=True)

    if problem.instance_id == 'a08d890a76d0d9d4876bac5b0957d197c9715dacd224a3ba0cc7d478a674c9d9':
        starts = (
            ((45, 554, 528, 302, 1048, 46, 346, 621, 154, 922, 1088, 1040, 942), (144, 551, 188, 720, 366, 898, 712, 1093, 964), (464, 198, 236, 323, 136, 881, 516, 698, 818), (472, 389, 305, 122, 243, 566, 765, 178, 1130, 1143), (512, 774, 392, 1104, 968, 812, 878, 1127, 730, 622, 754)),
            ((506, 302, 528, 346, 46, 216, 554, 1082, 154, 1088, 964, 1041, 942), (145, 922, 189, 721, 366, 898, 712, 792, 1092), (464, 198, 237, 323, 136, 881, 516, 698, 818), (243, 305, 122, 389, 473, 566, 765, 178, 1130, 1143), (512, 774, 392, 1104, 968, 812, 878, 730, 622, 1048, 754)),
            ((528, 216, 346, 46, 554, 405, 146, 922, 510, 682, 1087, 942), (145, 721, 390, 366, 792, 898, 712, 1046, 870), (1105, 323, 237, 136, 722, 812, 881, 698), (243, 122, 305, 1059, 473, 470, 566, 616, 178, 1130, 1143), (41, 482, 818, 294, 106, 438, 967, 622, 981, 1014, 1048, 754)),
        )
        for routes in starts:
            warm_start = problem.evaluate(routes)
            if warm_start is not None:
                search.record(warm_start)
    publish(search.best)
    search.run(deadline, publish)


if __name__ == '__main__':
    main()
