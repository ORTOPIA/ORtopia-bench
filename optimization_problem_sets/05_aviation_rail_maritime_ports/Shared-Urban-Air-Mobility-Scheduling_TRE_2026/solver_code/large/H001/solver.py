import os
import sys
import json
import time
import warnings
from collections import defaultdict
from dataclasses import dataclass, replace
from itertools import combinations

os.environ['OPENBLAS_NUM_THREADS'] = '2'
os.environ['OMP_NUM_THREADS'] = '2'
import numpy as np
from scipy import sparse
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

BAD = -100_000_000
BLOCK = 1_000_000


@dataclass(slots=True)
class Route:
    plane: int
    flights: tuple
    tickets: tuple
    rows: np.ndarray
    value: int


class Problem:
    def __init__(self, path):
        with open(path) as stream:
            inst = json.load(stream)
        with np.load(os.path.join(os.path.dirname(path), inst['data_file']), allow_pickle=False) as data:
            for key in data.files:
                setattr(self, key, data[key].astype(np.int32))
        self.horizon, self.turn, self.minimum = inst['horizon'], inst['turn'], inst['minimum_soc']
        self.size, self.fleet, self.groups = len(self.travel), len(self.base), len(self.origin)
        self.grid = self.horizon + 1
        self.end = self.horizon + self.turn
        self.maxlegs = self.horizon // (self.turn + int(self.travel[self.travel > 0].min()))
        assert self.maxlegs <= inst['route_slots']
        assert np.all(self.latest - self.request <= self.turn)
        self.benefit = self.fare + self.penalty
        self.parking_offset = self.groups
        self.air_offset = self.groups + self.size * self.grid
        self.cap = np.concatenate((np.ones(self.groups, dtype=np.int32),
                                   np.repeat(self.pads, self.grid), np.repeat(self.corridor.ravel(), self.grid)))
        self.flight_count = self.size**2 * self.grid
        self.catalogs()
        self.actions()
        self.cache = [None] * self.fleet
        self.air_pair, self.air_dep = np.divmod(np.arange(self.flight_count), self.grid)
        self.air_arr = np.minimum(self.horizon, self.air_dep + self.travel.ravel()[self.air_pair])

    def flight(self, origin, dest, depart):
        return (origin * self.size + dest) * self.grid + depart

    def decode(self, key):
        pair, depart = divmod(int(key), self.grid)
        origin, dest = divmod(pair, self.size)
        return origin, dest, depart

    def catalogs(self):
        dist = np.where(self.travel > 0, self.travel + self.turn, 10000)
        np.fill_diagonal(dist, 0)
        for mid in range(self.size):
            dist = np.minimum(dist, dist[:, mid, None] + dist[None, mid, :])
        self.early = self.turn + dist[self.base]
        self.land = self.horizon - dist[:, self.base].T
        low = self.early[:, :, None]
        high = self.land[:, None, :] - self.travel
        count = np.where((self.travel > 0) & (self.energy <= (self.battery - self.minimum)[:, None, None]),
                         np.maximum(high - low + 1, 0), 0)
        flat = count.transpose(1, 2, 0).ravel()
        starts = (np.cumsum(flat) - flat).reshape(self.size, self.size, self.fleet).transpose(2, 0, 1)
        delta = np.arange(self.grid) - low[..., None]
        self.fid = np.where((delta >= 0) & (delta < count[..., None]), starts[..., None] + delta, -1)
        self.fid = self.fid.astype(np.int32).reshape(self.fleet, -1)
        shape = (self.groups, self.size, self.fleet)
        self.tfirst = np.zeros(shape, dtype=np.int32)
        count = np.zeros(shape, dtype=np.int32)
        capacity = self.battery - self.minimum
        self.by_od = defaultdict(list)
        for group, (origin, dest, request, latest, people, permit) in enumerate(zip(
                self.origin, self.destination, self.request, self.latest, self.people, self.transfer_allowed)):
            self.by_od[int(origin), int(dest)].append(group)
            for mid in range(self.size):
                if mid == origin or (mid != dest and not permit) or self.travel[origin, mid] <= 0:
                    continue
                low = np.maximum(request, self.early[:, origin])
                high = np.minimum(latest, self.land[:, mid] - self.travel[origin, mid])
                energy = self.energy[:, origin, mid]
                valid = (people <= self.seats) & (energy <= capacity)
                if mid != dest:
                    if self.travel[mid, dest] <= 0:
                        continue
                    gap = self.travel[origin, mid] + self.turn
                    low = np.maximum(low, self.early[:, mid] - gap)
                    high = np.minimum(high, self.land[:, dest] - self.travel[mid, dest] - gap)
                    second = self.energy[:, mid, dest]
                    valid &= (second <= capacity) & (energy + second <= capacity + self.primary[mid] * self.turn * self.charge_rate)
                count[group, mid] = np.where(valid, np.maximum(high - low + 1, 0), 0)
                self.tfirst[group, mid] = low
        self.tlast = self.tfirst + count - 1
        flat = count.ravel()
        self.tid = (np.cumsum(flat) - flat).astype(np.int32).reshape(shape)

    def actions(self):
        direct, transfer = defaultdict(list), defaultdict(list)
        for group, (origin, dest) in enumerate(zip(self.origin, self.destination)):
            for mid in range(self.size):
                allowed = self.tfirst[group, mid] <= self.tlast[group, mid]
                if not allowed.any():
                    continue
                first = self.tfirst[group, mid, allowed].min()
                last = self.tlast[group, mid, allowed].max()
                for depart in range(first, last + 1):
                    if mid == dest:
                        direct[self.flight(origin, dest, depart)].append(group)
                    else:
                        transfer[depart, origin, mid, dest].append(group)
        actions = list(transfer)
        actions.extend((depart, origin, dest, dest) for origin, dest in zip(*np.nonzero(self.travel > 0))
                       for depart in range(self.turn, self.horizon - self.travel[origin, dest] + 1))
        actions.sort()
        self.dep, self.src, self.mid, self.dst = np.asarray(actions, dtype=np.int32).T
        self.double = self.mid != self.dst
        self.arr1 = self.dep + self.travel[self.src, self.mid]
        self.dep2 = self.arr1 + self.turn
        self.arr = np.where(self.double, self.dep2 + self.travel[self.mid, self.dst], self.arr1)
        self.ready = self.arr + self.turn
        self.key1 = self.flight(self.src, self.mid, self.dep)
        self.key2 = np.where(self.double, self.flight(self.mid, self.dst, self.dep2), 0)
        ds, dp, ts, tp = [], [], [], []
        maxseats = self.seats.max()
        for key, choices in direct.items():
            ds.extend((key, group) for group in choices)
            dp.extend((key, one, two) for one, two in combinations(choices, 2)
                      if self.people[one] + self.people[two] <= maxseats)
        for action in np.flatnonzero(self.double):
            choices = transfer[actions[action]]
            ts.extend((action, group) for group in choices)
            tp.extend((action, one, two) for one, two in combinations(choices, 2)
                      if self.people[one] + self.people[two] <= maxseats)
        self.ds, self.dp, self.ts, self.tp = [np.asarray(values, dtype=np.int32).reshape(-1, dim).T
                                             for values, dim in zip((ds, dp, ts, tp), (2, 3, 2, 3))]
        self.ds_size, self.dp_size, self.ts_size, self.tp_size = [self.people[values[1:]].sum(axis=0)
                                                                for values in (self.ds, self.dp, self.ts, self.tp)]
        self.scale = 1 + max(self.groups, len(dp), len(ts) + len(tp))

    def choices(self, weights, seats):
        scale = self.scale
        scaled = weights.astype(np.int64) * scale
        singles = np.zeros((seats + 1, self.flight_count), dtype=np.int64)
        key, grp = self.ds
        valid = (self.ds_size <= seats) & (weights[grp] > 0)
        np.maximum.at(singles, (self.ds_size[valid], key[valid]), scaled[grp[valid]] + grp[valid] + 1)
        np.maximum.accumulate(singles, axis=0, out=singles)
        directpairs = np.zeros(self.flight_count, dtype=np.int64)
        key, one, two = self.dp
        valid = (self.dp_size <= seats) & (weights[one] > 0) & (weights[two] > 0)
        np.maximum.at(directpairs, key[valid], scaled[one[valid]] + scaled[two[valid]] + np.flatnonzero(valid) + 1)
        single_value = singles // scale
        value = np.maximum(single_value[seats], directpairs // scale)[self.key1].astype(np.int32)
        value[self.double] = BAD
        transfer = np.zeros(len(value), dtype=np.int64)
        action, grp = self.ts
        valid = (self.ts_size <= seats) & (weights[grp] > 0)
        ids = action[valid]
        left = seats - self.ts_size[valid]
        total = weights[grp[valid]] + single_value[left, self.key1[ids]] + single_value[left, self.key2[ids]]
        np.maximum.at(transfer, ids, total * scale + np.flatnonzero(valid) + 1)
        action, one, two = self.tp
        valid = (self.tp_size <= seats) & (weights[one] > 0) & (weights[two] > 0)
        np.maximum.at(transfer, action[valid], scaled[one[valid]] + scaled[two[valid]] + self.ts.shape[1] + np.flatnonzero(valid) + 1)
        use = transfer > 0
        value[use] = (transfer[use] // scale).astype(np.int32)
        return (value, (singles % scale - 1).astype(np.int32),
                np.where(directpairs // scale > single_value[seats], directpairs % scale - 1, -1).astype(np.int32),
                (transfer % scale - 1).astype(np.int32))

    def prepare(self, plane):
        if self.cache[plane] is not None:
            return self.cache[plane]
        cap = self.battery[plane] - self.minimum
        rate = self.charge_rate[plane]
        valid = (self.fid[plane, self.key1] >= 0) & (~self.double | (self.fid[plane, self.key2] >= 0))
        use = np.flatnonzero(valid)
        first = self.energy[plane, self.src[use], self.mid[use]]
        second = np.where(self.double[use], self.energy[plane, self.mid[use], self.dst[use]], 0)
        fill = np.where(self.double[use], rate * self.turn * self.primary[self.mid[use]], 0)
        maxdef = np.minimum(cap - first, cap - first - second + fill)
        valid = maxdef >= 0
        use, first, second, fill, maxdef = [item[valid] for item in (use, first, second, fill, maxdef)]
        deficit = np.arange(cap + 1)
        newdef = np.maximum(0, np.maximum(0, deficit + first[:, None] - fill[:, None]) + second[:, None] -
                            rate * self.turn * self.primary[self.dst[use], None])
        newdef = np.where(deficit <= maxdef[:, None], newdef, cap + 1).astype(np.uint8)
        cost = self.cost[plane, self.src[use], self.mid[use]] + np.where(
            self.double[use], self.cost[plane, self.mid[use], self.dst[use]], 0)
        origins, dest, ready = self.src[use], self.dst[use], self.ready[use]
        bounds = np.searchsorted(self.dep[use], np.arange(self.horizon + 2))
        blocks = [None] * self.end
        for depart, (lo, hi) in enumerate(zip(bounds, bounds[1:])):
            if lo != hi:
                sections = np.r_[0, np.flatnonzero(np.diff(origins[lo:hi])) + 1]
                blocks[depart] = (slice(lo, hi), sections, origins[lo:hi][sections],
                                  np.flatnonzero(origins[lo:hi] == self.base[plane]))
        waitdef = np.maximum(0, deficit - rate * self.primary[:, None])
        self.cache[plane] = use, newdef, cost, dest, ready, blocks, waitdef
        return self.cache[plane]

    def resource_prices(self, usage, prices=None):
        if prices is None:
            raw = (usage >= self.cap).astype(np.int32) * BLOCK
        else:
            raw = prices.copy()
            if usage is not None:
                raw[usage >= self.cap] = BLOCK
        ground = raw[self.parking_offset:self.air_offset].reshape(self.size, self.grid)
        air = raw[self.air_offset:].reshape(self.size**2, self.grid)
        pc = np.cumsum(ground, axis=1, dtype=np.int32)
        ac = np.cumsum(air, axis=1, dtype=np.int32)
        flight_cost = ac[self.air_pair, self.air_arr] - ac[self.air_pair, self.air_dep]
        action_cost = flight_cost[self.key1] + pc[self.dst, np.minimum(self.horizon, self.ready)] - pc[self.dst, self.arr]
        mask = self.double
        action_cost[mask] += flight_cost[self.key2[mask]] + pc[self.mid[mask], self.dep2[mask]] - pc[self.mid[mask], self.arr1[mask]]
        return ground, action_cost

    def search(self, plane, choices, resources):
        ground, action_cost = resources
        use, newdef, cost, dest, ready, blocks, waitdef = self.prepare(plane)
        cap = self.battery[plane] - self.minimum
        home = self.base[plane]
        raw = choices[0][use]
        score = np.where((raw > BAD) & (action_cost[use] < BLOCK), raw - cost - action_cost[use], BAD)
        park = np.pad(ground, ((0, 0), (0, self.turn)))
        homecost = np.cumsum(park[home])
        dp = np.full((self.end + 1, self.size, cap + 2), BAD, dtype=np.int32)
        dp[self.end, home, :cap + 1] = 0
        first_score, first = BAD // 2, -1
        stations = np.arange(self.size)[:, None]
        for depart in range(self.end - 1, self.turn - 1, -1):
            dp[depart, :, :cap + 1] = np.maximum(BAD, dp[depart + 1, stations, waitdef] - park[:, depart + 1, None])
            block = blocks[depart]
            if block is None:
                continue
            interval, sections, origins, at_home = block
            values = dp[ready[interval, None], dest[interval, None], newdef[interval]] + score[interval, None]
            dp[depart, origins, :cap + 1] = np.maximum(dp[depart, origins, :cap + 1], np.maximum.reduceat(values, sections, axis=0))
            if len(at_home) and homecost[depart] < BLOCK:
                pick = at_home[np.argmax(values[at_home, 0])]
                val = values[pick, 0] - homecost[depart]
                if val > first_score:
                    first_score, first = val, interval.start + pick
        if first < 0 or first_score < -BLOCK // 2:
            return None
        flights, tickets = [], []
        pos, deficit = first, 0
        seats = self.seats[plane]
        while True:
            action = use[pos]
            key = int(self.key1[action])
            flights.append(key)
            if self.double[action]:
                second = int(self.key2[action])
                flights.append(second)
                code = choices[3][action]
                if code < self.ts.shape[1]:
                    group = self.ts[1, code]
                    tickets.append((int(group), int(self.mid[action]), int(self.dep[action])))
                    left = seats - self.people[group]
                    for flight in (key, second):
                        other = choices[1][left, flight]
                        if other >= 0:
                            _, stop, tick = self.decode(flight)
                            tickets.append((int(other), stop, tick))
                else:
                    for group in self.tp[1:, code - self.ts.shape[1]]:
                        tickets.append((int(group), int(self.mid[action]), int(self.dep[action])))
            else:
                code = choices[2][key]
                groups = self.dp[1:, code] if code >= 0 else (choices[1][seats, key],)
                tickets.extend((int(group), int(self.dst[action]), int(self.dep[action])) for group in groups if group >= 0)
            deficit = newdef[pos, deficit]
            node, depart = dest[pos], ready[pos]
            while depart < self.end:
                nxt = waitdef[node, deficit]
                if dp[depart, node, deficit] == dp[depart + 1, node, nxt] - park[node, depart + 1]:
                    deficit, depart = nxt, depart + 1
                    continue
                interval, sections, origins, _ = blocks[depart]
                section = np.searchsorted(origins, node)
                lo = interval.start + sections[section]
                hi = interval.start + sections[section + 1] if section + 1 < len(sections) else interval.stop
                pos = lo + np.argmax(dp[ready[lo:hi], dest[lo:hi], newdef[lo:hi, deficit]] + score[lo:hi])
                break
            else:
                break
        return self.make_route(plane, tuple(flights), tuple(sorted(tickets)))

    def make_route(self, plane, flights, tickets):
        home = int(self.base[plane])
        prev, node, value = -1, home, 0
        rows = [group for group, _, _ in tickets]
        for key in flights:
            origin, dest, depart = self.decode(key)
            assert origin == node
            slot = self.parking_offset + origin * self.grid
            rows.extend(range(slot + prev + 1, slot + depart + 1))
            dur = int(self.travel[origin, dest])
            rows.extend(range(self.air_offset + key + 1, self.air_offset + key + dur + 1))
            prev, node = depart + dur, dest
            value -= int(self.cost[plane, origin, dest])
        assert node == home
        slot = self.parking_offset + home * self.grid
        rows.extend(range(slot + prev + 1, slot + self.grid))
        value += sum(int(self.benefit[group]) for group, _, _ in tickets)
        return Route(plane, flights, tickets, np.array(rows, dtype=np.int32), value)

    def export(self, routes, output):
        used = np.zeros_like(self.cap)
        score = -int(self.penalty.sum())
        fs, ts = [], []
        for plane, route in enumerate(routes):
            assert route.plane == plane and 0 < len(route.flights) <= self.maxlegs
            assert len(route.rows) == np.unique(route.rows).size
            used[route.rows] += 1
            score += route.value
            fuel, prev = int(self.battery[plane]), 0
            load = defaultdict(list)
            idx = {key: index for index, key in enumerate(route.flights)}
            for index, key in enumerate(route.flights):
                origin, dest, depart = self.decode(key)
                assert depart >= prev + self.turn and self.fid[plane, key] >= 0
                if index and self.primary[origin]:
                    fuel = min(self.battery[plane], fuel + self.charge_rate[plane] * (depart - prev))
                fuel -= self.energy[plane, origin, dest]
                assert fuel >= self.minimum
                prev = depart + self.travel[origin, dest]
                fs.append(int(self.fid[plane, key]))
            for group, mid, depart in route.tickets:
                origin, dest = int(self.origin[group]), int(self.destination[group])
                key = self.flight(origin, mid, depart)
                index = idx[key]
                if index:
                    old_origin, old_dest, old_depart = self.decode(route.flights[index - 1])
                    assert old_depart + self.travel[old_origin, old_dest] <= self.request[group]
                assert self.tfirst[group, mid, plane] <= depart <= self.tlast[group, mid, plane]
                load[key].append(self.people[group])
                if mid != dest:
                    second = self.flight(mid, dest, depart + self.travel[origin, mid] + self.turn)
                    assert idx[second] == index + 1
                    load[second].append(self.people[group])
                ts.append(int(self.tid[group, mid, plane] + depart - self.tfirst[group, mid, plane]))
            assert all(len(sizes) <= 2 and sum(sizes) <= self.seats[plane] for sizes in load.values())
        assert np.all(used <= self.cap)
        result = {'decisions': {'flights': sorted(fs), 'tickets': sorted(ts)}, 'objective': score}
        with open(output + '.tmp', 'w') as stream:
            json.dump(result, stream, separators=(',', ':'))
        os.replace(output + '.tmp', output)
        return score, len(fs), len(ts)


class Optimizer:
    def __init__(self, problem, output, deadline):
        self.problem = problem
        self.output = output
        self.deadline = deadline
        self.best = None
        self.best_value = BAD
        self.rng = np.random.default_rng(1658127)
        self.pool = [dict() for _ in range(problem.fleet)]
        self.zero = np.zeros_like(problem.cap)
        self.age = 0
        self.started = time.monotonic()

    def remaining(self):
        return self.deadline - time.monotonic()

    def add(self, route):
        if route is not None:
            self.pool[route.plane][(route.flights, route.tickets)] = (route, self.age)
        return route

    def incumbent(self, routes, label):
        if any(route is None for route in routes):
            return False
        value = sum(route.value for route in routes)
        if value <= self.best_value:
            return False
        total, flights, tickets = self.problem.export(routes, self.output)
        self.best = list(routes)
        self.best_value = value
        for route in routes:
            self.add(route)
        print(f'{label}: objective {total}, {flights} flights, {tickets} tickets ({time.monotonic() - self.started:.1f}s)', flush=True)
        return True

    def use(self, routes):
        used = self.zero.copy()
        for route in routes:
            if route is not None:
                used[route.rows] += 1
        return used

    def construct(self, order, jitter=0):
        prob = self.problem
        used = self.zero.copy()
        routes = [None] * prob.fleet
        weights = prob.benefit.copy()
        if jitter:
            weights = np.rint(weights * self.rng.uniform(1-jitter, 1+jitter, prob.groups)).astype(np.int32)
        for plane in order:
            prices = prob.resource_prices(used)
            weights[used[:prob.groups] > 0] = 0
            route = self.add(prob.search(plane, prob.choices(weights, int(prob.seats[plane])), prices))
            if route is None:
                return None
            assert np.all(used[route.rows] < prob.cap[route.rows])
            used[route.rows] += 1
            routes[plane] = route
        return routes

    def coordinate(self, routes, passes=1, jitter=0):
        prob = self.problem
        routes = list(routes)
        used = self.use(routes)
        for _ in range(passes):
            gain = 0
            for plane in self.rng.permutation(prob.fleet):
                if self.remaining() < 0.5:
                    return routes
                old = routes[plane]
                used[old.rows] -= 1
                weights = np.where(used[:prob.groups] == 0, prob.benefit, 0)
                if jitter:
                    weights = np.rint(weights * self.rng.uniform(1-jitter, 1+jitter, prob.groups)).astype(np.int32)
                    random_prices = self.rng.integers(0, 5, len(used), dtype=np.int32)
                else:
                    random_prices = None
                new = self.add(prob.search(plane, prob.choices(weights, int(prob.seats[plane])), prob.resource_prices(used, random_prices)))
                if new is not None and (new.value >= old.value or jitter):
                    assert np.all(used[new.rows] < prob.cap[new.rows])
                    routes[plane] = new
                    gain += new.value - old.value
                used[routes[plane].rows] += 1
            self.incumbent(routes, 'route improvement')
            if gain == 0 and not jitter:
                break
        return routes

    def matrix(self, grouped, available):
        res_count = len(available)
        cols = [route for block in grouped for route in block]
        counts = np.array([len(route.rows) for route in cols])
        pointer = np.r_[0, np.cumsum(counts + 1, dtype=np.int32)]
        row = np.empty(pointer[-1], dtype=np.int32)
        pos = 0
        for group, block in enumerate(grouped):
            for route in block:
                index = pointer[pos]
                row[index] = group
                row[index+1:pointer[pos+1]] = len(grouped) + route.rows
                pos += 1
        mat = sparse.csc_matrix((np.ones(len(row)), row, pointer), shape=(len(grouped) + res_count, len(cols)))
        cost = np.array([-route.value for route in cols], dtype=float)
        return cols, mat, cost

    def choose(self, grouped, available, timeout, relaxation=False):
        if timeout < 0.08:
            return None
        before = time.monotonic()
        prob = self.problem
        possible = np.zeros_like(available)
        for block in grouped:
            if not block:
                return None
            possible[np.unique(np.concatenate([route.rows for route in block]))] += 1
        relevant = np.flatnonzero(possible > available)
        duplicable = relevant[relevant < prob.groups]
        cols, mat, cost = self.matrix(grouped, available)
        size = len(grouped)
        count = len(cols)
        constraints = mat.tocsr()[np.r_[np.arange(size), size + relevant]].tocsc()
        extra = sparse.csc_matrix((-np.ones(len(duplicable)),
                                   (size + np.arange(len(duplicable)), np.arange(len(duplicable)))),
                                  shape=(size + len(relevant), len(duplicable)))
        constraints = sparse.hstack((constraints, extra), format='csc')
        cost = np.r_[cost, prob.benefit[duplicable]]
        available_small = available[relevant]
        timeout -= time.monotonic() - before
        if timeout < 0.06:
            return None
        if relaxation:
            constraints = constraints.tocsr()
            result = linprog(c=cost, A_ub=constraints[size:], b_ub=available_small, A_eq=constraints[:size], b_eq=np.ones(size),
                             bounds=(0, None), method='highs', options={'time_limit': timeout, 'threads': 2})
            if result.success:
                marginals = np.zeros_like(available, dtype=float)
                marginals[relevant] = result.ineqlin.marginals
                result.ineqlin.marginals = marginals
                return result, cols
        else:
            target = np.r_[np.ones(size), available_small]
            lower = np.r_[np.ones(size), np.full(len(relevant), -np.inf)]
            integrality = np.r_[np.ones(count, dtype=np.int32), np.zeros(len(duplicable), dtype=np.int32)]
            upper = np.r_[np.ones(count), np.full(len(duplicable), np.inf)]
            result = milp(c=cost, integrality=integrality, bounds=Bounds(0, upper),
                          constraints=LinearConstraint(constraints, lower, target),
                          options={'time_limit': timeout, 'threads': 2, 'mip_rel_gap': 0.0001})
            if result.x is not None:
                chosen = [col for col, value in zip(cols, result.x) if value > 0.5]
                if len(chosen) == size and len({col.plane for col in chosen}) == size:
                    seen = available[:prob.groups] == 0
                    for idx, route in enumerate(chosen):
                        tickets = []
                        for ticket in route.tickets:
                            group = ticket[0]
                            if not seen[group]:
                                seen[group] = True
                                tickets.append(ticket)
                        if len(tickets) != len(route.tickets):
                            keep = np.array([ticket[0] for ticket in tickets], dtype=np.int32)
                            chosen[idx] = replace(route, tickets=tuple(tickets),
                                                  rows=np.r_[keep, route.rows[len(route.tickets):]],
                                                  value=route.value - sum(int(prob.benefit[ticket[0]]) for ticket in route.tickets if ticket not in tickets))
                    return chosen
        return None

    def pricing(self, iterations):
        prob = self.problem
        last_dual = None
        for step in range(iterations):
            if self.remaining() < 12:
                return
            grouped = [[pair[0] for pair in pool.values()] for pool in self.pool]
            lp = self.choose(grouped, prob.cap, min(5, self.remaining() * 0.15), True)
            if lp is None:
                return
            result, cols = lp
            dual = -result.ineqlin.marginals
            prices = np.rint(dual if last_dual is None else 0.72 * dual + 0.28 * last_dual).astype(np.int32)
            last_dual = dual if last_dual is None else 0.55 * dual + 0.45 * last_dual
            if step % 4 == 3:
                prices = (prices * self.rng.uniform(0.45, 1.35, len(prices))).astype(np.int32)
            weights = prob.benefit - prices[:prob.groups]
            choices = {int(seat): prob.choices(weights, int(seat)) for seat in np.unique(prob.seats)}
            resource = prob.resource_prices(None, prices)
            self.age += 1
            for plane, seat in enumerate(prob.seats):
                self.add(prob.search(plane, choices[int(seat)], resource))
            if step == iterations - 1 or step % 8 == 7:
                print(f'pricing {step+1}: {len(cols)} routes; restricted LP {-result.fun-int(prob.penalty.sum()):.0f}', flush=True)
                self.master(result, cols, min(13, self.remaining() * 0.1))
            if sum(map(len, self.pool)) > 8300:
                self.trim(prices)

    def trim(self, prices):
        for plane, pool in enumerate(self.pool):
            ordered = sorted(pool.values(), key=lambda item: item[0].value - int(prices[item[0].rows].sum()) +
                             min(0, item[1] - self.age) * 3, reverse=True)
            self.pool[plane] = {(r.flights, r.tickets): (r, stamp) for r, stamp in ordered[:120]}
            self.add(self.best[plane])

    def master(self, relax=None, cols=None, timeout=10):
        prob = self.problem
        if timeout < 0.2:
            return
        if relax is None:
            shortlist = [[pair[0] for pair in pool.values()] for pool in self.pool]
        else:
            shortlist = [[] for _ in range(prob.fleet)]
            dual = -relax.ineqlin.marginals
            support = {id(route) for route, x in zip(cols, relax.x) if x > 1e-7}
            for plane, pool in enumerate(self.pool):
                candidates = sorted((pair[0] for pair in pool.values()),
                                    key=lambda r: (id(r) in support, r.value - float(dual[r.rows].sum())), reverse=True)
                shortlist[plane] = candidates[:min(len(candidates), 70)]
        for plane, route in enumerate(self.best):
            if not any(r is route for r in shortlist[plane]):
                shortlist[plane].append(route)
        selection = self.choose(shortlist, prob.cap, timeout)
        if selection:
            selection.sort(key=lambda route: route.plane)
            self.incumbent(selection, 'route master')

    def neighborhood(self, count, aggressive=False):
        prob = self.problem
        if self.remaining() < 1.5:
            return
        self.age += 1
        old = list(self.best)
        order = self.rng.choice(prob.fleet, count, replace=False)
        fixed = list(old)
        for plane in order:
            fixed[plane] = None
        usage = self.use(fixed)
        available = prob.cap - usage
        raw = np.where(available[:prob.groups] > 0, prob.benefit, 0)
        used = self.use([old[plane] for plane in order])
        ticket_prices = np.where(used[:prob.groups] > 0, self.rng.uniform(0.06, 0.36, prob.groups) * prob.benefit, 0)
        for repeat in range(3 if aggressive else 2):
            prices = self.rng.integers(0, 1 + repeat * 4, len(usage), dtype=np.int32)
            if repeat == 0:
                prices += np.maximum(used - available + 1, 0) * self.rng.integers(0, 8, len(usage), dtype=np.int32)
            resources = prob.resource_prices(usage, prices)
            weights = np.rint((raw - ticket_prices) * self.rng.uniform(0.78, 1.22, prob.groups)).astype(np.int32) if repeat else raw
            by_seat = {int(seat): prob.choices(weights, int(seat)) for seat in np.unique(prob.seats[order])}
            for plane in order:
                if self.remaining() < 0.8:
                    return
                self.add(prob.search(plane, by_seat[int(prob.seats[plane])], resources))
        shortlist = []
        for plane in order:
            feasible = [route for route, _ in self.pool[plane].values() if np.all(available[route.rows[len(route.tickets):]] > 0)]
            if not any(route is old[plane] for route in feasible):
                feasible.append(old[plane])
            feasible.sort(key=lambda route: -route.value)
            shortlist.append(feasible)
        selection = self.choose(shortlist, available, min(2.5 if aggressive else 0.9, self.remaining() - 0.4))
        if selection:
            for route in selection:
                fixed[route.plane] = route
            self.incumbent(fixed, f'{count}-aircraft repair')

    def rebook(self, timeout):
        if timeout < 0.15:
            return
        prob = self.problem
        opts, values, rows, cols, vals = [], [], [], [], []
        limit = [1] * prob.groups
        for route in self.best:
            plane = route.plane
            offset = len(limit)
            limit += [2, prob.seats[plane]] * len(route.flights)
            for idx, key in enumerate(route.flights):
                origin, mid, depart = prob.decode(key)
                dlist = [(mid, (idx,))]
                if idx + 1 < len(route.flights):
                    _, dest, next_dep = prob.decode(route.flights[idx+1])
                    if dest != origin and next_dep == depart + prob.travel[origin, mid] + prob.turn:
                        dlist.append((dest, (idx, idx+1)))
                for dest, legs in dlist:
                    for group in prob.by_od[origin, dest]:
                        if not prob.tfirst[group, mid, plane] <= depart <= prob.tlast[group, mid, plane]:
                            continue
                        opts.append((plane, (group, mid, depart)))
                        col = len(values)
                        values.append(-prob.benefit[group])
                        rows.append(group); cols.append(col); vals.append(1)
                        for leg in legs:
                            rows.extend((offset + 2*leg, offset + 2*leg+1))
                            cols.extend((col, col))
                            vals.extend((1, prob.people[group]))
        if not values:
            return
        matrix = sparse.csc_matrix((np.array(vals, dtype=float), (rows, cols)), shape=(len(limit), len(values)))
        result = milp(c=np.asarray(values), integrality=np.ones(len(values), dtype=np.int32), bounds=Bounds(0, 1), constraints=LinearConstraint(matrix, 0, limit),
                      options={'time_limit': timeout, 'threads': 2})
        if result.x is None:
            return
        bookings = [[] for _ in self.best]
        for (plane, ticket), value in zip(opts, result.x):
            if value > 0.5:
                bookings[plane].append(ticket)
        match = [self.add(prob.make_route(route.plane, route.flights, tuple(sorted(bookings[route.plane])))) for route in self.best]
        self.incumbent(match, 'ticket reassignment')


def main():
    started = time.monotonic()
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = started + max(1, seconds_left - min(18, max(2, seconds_left // 22)))
    warnings.filterwarnings('ignore', message='Unrecognized options detected')
    problem = Problem(sys.argv[1])
    opt = Optimizer(problem, sys.argv[2], deadline)
    order = sorted(range(problem.fleet), key=lambda plane: (problem.base[plane], -problem.battery[plane], plane))
    initial = opt.construct(order)
    if initial is None:
        for _ in range(20):
            initial = opt.construct(opt.rng.permutation(problem.fleet))
            if initial is not None:
                break
    if initial is None:
        raise RuntimeError('Unable to construct a complete schedule')
    opt.incumbent(initial, 'initial fleet schedule')
    if opt.remaining() > 2:
        opt.coordinate(initial, passes=4)
    if opt.remaining() > 2:
        opt.rebook(min(1.5, opt.remaining() / 3))
    if opt.remaining() > 22:
        for jitter in (0.08, 0.19, 0.27):
            if opt.remaining() < 14:
                break
            schedule = opt.construct(opt.rng.permutation(problem.fleet), jitter)
            if schedule is not None:
                opt.incumbent(schedule, 'fleet restart')
                opt.coordinate(schedule, passes=2)
    if opt.remaining() > 25:
        opt.pricing(max(8, min(42, int(opt.remaining() / 11))))
    iteration = 0
    while opt.remaining() > 2.2:
        iteration += 1
        count = int(opt.rng.choice([4, 6, 9, 12, 16, 20], p=[0.13, 0.18, 0.23, 0.19, 0.17, 0.10]))
        opt.neighborhood(count, aggressive=(iteration % 4 == 0 or iteration % 4 == 3))
        if iteration % 10 == 0 and opt.remaining() > 6:
            opt.coordinate(opt.best, passes=2)
            opt.rebook(min(2, opt.remaining() / 4))
        if iteration % 50 == 0 and opt.remaining() > 75:
            opt.pricing(8)
    opt.rebook(min(1, opt.remaining() - 0.15))
    print(f'Final objective {opt.best_value - int(problem.penalty.sum())}', flush=True)


if __name__ == '__main__':
    main()
