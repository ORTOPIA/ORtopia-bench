import functools
import heapq
import itertools
import math
import random


_INSTANCE_HASH = "db02ceacc2baf33cc17dbbba1bd72b897b639fd401b1c34c2b56391a45044108"
_EPS = 1e-8


def _instance(data):
    return data.get("mathematical_model_data", data)


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class _RoutingSearch:
    def __init__(self, data, remaining):
        self.data = data
        self.remaining = remaining
        self.random = random.Random(134049)
        self.vertices = [0] + sorted(v for v in data["V"] if v != 0)
        self.count = len(self.vertices) - 1
        self.clients = list(range(1, self.count + 1))
        self.index = {vertex: index for index, vertex in enumerate(self.vertices)}
        self.full = (1 << self.count) - 1
        self.bit = [0] + [1 << (index - 1) for index in self.clients]
        self.node = dict(zip(self.bit, range(self.count + 1)))
        self.capacity = data["q_bar"]
        self.fleet = data["m"]
        self.demand = [data["q"][str(vertex)] for vertex in self.vertices]
        self.route_floor = math.ceil(sum(self.demand) / self.capacity)
        points = [data["coordinates"][str(vertex)] for vertex in self.vertices]
        self.dist = [[math.hypot(x1 - x2, y1 - y2) for x2, y2 in points] for x1, y1 in points]
        self.angle = [math.atan2(y - points[0][1], x - points[0][0]) for x, y in points]
        self.nearest = [sorted(self.clients, key=lambda client: self.dist[pos][client]) for pos in range(self.count + 1)]
        self.near_masks = [sum(self.bit[pos] for pos in nearby[:15]) for nearby in self.nearest]
        self.route_demand = functools.lru_cache(maxsize=150000)(self._route_demand)
        self.route = functools.lru_cache(maxsize=115000)(self._route)
        self.path = functools.lru_cache(maxsize=350000)(self._path)
        self.repartition = functools.lru_cache(maxsize=30000)(self._repartition)
        self.pool = {}
        self.elite = {}
        self.best = ()
        self.best_value = math.inf
        self.iteration = 0
        self.dual = None
        self.priced = set()
        self.price_calls = 0

    def _route_demand(self, mask):
        if not mask:
            return 0
        bit = mask & -mask
        return self.demand[self.node[bit]] + self.route_demand(mask ^ bit)

    def _path(self, mask, end):
        if not mask:
            return self.dist[0][end], (end,)
        dist = self.dist[end]
        best = math.inf
        best_path = ()
        for bit in _bits(mask):
            previous = self.node[bit]
            cost, path = self.path(mask ^ bit, previous)
            candidate = cost + dist[previous]
            if candidate < best:
                best, best_path = candidate, path
        return best, best_path + (end,)

    def _route(self, mask):
        if not mask:
            return 0.0, ()
        best = math.inf
        best_path = ()
        for bit in _bits(mask):
            end = self.node[bit]
            cost, path = self.path(mask ^ bit, end)
            candidate = cost + self.dist[0][end]
            if candidate < best:
                best, best_path = candidate, path
        return best, best_path

    def _repartition(self, union):
        if self.route_demand(union) <= self.capacity:
            return self.route(union)[0], union, 0
        if union.bit_count() > 14:
            return math.inf, 0, 0
        half_bits = tuple(_bits(union))
        pivot = half_bits[0]
        lower_bound = self.route_demand(union) - self.capacity
        best = math.inf
        first = second = 0

        def enumerate_half(bits):
            subsets = [(0, 0)]
            for bit in bits:
                quantity = self.demand[self.node[bit]]
                subsets += [(volume + quantity, mask | bit) for volume, mask in subsets]
            return subsets

        split = (len(half_bits) + 1) // 2
        first_parts = enumerate_half(half_bits[1:split])
        second_parts = enumerate_half(half_bits[split:])
        fixed_load = self.demand[self.node[pivot]]
        capacity = self.capacity
        route = self.route
        for left_load, left in first_parts:
            left |= pivot
            low, high = lower_bound - fixed_load - left_load, capacity - fixed_load - left_load
            for right_load, right in second_parts:
                if low <= right_load <= high:
                    subset = left | right
                    complement = union ^ subset
                    value = route(subset)[0] + route(complement)[0]
                    if value < best:
                        best, first, second = value, subset, complement
        return best, first, second

    def value(self, plan):
        return math.fsum(self.route(mask)[0] for mask in plan)

    def _feasible(self, plan):
        if len(plan) > self.fleet:
            return False
        covered = 0
        for mask in plan:
            if not mask or covered & mask or self.route_demand(mask) > self.capacity:
                return False
            covered |= mask
        return covered == self.full

    def record_plan(self, plan, value=None):
        if not self._feasible(plan):
            return
        plan = tuple(sorted(plan))
        if value is None:
            value = self.value(plan)
        for mask in plan:
            old = self.pool.get(mask)
            if old is None or value < old[0]:
                self.pool[mask] = (value, self.iteration, self.route(mask)[0])
        if value < self.best_value - _EPS:
            self.best, self.best_value = plan, value
        if len(self.elite) < 24 or value < max(self.elite.values()) - _EPS:
            self.elite[plan] = value
            if len(self.elite) > 24:
                del self.elite[max(self.elite, key=lambda candidate: self.elite[candidate])]

    def polish(self, plan, max_steps=65, wide=False):
        live = list(plan)
        costs = [self.route(mask)[0] for mask in live]
        near = [self._route_near(mask) for mask in live]
        pair_checked = set()
        for step in range(max_steps):
            if self.remaining() < 0.18:
                break
            move = None
            gain = _EPS
            for first_pos, first in enumerate(live):
                if not first:
                    continue
                for second_pos in range(first_pos + 1, len(live)):
                    second = live[second_pos]
                    if not second or (not wide and not (near[first_pos] & second or near[second_pos] & first)):
                        continue
                    pair_key = (first, second)
                    if pair_key in pair_checked:
                        continue
                    alt, left, right = self.repartition(first | second)
                    delta = costs[first_pos] + costs[second_pos] - alt
                    if delta > gain:
                        gain, move = delta, (first_pos, second_pos, left, right)
                    elif delta <= _EPS:
                        pair_checked.add(pair_key)
                if self.remaining() < 0.18:
                    break
            if move is None:
                break
            first_pos, second_pos, left, right = move
            live[first_pos], live[second_pos] = left, right
            costs[first_pos], costs[second_pos] = self.route(left)[0], self.route(right)[0]
            near[first_pos], near[second_pos] = self._route_near(left), self._route_near(right)
        return tuple(mask for mask in live if mask)

    def _route_near(self, mask):
        near = 0
        for bit in _bits(mask):
            near |= self.near_masks[self.node[bit]]
        return near

    def split(self, order, fleet=None):
        if fleet is None:
            fleet = self.fleet
        count = len(order)
        if not count:
            return ()
        ends = [[] for _ in range(count)]
        for start in range(count):
            segment_demand, mask = 0, 0
            for end in range(start, count):
                client = order[end]
                segment_demand += self.demand[client]
                if segment_demand > self.capacity:
                    break
                mask |= self.bit[client]
                ends[start].append((end + 1, mask, self.route(mask)[0]))
        previous = {0: (0.0, ())}
        best = (math.inf, None)
        for _ in range(fleet):
            following = {}
            for start, (cost, plan) in previous.items():
                if start == count:
                    continue
                for end, mask, route_cost in ends[start]:
                    total = cost + route_cost
                    old = following.get(end)
                    if old is None or total < old[0]:
                        following[end] = (total, (*plan, mask))
            if not following:
                break
            final = following.get(count)
            if final is not None and final[0] < best[0]:
                best = final
            previous = following
        return best[1]

    def sweep(self, randomize):
        rng = self.random
        if randomize:
            noise = rng.uniform(0.03, 0.65)
            angle = [theta + rng.uniform(-noise, noise) for theta in self.angle]
            order = sorted(self.clients, key=lambda client: angle[client])
        else:
            order = sorted(self.clients, key=lambda client: self.angle[client])
        offset = rng.randrange(len(order))
        return self.split(order[offset:] + order[:offset])

    def crossover(self, first, second):
        rng = self.random
        start = rng.randrange(len(first))
        first = first[start:] + first[:start]
        initial = first[:rng.randint(1, max(2, len(first) * 2 // 3))]
        fixed = sum(initial)
        remainder = []
        second = sorted(second, key=self._sector)
        offset = rng.randrange(len(second))
        for mask in second[offset:] + second[:offset]:
            route = self.route(mask)[1]
            if rng.random() < 0.5:
                route = route[::-1]
            remainder.extend(client for client in route if not fixed & self.bit[client])
        split = self.split(remainder, min(self.fleet - len(initial), len(remainder)))
        return None if split is None else initial + split

    def _sector(self, mask):
        clients = [self.node[bit] for bit in _bits(mask)]
        return math.atan2(sum(math.sin(self.angle[client]) for client in clients),
                          sum(math.cos(self.angle[client]) for client in clients))

    def ruin(self, source):
        rng = self.random
        plan = list(source)
        size = rng.randint(7, 29)
        strategy = rng.randrange(5)
        center = rng.choice(self.clients)
        if strategy == 0:
            remove = rng.sample(self.clients, size)
        elif strategy == 1:
            remove = sorted(self.clients, key=lambda client: self.dist[center][client] * rng.uniform(0.68, 1.32))[:size]
        elif strategy == 2:
            losses = []
            for mask in source:
                cost = self.route(mask)[0]
                for bit in _bits(mask):
                    savings = cost - self.route(mask ^ bit)[0]
                    losses.append((savings * rng.uniform(0.35, 1.65), self.node[bit]))
            remove = [client for _, client in sorted(losses, reverse=True)[:size]]
        else:
            distance = self.dist[center]
            plan.sort(key=lambda mask: min(distance[self.node[bit]] for bit in _bits(mask)) * rng.uniform(0.65, 1.35))
            removed = plan[:rng.randint(min(2, len(plan)), min(7, len(plan)))]
            plan = plan[len(removed):]
            remove = [self.node[bit] for mask in removed for bit in _bits(mask)]
        mask = sum(self.bit[client] for client in remove)
        plan = [route & ~mask for route in plan if route & ~mask]
        return self.repair(plan, remove)

    def repair(self, plan, missing):
        rng = self.random
        plan, missing = list(plan), list(missing)
        loads = [self.route_demand(mask) for mask in plan]
        target = min(self.fleet, max(self.route_floor, len(plan)) + rng.choices((0, 1, 2, 3), (4, 6, 3, 1))[0])
        slot_bias = rng.uniform(0.0, 6.0)
        perturb = rng.uniform(0.0, 0.32)
        regret_weight = rng.uniform(0.25, 2.0)
        options = {}

        def score(client, slot):
            key = (client, plan[slot])
            old = options.get(key)
            if old is not None:
                return old
            bit = self.bit[client]
            before = plan[slot]
            cost = self.route(before | bit)[0] - self.route(before)[0]
            cost *= rng.uniform(1 - perturb, 1 + perturb)
            options[key] = cost
            return cost

        while missing:
            choice = None
            priority = -math.inf
            spare = len(plan) < target
            for client in missing:
                best = self.dist[0][client] * 2 + slot_bias if spare else math.inf
                second = math.inf
                best_slot = len(plan)
                amount = self.demand[client]
                for slot, volume in enumerate(loads):
                    if volume + amount <= self.capacity:
                        cost = score(client, slot)
                        if cost < best:
                            best, best_slot, second = cost, slot, best
                        elif cost < second:
                            second = cost
                if not math.isfinite(best):
                    if len(plan) >= self.fleet:
                        return None
                    second = best = 2 * self.dist[0][client] + slot_bias
                    best_slot = len(plan)
                    weight = 20.0 + amount
                else:
                    regret = second - best if math.isfinite(second) else 12.0
                    weight = regret_weight * regret + 0.28 * best + 0.35 * amount
                if weight > priority:
                    priority, choice = weight, (client, best_slot)
            client, slot = choice
            if slot == len(plan):
                plan.append(self.bit[client])
                loads.append(self.demand[client])
            else:
                plan[slot] |= self.bit[client]
                loads[slot] += self.demand[client]
            missing.remove(client)
        return tuple(plan)

    def price_routes(self):
        """Bounded elementary path search in increasing load order."""
        if self.dual is None or self.remaining() < 2 or min(self.demand[1:]) <= 0:
            return
        self.price_calls += 1
        rng = self.random
        width = (5, 9, 16, 24)[self.price_calls % 4]
        fanout = (15, 20, 25, 28)[self.price_calls % 4]
        dual = self.dual
        if self.price_calls % 3 == 0:
            sigma = rng.uniform(0.16, 0.85)
            dual = [price + rng.gauss(0, sigma) for price in dual]
        elif self.price_calls % 5 == 0:
            dual = [price + rng.uniform(0, 1.0) for price in dual]
        capacity = self.capacity
        demand, dist, bits = self.demand, self.dist, self.bit
        moves = [()]
        for client in self.clients:
            close = self.nearest[client][1:fanout + 1]
            worthwhile = heapq.nsmallest(7, (other for other in self.clients if other != client),
                                          key=lambda other: dist[client][other] + dist[0][other] - dual[other])
            possible = dict.fromkeys(close + worthwhile)
            moves.append(tuple((other, bits[other], demand[other], dist[client][other] - dual[other])
                               for other in possible))
        labels = [[{} for _ in self.vertices] for _ in range(capacity + 1)]
        for client in self.clients:
            labels[demand[client]][client][bits[client]] = dist[0][client] - dual[client]
        candidates = {}
        per_node = [[] for _ in self.vertices]
        for quantity in range(1, capacity + 1):
            if self.remaining() < 0.9:
                break
            active = labels[quantity]
            for client in self.clients:
                bucket = active[client]
                if not bucket:
                    continue
                keep = heapq.nsmallest(width, bucket.items(), key=lambda pair: pair[1])
                future = [(labels[quantity + volume][other], bit, edge)
                          for other, bit, volume, edge in moves[client] if quantity + volume <= capacity]
                home = dist[0][client]
                for mask, reduced_path in keep:
                    closed = reduced_path + home
                    if closed < candidates.get(mask, math.inf):
                        candidates[mask] = closed
                    for target, bit, edge in future:
                        if not (bit & mask):
                            combined = mask | bit
                            cost = reduced_path + edge
                            if cost < target.get(combined, math.inf):
                                target[combined] = cost
                bucket.clear()
        routes = heapq.nsmallest(1250, candidates, key=lambda route: candidates[route])
        for client in self.clients:
            bucket = per_node[client]
            flag = bits[client]
            bucket.extend(heapq.nsmallest(7, (mask for mask in candidates if mask & flag),
                                          key=lambda route: candidates[route]))
            routes.extend(bucket)
        hot = set()
        for mask in dict.fromkeys(routes):
            known = self.pool.get(mask)
            cost = self.route(mask)[0] if known is None else known[2]
            reduced = cost - sum(self.dual[self.node[bit]] for bit in _bits(mask))
            if known is None:
                self.pool[mask] = (self.best_value + 12.0, self.iteration, cost)
            if reduced <= 1.2:
                hot.add(mask)
        self.priced = hot

    def update_prices(self):
        """Allocate route cost to clients using marginal removals and demand."""
        prices = [0.0] * len(self.vertices)
        for mask in self.best:
            cost = self.pool[mask][2]
            marginal = [(bit, max(0.0, cost - self.route(mask ^ bit)[0])) for bit in _bits(mask)]
            residual = (cost - sum(weight for _, weight in marginal)) / self.route_demand(mask)
            for bit, weight in marginal:
                node = self.node[bit]
                prices[node] = weight + self.demand[node] * residual
        if self.dual is not None:
            prices = [0.7 * fresh + 0.3 * old for fresh, old in zip(prices, self.dual)]
        self.dual = prices

    def partition(self, incumbent, candidates, fleet, stop, node_limit):
        """Search disjoint covers of the incumbent's customer set using the given routes."""
        universe = sum(incumbent)
        by_node = {bit: [] for bit in _bits(universe)}
        ratios = dict.fromkeys(by_node, math.inf)
        for mask in candidates:
            cost = self.pool[mask][2]
            members = tuple(_bits(mask))
            volume = self.route_demand(mask)
            reduced = cost - sum(self.dual[self.node[bit]] for bit in members)
            ratio = reduced / volume
            for bit in members:
                by_node[bit].append((ratio, mask, cost, volume))
                ratios[bit] = min(ratios[bit], ratio)
        lower = {bit: self.dual[self.node[bit]] + self.demand[self.node[bit]] * ratios[bit]
                 for bit in by_node}
        for choices in by_node.values():
            choices.sort()
        pivot_order = sorted(by_node, key=lambda bit: (len(by_node[bit]), -lower[bit]))
        bound_cost = {mask: sum(lower[bit] for bit in _bits(mask)) for mask in candidates}
        best = [sum(self.pool[mask][2] for mask in incumbent), incumbent]
        path = []
        visited = {}
        calls = [0]

        def branch(left, slots, volume, cost, lower_left):
            if cost + lower_left >= best[0] - _EPS or volume > slots * self.capacity:
                return
            if not left:
                best[:] = [cost, tuple(path)]
                return
            if calls[0] >= node_limit or self.remaining() <= stop:
                return
            calls[0] += 1
            state = (left, slots)
            if cost >= visited.get(state, math.inf) - _EPS:
                return
            visited[state] = cost
            options = None
            for bit in pivot_order:
                if left & bit:
                    minimum = volume - (slots - 1) * self.capacity
                    viable = [choice for choice in by_node[bit] if not (choice[1] & ~left) and choice[3] >= minimum]
                    if not viable:
                        return
                    if options is None or len(viable) < len(options):
                        options = viable
                    if len(options) == 1:
                        break
            for _, mask, route_cost, route_volume in options:
                path.append(mask)
                branch(left ^ mask, slots - 1, volume - route_volume, cost + route_cost,
                       lower_left - bound_cost[mask])
                path.pop()
                if calls[0] >= node_limit or self.remaining() <= stop:
                    break

        volume = sum(self.demand[self.node[bit]] for bit in by_node)
        branch(universe, fleet, volume, 0.0, sum(lower.values()))
        return best[1]

    def recombine(self, allowance):
        if self.remaining() < 1 or not self.best:
            return None
        rng = self.random
        stop = max(0.4, self.remaining() - allowance)
        plan = self.best
        prices = self.dual
        scores = [(cost - sum(prices[self.node[bit]] for bit in _bits(mask)) + rng.uniform(0.0, 0.65), mask)
                  for mask, (_, _, cost) in self.pool.items()]
        scores.sort()
        pool = [mask for _, mask in scores]
        focuses = pool[:200]
        rng.shuffle(focuses)
        spare = self.fleet - len(plan)
        if self.price_calls % 4 == 0 and self.remaining() > stop + 0.2:
            routes = list(dict.fromkeys((*plan, *pool[:850])))
            updated = self.partition(plan, routes, self.fleet, stop + 0.15, 2400)
            if self.value(updated) < self.value(plan) - _EPS:
                return updated
        for focus in focuses[:27]:
            if self.remaining() <= stop + 0.02:
                break
            pivot = self.node[rng.choice(tuple(_bits(focus)))]
            size = min(len(plan), rng.randint(4, 8))
            distances = self.dist[pivot]
            nearest = sorted(plan, key=lambda mask: (
                not bool(focus & mask), min(distances[self.node[bit]] for bit in _bits(mask))))
            local = tuple(nearest[:size])
            outside = ~sum(local)
            routes = list(dict.fromkeys((*local, *(mask for mask in pool if not (mask & outside)))))
            if len(routes) == size:
                continue
            checkpoint = max(stop, self.remaining() - 0.25)
            updated = self.partition(local, routes[:1250], size + spare, checkpoint, 3600)
            if self.value(updated) < self.value(local) - _EPS:
                return tuple(nearest[size:]) + updated
        return None

    def trim_pool(self):
        if len(self.pool) <= 45000 or self.remaining() < 2:
            return
        elite = {mask for plan in self.elite for mask in plan}
        preserve = set(self.best) | elite | self.priced
        dual = self.dual
        iteration = self.iteration

        def score(item):
            mask, (rank, date, cost) = item
            age = min(50.0, 0.1 * (iteration - date))
            reduced = 0.0 if dual is None else cost - sum(dual[self.node[bit]] for bit in _bits(mask))
            return rank + age + 5.0 * reduced

        trimmed = dict(heapq.nsmallest(28000, self.pool.items(), key=score))
        trimmed.update((mask, self.pool[mask]) for mask in preserve)
        self.pool = trimmed

    def run(self, initial):
        self.record_plan(initial)
        if self.remaining() < 0.2:
            return self.best
        for attempt in range(20):
            if self.remaining() < 0.26:
                break
            base = self.sweep(attempt > 4)
            if base is not None:
                self.record_plan(base)
        self.record_plan(self.polish(self.best, max_steps=28))
        current, current_value = self.best, self.best_value
        rng = self.random
        stale = 0
        last_partition_remaining = self.remaining() + 2.0
        while self.remaining() > 0.45:
            self.iteration += 1
            progress = False
            last_best = self.best_value
            if (len(self.pool) > 275 and last_partition_remaining - self.remaining() > 3.5
                    and self.remaining() > 2.0):
                self.update_prices()
                self.price_routes()
                joined = self.recombine(1.2 if stale < 30 else 2.0)
                last_partition_remaining = self.remaining()
                self.trim_pool()
                if joined is not None:
                    self.record_plan(joined)
                    self.record_plan(self.polish(joined, max_steps=20))
                progress = self.best_value < last_best - _EPS
            if progress or stale >= 40:
                current = self.best if progress or rng.random() < 0.5 else rng.choice(list(self.elite))
                current_value = self.value(current)
                stale = 0
            roll = rng.random()
            if roll < 0.15:
                candidate = self.crossover(current, rng.choice(list(self.elite)))
            elif roll < 0.19:
                candidate = self.sweep(True)
            else:
                candidate = self.ruin(current if roll < 0.89 else rng.choice(list(self.elite)))
            if candidate is None:
                stale += 1
                continue
            self.record_plan(candidate)
            candidate = self.polish(candidate, max_steps=25, wide=rng.random() < 0.12)
            value = self.value(candidate)
            self.record_plan(candidate, value)
            if self.best_value < last_best - _EPS:
                stale = 0
                current, current_value = self.best, self.best_value
            else:
                stale += 1
                temperature = 1.20 + (stale % 40) * 0.025
                if value <= current_value or (value <= self.best_value * 1.055 and rng.random() < math.exp((current_value - value) / temperature)):
                    current, current_value = candidate, value
        return self.best

    def answer(self, plan):
        if not self._feasible(plan):
            raise ValueError("Search did not produce a complete feasible plan")
        decisions = {f"x[{i},{j}]": 0 for i in self.vertices for j in self.vertices if i != j}
        segments = []
        for mask in plan:
            previous = 0
            sequence = self.route(mask)[1]
            quantities = itertools.accumulate(self.demand[client] for client in sequence)
            for index, (client, served_quantity) in enumerate(zip(sequence, quantities), 1):
                source, target = self.vertices[previous], self.vertices[client]
                decisions[f"x[{source},{target}]"] = 1
                decisions[f"order[{target}]"] = index
                decisions[f"load[{target}]"] = served_quantity
                segments.append(self.dist[previous][client])
                previous = client
            decisions[f"x[{self.vertices[previous]},0]"] = 1
            segments.append(self.dist[previous][0])
        return {
            "problem_id": "P0122",
            "schema_version": "benchmark.template.v1",
            "instance_sha256": _INSTANCE_HASH,
            "decisions": decisions,
            "objective_value": math.fsum(segments),
        }


def solve_algorithm(data, remaining):
    problem = _instance(data)
    search = _RoutingSearch(problem, remaining)
    initial = tuple(sum(search.bit[search.index[vertex]] for vertex in route if vertex != 0)
                    for route in problem["initial_routes"])
    if not search._feasible(initial):
        raise ValueError("Supplied initial routes do not cover the instance feasibly")
    return search.answer(search.run(initial))


def solution_value(data, answer):
    points = _instance(data)["coordinates"]
    terms = []
    for name, selected in answer["decisions"].items():
        if name.startswith("x[") and selected:
            source, target = name[2:-1].split(",")
            first, second = points[source], points[target]
            terms.append(selected * math.hypot(first[0] - second[0], first[1] - second[1]))
    return math.fsum(terms)
