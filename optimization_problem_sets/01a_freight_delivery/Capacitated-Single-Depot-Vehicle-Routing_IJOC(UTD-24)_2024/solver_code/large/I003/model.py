import math
from itertools import permutations

import numpy as np


class _RoutingSearch:
    def __init__(self, data):
        self.data = data.get("mathematical_model_data", data)
        self.nodes = [0] + [node for node in self.data["V"] if node != 0]
        self.labels = {node: idx for idx, node in enumerate(self.nodes)}
        self.demands = np.array([self._item("q", node) for node in self.nodes], dtype=np.int32)
        self.points = np.array([self._item("coordinates", node) for node in self.nodes], dtype=float)
        self.capacity = self.data["q_bar"]
        self.fleet = self.data["m"]
        self.count = len(self.nodes)
        diff = self.points[:, None, :] - self.points[None, :, :]
        self.dist = np.hypot(diff[:, :, 0], diff[:, :, 1])
        self.radial = self.dist[0]
        self.rng = np.random.default_rng(295109)
        self.neighbors = np.argsort(self.dist, axis=1, kind="stable")
        self.cnear = self.neighbors[1:, :25]
        self.arc_orders = {}
        self.segment_patterns = {}
        self.route_cache = {}
        self.mask_cache = {}

    def _item(self, key, node):
        table = self.data[key]
        return table[str(node)] if str(node) in table else table[node]

    def seed(self):
        return [[self.labels[node] for node in route[1:-1]] for route in self.data["initial_routes"]]

    def cost(self, routes):
        return math.fsum(self.dist[frm, to] for route in routes if route
                         for frm, to in zip([0] + route, route + [0]))

    def ordered(self, route):
        length = len(route)
        if length <= 2:
            return route
        key = tuple(sorted(route))
        saved = self.route_cache.get(key)
        if saved is not None:
            return list(saved)
        if length <= 7:
            if length not in self.arc_orders:
                self.arc_orders[length] = np.array([perm for perm in permutations(range(length))
                                                   if perm[0] < perm[-1]], dtype=np.intp)
            choices = np.asarray(key)[self.arc_orders[length]]
            costs = self.radial[choices[:, 0]] + self.radial[choices[:, -1]]
            costs += self.dist[choices[:, :-1], choices[:, 1:]].sum(axis=1)
            best = choices[costs.argmin()].tolist()
        elif length <= 11:
            towns = np.asarray(key, dtype=np.intp)
            paths, _, bits = self.path_dp(towns)
            best = self.from_path(towns, len(paths) - 1, paths, bits)
        else:
            best = route[:]
            loops = True
            while loops:
                loops = False
                around = [0] + best + [0]
                for first in range(length - 1):
                    for last in range(first + 1, length):
                        left, start = around[first:first + 2]
                        end, right = around[last + 1:last + 3]
                        if self.dist[left, start] + self.dist[end, right] > self.dist[left, end] + self.dist[start, right] + 1e-9:
                            best[first:last + 1] = best[first:last + 1][::-1]
                            loops = True
                            break
                    if loops:
                        break
            return best
        if len(self.route_cache) >= 32000:
            self.route_cache.clear()
        self.route_cache[key] = tuple(best)
        return best

    def mask_patterns(self, length):
        saved = self.mask_cache.get(length)
        if saved is not None:
            return saved
        masks = np.arange(1 << length, dtype=np.int32)
        bits = 1 << np.arange(length, dtype=np.int32)
        member = (masks[:, None] & bits) != 0
        sizes = member.sum(axis=1)
        layers = [None] + [np.flatnonzero(sizes == size).astype(np.int32) for size in range(1, length + 1)]
        saved = (masks, bits, member, layers)
        self.mask_cache[length] = saved
        return saved

    def path_dp(self, towns, allowed=None):
        length = len(towns)
        masks, bits, member, layers = self.mask_patterns(length)
        local = self.dist[towns[:, None], towns[None, :]]
        depot = self.radial[towns]
        paths = np.full((len(masks), length), np.inf)
        paths[bits, np.arange(length)] = depot
        for layer in layers[2:]:
            if allowed is not None:
                layer = layer[allowed[layer]]
            for last in range(length):
                current = layer[member[layer, last]]
                if len(current):
                    paths[current, last] = (paths[current ^ bits[last]] + local[:, last]).min(axis=1)
        best = (paths + depot).min(axis=1)
        best[0] = 0.
        return paths, best, bits

    def from_path(self, towns, mask, paths, bits):
        if not mask:
            return []
        index = int(np.argmin(paths[mask] + self.radial[towns]))
        out = [int(towns[index])]
        while True:
            mask ^= int(bits[index])
            if not mask:
                break
            index = int(np.argmin(paths[mask] + self.dist[towns, out[-1]]))
            out.append(int(towns[index]))
        return out

    def savings(self, penalty, noise=0.):
        customer = np.arange(1, self.count, dtype=np.int32)
        first = np.repeat(customer, self.cnear.shape[1])
        second = self.cnear.ravel()
        allowed = (second != 0) & (first != second)
        first, second = first[allowed], second[allowed]
        drive = self.dist[first, second]
        priority = self.radial[first] + self.radial[second] - penalty * drive
        if noise:
            priority += self.rng.normal(0, noise, len(priority)) * (drive + .35)
        queue = np.argsort(-priority, kind="stable")
        routes = [[]] + [[int(node)] for node in customer]
        head = list(range(self.count))
        route_demand = self.demands.tolist()
        for index in queue:
            frm, to = int(first[index]), int(second[index])
            sender, receiver = head[frm], head[to]
            if sender == receiver or route_demand[sender] + route_demand[receiver] > self.capacity:
                continue
            left, right = routes[sender], routes[receiver]
            if (frm != left[-1] and frm != left[0]) or (to != right[0] and to != right[-1]):
                continue
            if frm != left[-1]:
                left.reverse()
            if to != right[0]:
                right.reverse()
            left.extend(right)
            for town in right:
                head[town] = sender
            route_demand[sender] += route_demand[receiver]
            routes[receiver] = []
        return [self.ordered(route) for route in routes if route]

    def split(self, tour):
        length = len(tour)
        depot, dist, demand = self.radial.tolist(), self.dist, self.demands.tolist()
        cost = [math.inf] * (length + 1)
        prev = [-1] * (length + 1)
        cost[0] = 0.
        for start, first in enumerate(tour):
            route_demand, drive, last = 0, cost[start] + depot[first], first
            for end in range(start, length):
                node = tour[end]
                route_demand += demand[node]
                if route_demand > self.capacity:
                    break
                drive += float(dist[last, node])
                value = drive + depot[node]
                if value < cost[end + 1]:
                    cost[end + 1], prev[end + 1] = value, start
                last = node
        routes = []
        end = length
        while end:
            start = prev[end]
            if start < 0:
                return []
            routes.append(self.ordered(tour[start:end]))
            end = start
        return routes[::-1]

    def sweep(self, variant):
        if variant % 3 == 0:
            offset = self.points[0].copy()
            offset += self.rng.normal(0, 1.5, size=2)
            relative = self.points[1:] - offset
            theta = np.arctan2(relative[:, 1], relative[:, 0])
            theta += self.rng.uniform(-.025, .025) * self.radial[1:]
            theta = (theta + self.rng.uniform(0, math.tau)) % math.tau
            return self.split((np.argsort(theta) + 1).tolist())
        if variant % 3 == 1:
            unvisited = np.ones(self.count, dtype=bool)
            unvisited[0] = False
            current = int(self.rng.integers(1, self.count))
            tour = []
            for _ in range(self.count - 1):
                tour.append(current)
                unvisited[current] = False
                choices = self.neighbors[current, unvisited[self.neighbors[current]]]
                if len(choices):
                    current = int(choices[0] if len(choices) == 1 or self.rng.random() > .09 else choices[1])
            return self.split(tour)
        angle = self.rng.uniform(0, math.tau)
        cosine, sine = math.cos(angle), math.sin(angle)
        horiz = cosine * self.points[1:, 0] - sine * self.points[1:, 1]
        vert = sine * self.points[1:, 0] + cosine * self.points[1:, 1]
        strips = np.floor((horiz - min(horiz) + self.rng.uniform(0, 2)) / self.rng.uniform(1.2, 3.0)).astype(int)
        return self.split((np.lexsort((np.where(strips % 2, vert, -vert), strips)) + 1).tolist())

    def patterns(self, length):
        saved = self.segment_patterns.get(length)
        if saved is None:
            start, end = np.triu_indices(length + 1)
            saved = self.segment_patterns[length] = (start, end, start != end)
        return saved

    def exchange_batch(self, left, right, left_routes, right_routes):
        nleft, nright = len(left_routes[0]), len(right_routes[0])
        start_left, end_left, nonempty_left = self.patterns(nleft)
        start_right, end_right, nonempty_right = self.patterns(nright)
        arrleft = np.array([[0] + route + [0] for route in left_routes], dtype=np.int32)
        arrright = np.array([[0] + route + [0] for route in right_routes], dtype=np.int32)
        prefleft = self.demands[arrleft].cumsum(axis=1)
        prefright = self.demands[arrright].cumsum(axis=1)
        totalleft = prefleft[:, -1, None, None]
        totalright = prefright[:, -1, None, None]
        loa = (prefleft[:, end_left] - prefleft[:, start_left])[:, :, None]
        lob = (prefright[:, end_right] - prefright[:, start_right])[:, None, :]
        allowed = (totalleft - loa + lob <= self.capacity) & (totalright - lob + loa <= self.capacity)
        prevleft, nextleft = arrleft[:, start_left, None], arrleft[:, end_left + 1, None]
        prevright, nextright = arrright[:, None, start_right], arrright[:, None, end_right + 1]
        firstleft, lastleft = arrleft[:, start_left + 1, None], arrleft[:, end_left, None]
        firstright, lastright = arrright[:, None, start_right + 1], arrright[:, None, end_right]
        hasleft, hasright = nonempty_left[None, :, None], nonempty_right[None, None, :]
        dist = self.dist
        joina, joinb = dist[prevleft, nextleft], dist[prevright, nextright]
        oldleft = np.where(hasleft, dist[prevleft, firstleft] + dist[lastleft, nextleft], joina)
        oldright = np.where(hasright, dist[prevright, firstright] + dist[lastright, nextright], joinb)
        straighta = dist[prevleft, firstright] + dist[lastright, nextleft]
        inversea = dist[prevleft, lastright] + dist[firstright, nextleft]
        straightb = dist[prevright, firstleft] + dist[lastleft, nextright]
        inverseb = dist[prevright, lastleft] + dist[firstleft, nextright]
        delta = np.where(hasright, np.minimum(straighta, inversea), joina) - oldleft
        delta += np.where(hasleft, np.minimum(straightb, inverseb), joinb) - oldright
        delta[~allowed] = np.inf
        flat = delta.reshape(len(left), -1)
        indices = flat.argmin(axis=1)
        changes = []
        for row, index in enumerate(indices):
            value = flat[row, index]
            if value < -1e-8:
                segleft, segright = divmod(int(index), len(start_right))
                first = (start_left[segleft], end_left[segleft], inverseb[row, segleft, segright] < straightb[row, segleft, segright])
                second = (start_right[segright], end_right[segright], inversea[row, segleft, segright] < straighta[row, segleft, segright])
                changes.append((value, left[row], right[row], first, second))
        return changes

    def local(self, routes, dirty, limit, alive, breadth=16):
        routes = routes[:]
        if dirty is None:
            dirty = set(range(len(routes)))
        else:
            dirty = set(dirty)
        for _ in range(limit):
            if not dirty or not alive():
                break
            owner = np.full(self.count, -1, dtype=np.int32)
            for route_id, route in enumerate(routes):
                owner[route] = route_id
            if not any(routes[idx] for idx in dirty):
                break
            src = np.repeat(owner[1:], breadth)
            dst = owner[self.cnear[:, :breadth]].ravel()
            flags = np.zeros(len(routes), dtype=bool)
            flags[list(dirty)] = True
            active = (src >= 0) & (dst >= 0) & (src != dst) & (flags[src] | flags[dst])
            src, dst = src[active], dst[active]
            lo, hi = np.minimum(src, dst), np.maximum(src, dst)
            paircodes = np.unique(lo * len(routes) + hi)
            pair_types = {}
            for code in paircodes.tolist():
                left, right = divmod(code, len(routes))
                nl, nr = len(routes[left]), len(routes[right])
                if nl > nr:
                    left, right, nl, nr = right, left, nr, nl
                pair_types.setdefault((nl, nr), []).append((left, right))
            options = []
            for (nl, nr), pairs in pair_types.items():
                left_size = (nl + 1) * (nl + 2) // 2
                right_size = (nr + 1) * (nr + 2) // 2
                step = max(1, min(160, 360000 // (left_size * right_size)))
                for idx in range(0, len(pairs), step):
                    left, right = zip(*pairs[idx:idx + step])
                    options.extend(self.exchange_batch(left, right, [routes[idx] for idx in left], [routes[idx] for idx in right]))
            dirty = set()
            for _, left, right, first, second in sorted(options, key=lambda item: item[0]):
                if left in dirty or right in dirty:
                    continue
                loa, hia, reva = first
                lob, hib, revb = second
                first_route, second_route = routes[left], routes[right]
                blocka = first_route[loa:hia][::-1] if reva else first_route[loa:hia]
                blockb = second_route[lob:hib][::-1] if revb else second_route[lob:hib]
                routes[left] = self.ordered(first_route[:loa] + blockb + first_route[hia:])
                routes[right] = self.ordered(second_route[:lob] + blocka + second_route[hib:])
                dirty.update((left, right))
            if not dirty:
                break
        return [route for route in routes if route]

    def ruin(self, routes, mode):
        owner = np.empty(self.count, dtype=np.int32)
        owner[0] = -1
        for route_id, route in enumerate(routes):
            owner[route] = route_id
        if mode == 0:
            trial = self.rng.choice(len(routes), size=min(6, len(routes)), replace=False)
            pick = min(trial, key=lambda idx: sum(self.demands[town] for town in routes[idx]) + self.rng.uniform(0, 9))
            anchor = int(self.rng.choice(routes[pick]))
        else:
            anchor = int(self.rng.integers(1, self.count))
        nearby = self.neighbors[anchor].tolist()
        target = int(self.rng.integers(12, 39)) if mode != 3 else int(self.rng.integers(38, 71))
        output = routes[:]
        touched = set()
        removed = []
        for town in nearby:
            if not town:
                continue
            route_id = int(owner[town])
            if route_id in touched:
                continue
            route = routes[route_id]
            if mode in (0, 2, 3) or self.rng.random() < .25:
                cut = route
                output[route_id] = []
            else:
                width = min(len(route), int(self.rng.integers(2, 6)))
                loc = route.index(town)
                start = int(self.rng.integers(max(0, loc - width + 1), min(loc, len(route) - width) + 1))
                cut = route[start:start + width]
                output[route_id] = route[:start] + route[start + width:]
            removed.extend(cut)
            touched.add(route_id)
            if len(removed) >= target:
                break
        return output, touched, removed

    def repair(self, routes, touched, removed, strategy):
        routes = routes[:]
        active = sum(bool(route) for route in routes)
        dirty = set(touched)
        empty = [idx for idx, route in enumerate(routes) if not route]
        pending = np.array(removed, dtype=np.int32)
        demands = self.demands[pending]
        count = len(pending)
        if len(routes) < self.fleet:
            routes.append([])
            empty.append(len(routes) - 1)
        length = len(routes)
        insertion = np.full((count, length), np.inf)
        positions = np.zeros((count, length), dtype=np.int16)
        left = np.zeros((length, max(map(len, routes)) + count + 1), dtype=np.int32)
        right = np.zeros_like(left)
        slots = np.array([len(route) + 1 for route in routes], dtype=np.int32)
        route_demand = np.array([self.demands[route].sum() for route in routes], dtype=np.int32)
        for idx, route in enumerate(routes):
            if route:
                left[idx, :slots[idx]] = [0] + route
                right[idx, :slots[idx]] = route + [0]
        nonempty = np.flatnonzero(slots > 1)
        dist = self.dist
        penalty = self.rng.uniform(0, .22) if strategy != 0 else 0.
        noise = self.rng.uniform(.02, .19) if strategy in (2, 3) else 0.
        noise_matrix = self.rng.uniform(-noise, noise, size=(count, length)) if noise else 0.
        route_columns, columns_for_leg = np.nonzero(np.arange(left.shape[1])[None, :] < slots[nonempty, None])
        route_for_leg = nonempty[route_columns]
        from_nodes, to_nodes = left[route_for_leg, columns_for_leg], right[route_for_leg, columns_for_leg]
        if len(from_nodes):
            leg_delta = dist[pending[:, None], from_nodes] + dist[pending[:, None], to_nodes] - dist[from_nodes, to_nodes]
            offsets = np.r_[0, np.cumsum(slots[nonempty])[:-1]]
            minima = np.minimum.reduceat(leg_delta, offsets, axis=1)
            slack = self.capacity - route_demand[nonempty][None, :] - demands[:, None]
            insertion[:, nonempty] = np.where(slack >= 0, minima + penalty * np.sqrt(np.maximum(slack, 0)), np.inf)
            for idx in np.unique(slots[nonempty]):
                select = np.flatnonzero(slots[nonempty] == idx)
                legs = offsets[select, None] + np.arange(idx)
                positions[:, nonempty[select]] = leg_delta[:, legs].argmin(axis=2)
        live = np.ones(count, dtype=bool)
        row_ids = np.arange(count)
        open_cost = 2 * self.radial[pending] + self.rng.uniform(.1, .85)
        if strategy in (1, 3):
            open_cost += self.rng.uniform(0, 1.75)
        for _ in range(count):
            candidate = insertion + noise_matrix if noise else insertion
            route_ids = candidate.argmin(axis=1)
            mincost = candidate[row_ids, route_ids]
            can_open = active < self.fleet
            choice = np.minimum(mincost, open_cost) if can_open else mincost
            if strategy != 0:
                num = 2 if strategy != 3 else 3
                if length >= num:
                    next_cost = np.partition(candidate, num - 1, axis=1)[:, num - 1]
                else:
                    next_cost = np.full(count, np.inf)
                next_cost = np.minimum(next_cost, open_cost + .15) if can_open else np.minimum(next_cost, choice + 40.)
                regret = np.where(np.isfinite(choice), next_cost, 0.) - np.where(np.isfinite(choice), choice, 0.)
                priority = regret - .13 * choice + .15 * demands
            else:
                priority = -choice + .35 * demands
            priority[~(live & np.isfinite(choice))] = -np.inf
            row = int(priority.argmax())
            if not np.isfinite(priority[row]):
                return None, None
            node, route_id = int(pending[row]), int(route_ids[row])
            if can_open and open_cost[row] < mincost[row]:
                if not empty:
                    if len(routes) != length:
                        raise AssertionError("route array length mismatch")
                    routes.append([])
                    empty.append(len(routes) - 1)
                    insertion = np.column_stack((insertion, np.full(count, np.inf)))
                    positions = np.column_stack((positions, np.zeros(count, dtype=np.int16)))
                    if noise:
                        noise_matrix = np.column_stack((noise_matrix, self.rng.uniform(-noise, noise, count)))
                    route_demand = np.append(route_demand, 0)
                    length += 1
                route_id = empty.pop()
                active += 1
            pos = int(positions[row, route_id])
            old = routes[route_id]
            new = routes[route_id] = old[:pos] + [node] + old[pos:]
            route_demand[route_id] += self.demands[node]
            live[row] = False
            dirty.add(route_id)
            slack = self.capacity - route_demand[route_id] - demands
            frm, to = np.array([0] + new), np.array(new + [0])
            delta = dist[pending[:, None], frm] + dist[pending[:, None], to] - dist[frm, to]
            positions[:, route_id] = delta.argmin(axis=1)
            insertion[:, route_id] = np.where(slack >= 0, delta[row_ids, positions[:, route_id]] + penalty * np.sqrt(np.maximum(slack, 0)), np.inf)
        for idx in dirty:
            routes[idx] = self.ordered(routes[idx])
        return routes, dirty

    def exact_patch(self, bundle):
        """Partition a small route bundle into at most its original route count."""
        towns = np.array(sorted(town for route in bundle for town in route), dtype=np.int32)
        length = len(towns)
        if length > (16 if len(bundle) == 3 else 15):
            return None
        masks, bits, member, layers = self.mask_patterns(length)
        subset_demands = np.zeros(len(masks), dtype=np.int32)
        for bit, town in zip(bits, towns):
            subset_demands[bit:2 * bit] = subset_demands[:bit] + self.demands[town]
        allowed = subset_demands <= self.capacity
        paths, cost, _ = self.path_dp(towns, allowed)
        cost[~allowed] = np.inf
        full = len(masks) - 1
        best_cost = self.cost(bundle)
        best_split = None
        if allowed[full] and cost[full] < best_cost - 1e-8:
            best_cost, best_split = cost[full], (full,)
        if subset_demands[full] <= 2 * self.capacity:
            candidates = masks[1:full:2]
            split_cost = cost[candidates] + cost[full ^ candidates]
            if len(candidates):
                choice = int(split_cost.argmin())
                if split_cost[choice] < best_cost - 1e-8:
                    first = int(candidates[choice])
                    best_cost, best_split = split_cost[choice], (first, full ^ first)
        if len(bundle) == 3:
            enabled = ((masks & 1) != 0) & allowed & (subset_demands >= subset_demands[full] - 2 * self.capacity)
            for size in range(1, length - 1):
                first_masks = layers[size][enabled[layers[size]]]
                if not len(first_masks):
                    continue
                remaining_size = length - size
                step = max(1, 120000 >> (remaining_size - 1))
                for offset in range(0, len(first_masks), step):
                    first = first_masks[offset:offset + step]
                    rest = first ^ full
                    rest_bits = np.broadcast_to(bits, (len(first), length))[~member[first]].reshape(-1, remaining_size)
                    best_three = rest_bits[:, :1].copy()
                    for idx in range(1, remaining_size):
                        best_three = np.concatenate((best_three, best_three | rest_bits[:, idx:idx + 1]), axis=1)
                    other = rest[:, None] ^ best_three
                    split_cost = cost[first, None] + cost[best_three] + cost[other]
                    split_cost[other == 0] = np.inf
                    row, col = np.unravel_index(split_cost.argmin(), split_cost.shape)
                    if split_cost[row, col] < best_cost - 1e-8:
                        best_cost = split_cost[row, col]
                        best_split = (int(first[row]), int(best_three[row, col]), int(other[row, col]))
        if best_split is not None:
            return [self.from_path(towns, mask, paths, bits) for mask in best_split]
        return None

    def patch_search(self, routes, alive, attempts=9):
        """Sample neighboring route groups and repair their customer partition exactly."""
        routes = routes[:]
        owner = np.empty(self.count, dtype=np.int32)
        owner[0] = -1
        for route_id, route in enumerate(routes):
            owner[route] = route_id
        touched = set()
        for attempt in range(attempts):
            if not alive():
                break
            anchor = int(self.rng.integers(1, self.count))
            origin = int(owner[anchor])
            near = list(dict.fromkeys(int(rid) for rid in owner[self.neighbors[anchor, 1:35]] if rid >= 0 and rid != origin))
            if not near:
                continue
            target = int(self.rng.choice(near[:min(4, len(near))]))
            groups = [origin, target]
            if attempt % 3 == 0 and len(near) > 1:
                third = [rid for rid in near[:6] if rid != target and len(routes[rid]) + len(routes[origin]) + len(routes[target]) <= 16]
                if third:
                    groups.append(int(self.rng.choice(third)))
            revised = self.exact_patch([routes[idx] for idx in groups])
            if revised is None:
                continue
            for rank, idx in enumerate(groups):
                routes[idx] = revised[rank] if rank < len(revised) else []
                owner[routes[idx]] = idx
                touched.add(idx)
        return routes, touched

    def answer(self, routes):
        """Encode every directed arc, and exact load and order certificates."""
        if len(routes) > self.fleet or any(not route for route in routes):
            raise ValueError("Invalid route count")
        if sorted(town for route in routes for town in route) != list(range(1, self.count)):
            raise ValueError("The routes do not cover each customer exactly once")
        decisions = {}
        selected = set()
        for route in routes:
            running = 0
            prev = 0
            for pos, town in enumerate(route, start=1):
                running += int(self.demands[town])
                if running > self.capacity:
                    raise ValueError("Overloaded route")
                label = self.nodes[town]
                decisions[f"load[{label}]"] = running
                decisions[f"order[{label}]"] = pos
                selected.add((self.nodes[prev], label))
                prev = town
            selected.add((self.nodes[prev], 0))
        for frm in self.nodes:
            decisions.update((f"x[{frm},{to}]", int((frm, to) in selected)) for to in self.nodes if frm != to)
        return {"decisions": decisions, "objective_value": self.cost(routes), "problem_id": "P0122",
                "schema_version": "benchmark.template.v1",
                "instance_sha256": "aa841b529d20b3f8895f1fbaf659032419dbb3b6a8546454f227897cd1dd916d"}


def solve_algorithm(data, remaining):
    search = _RoutingSearch(data)
    reserve = 3.0

    def alive():
        return remaining() > reserve

    best = search.seed()
    best_cost = search.cost(best)
    for attempt in range(7):
        if not alive():
            break
        if attempt < 4:
            candidate = search.savings((1.4, 1.0, 2.3, 3.1)[attempt], .20 if attempt == 3 else 0.)
        else:
            candidate = search.sweep(attempt)
        if not candidate or len(candidate) > search.fleet:
            continue
        candidate = search.local(candidate, None, 45, alive)
        value = search.cost(candidate)
        if value < best_cost:
            best, best_cost = candidate, value
    current, current_cost = best, best_cost
    idle = 0
    iteration = 0
    while alive():
        if idle and idle % 140 == 0:
            current, current_cost = best, best_cost
        if iteration % 5 == 4:
            candidate, changed = search.patch_search(current, alive)
            if not changed:
                candidate = None
        else:
            mode = int(search.rng.choice(4, p=(.24, .37, .29, .10)))
            partial, changed, removed = search.ruin(current, mode)
            candidate, changed = search.repair(partial, changed, removed, iteration % 4)
        iteration += 1
        idle += 1
        if candidate is None:
            continue
        candidate = search.local(candidate, changed, 22, alive)
        value = search.cost(candidate)
        if value < best_cost - 1e-8:
            best, best_cost = candidate, value
            idle = 0
        temperature = .18 + .015 * min(idle, 210)
        if value < current_cost or (value < best_cost + 22. and search.rng.random() < math.exp(min(0., (current_cost - value) / temperature))):
            current, current_cost = candidate, value
    return search.answer(best)
