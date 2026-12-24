import os
import sys
import time

START = time.monotonic()
for variable in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import itertools
import json
import math
import warnings
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import Bounds, LinearConstraint, linprog, milp, OptimizeWarning
from scipy.spatial.distance import cdist

warnings.filterwarnings('ignore', message='Unrecognized options', category=OptimizeWarning)
warnings.filterwarnings('ignore', message='Unrecognized options', category=RuntimeWarning)


@lru_cache(None)
def layers(width, limit):
    output = [None]
    previous = {}
    for size in range(1, limit + 1):
        subsets = np.array(list(itertools.combinations(range(width), size)), dtype=np.intp)
        masks = (1 << subsets).sum(axis=1)
        lookup = {mask: index for index, mask in enumerate(masks.tolist())}
        steps = []
        if size > 1:
            for last in range(size):
                other = np.delete(subsets, last, axis=1)
                indices = np.array([previous[mask] for mask in (masks - (1 << subsets[:, last])).tolist()])
                steps.append((indices, other, subsets[:, last, None]))
        output.append((subsets, masks, steps))
        previous = lookup
    return output


class Solver:
    def __init__(self, instance, output, seconds):
        self.end = START + seconds - min(6, seconds / 8)
        self.output = Path(output)
        document = json.loads(Path(instance).read_text())
        with np.load(Path(instance).parent / document['data_file'], allow_pickle=False) as data:
            self.group = data['group'].astype(int)
            self.xy = data['xy']
            self.depot = data['depot']
            demand = data['demand']
        self.node_count = len(self.group)
        self.count = self.group.max() + 1
        self.cap = int(document['capacity'])
        self.fleet = int(document['vehicles'])
        self.weight = np.bincount(self.group, weights=demand).astype(int)
        self.members = [np.flatnonzero(self.group == index) for index in range(self.count)]
        self.center = np.array([self.xy[member].mean(axis=0) for member in self.members])
        self.radial = np.linalg.norm(self.center - self.depot, axis=1)
        self.geom = cdist(self.center, self.center)
        self.theta = np.arctan2(*(self.center - self.depot)[:, ::-1].T)
        self.ports = np.full((self.count, 3), self.node_count, dtype=int)
        self.inner = np.full((self.count, 3, 3), np.inf)
        for index, member in enumerate(self.members):
            size = len(member)
            self.ports[index, :size] = member
            distances = cdist(self.xy[member], self.xy[member])
            for initial in range(size):
                for final in range(size):
                    if initial == final:
                        if size == 1:
                            self.inner[index, initial, final] = 0.
                        continue
                    middle = [idx for idx in range(size) if idx not in (initial, final)]
                    path = [initial, *middle, final]
                    self.inner[index, initial, final] = sum(distances[a, b] for a, b in zip(path, path[1:]))
        self.dist = cdist(np.vstack((self.xy, self.depot)), np.vstack((self.xy, self.depot)))
        terminal = self.dist[self.ports, self.node_count].copy()
        terminal[self.ports == self.node_count] = np.inf
        self.terminal = terminal
        self.first = (self.inner + terminal[:, :, None]).min(axis=1)
        trans = np.empty((self.count, self.count, 3, 3), dtype='f')
        near = np.empty((self.count, self.count), dtype='f')
        for index in range(self.count):
            distances = self.dist[self.ports[index, None, :, None], self.ports[:, None, :]].copy()
            distances[:, self.ports[index] == self.node_count, :] = np.inf
            distances = np.where(self.ports[:, None, :] == self.node_count, np.inf, distances)
            near[index] = distances.min(axis=(1, 2))
            trans[index] = (distances[..., :, :, None] + self.inner[:, None]).min(axis=-2)
        self.trans = trans
        self.near = near
        self.minimum = self.inner.min(axis=(1, 2))
        self.pool = {}
        self.reconstructed = {}
        self.best = None
        self.best_value = np.inf
        self.rng = np.random.default_rng(92563423)
        self.seen_bags = set()

    def left(self):
        return self.end - time.monotonic()

    def log(self, *items):
        print(f'[{time.monotonic()-START:7.2f}]', *items, flush=True)

    def subset_dp(self, bags, limit, score=None, top=100, require_root=False, threshold=np.inf, top_global=None):
        width = bags.shape[1]
        limit = min(width, limit)
        local_trans = self.trans[bags[:, :, None], bags[:, None, :]]
        finish = self.terminal[bags].astype('f')
        weights = self.weight[bags]
        values = self.first[bags].astype('f')[:, :, None, :]
        duals = score[bags] if score is not None else None
        route_sets, route_costs, route_scores, batch_ids = [], [], [], []
        for size, (subsets, masks, steps) in enumerate(layers(width, limit)[1:], start=1):
            if size > 1:
                updated = np.empty((len(bags), len(subsets), size, 3), dtype='f')
                for last, (indices, other, destination) in enumerate(steps):
                    origins = values[:, indices]
                    edges = local_trans[:, other, destination]
                    merged = edges[..., 0, :] + origins[..., 0, None]
                    np.minimum(merged, edges[..., 1, :] + origins[..., 1, None], out=merged)
                    np.minimum(merged, edges[..., 2, :] + origins[..., 2, None], out=merged)
                    updated[:, :, last] = merged.min(axis=2)
                values = updated
            if require_root:
                viable = np.flatnonzero(masks & 1)
            else:
                viable = np.arange(len(subsets))
            sub = subsets[viable]
            loads = weights[:, sub].sum(axis=-1)
            costs = (values[:, viable] + finish[:, sub]).min(axis=(2, 3))
            if top is None:
                row, col = np.nonzero(loads <= self.cap)
                matching = bags[row[:, None], sub[col]]
                chosen = costs[row, col]
                route_sets.extend(map(tuple, np.sort(matching, axis=1).tolist()))
                route_costs.extend(chosen.tolist())
                continue
            priority = np.where(loads <= self.cap, costs - duals[:, sub].sum(axis=-1), np.inf)
            if top < priority.shape[1]:
                index = np.argpartition(priority, top - 1, axis=1)[:, :top]
                row, col = np.nonzero(np.take_along_axis(priority, index, axis=1) < threshold)
                col = index[row, col]
            else:
                row, col = np.nonzero(priority < threshold)
            matching = bags[row[:, None], sub[col]]
            route_sets.extend(map(tuple, np.sort(matching, axis=1).tolist()))
            route_costs.extend(costs[row, col].tolist())
            if top_global is not None:
                batch_ids.extend(row.tolist())
                route_scores.extend(priority[row, col].tolist())
        if top_global is not None and route_scores:
            order = np.lexsort((route_scores, batch_ids))
            starts = np.r_[0, np.flatnonzero(np.diff(np.asarray(batch_ids)[order])) + 1]
            indices = order[np.arange(len(order)) - np.repeat(starts, np.diff(np.r_[starts, len(order)])) < top_global]
            return [route_sets[index] for index in indices], [route_costs[index] for index in indices]
        return route_sets, route_costs

    def route_exact(self, route):
        route = np.array(route, dtype=int)
        size = len(route)
        dp = np.full((1 << size, size, 3), np.inf)
        parent = np.full((1 << size, size, 3), -1, dtype=np.int32)
        internal = self.inner[route]
        ports = self.ports[route]
        first = self.first[route]
        finish = self.terminal[route]
        raw = self.dist[ports[:, None, :, None], ports[None, :, None, :]]
        transfer = (raw[..., None] + internal[None, :, None]).min(axis=-2)
        for index in range(size):
            dp[1 << index, index] = first[index]
        for mask in range(1, 1 << size):
            if mask & (mask-1) == 0:
                continue
            present = [i for i in range(size) if (mask >> i) & 1]
            for last in present:
                previous_mask = mask ^ (1 << last)
                expr = (dp[previous_mask, :, :, None] + transfer[:, last]).reshape(-1, 3)
                dp[mask, last] = expr.min(axis=0)
                parent[mask, last] = expr.argmin(axis=0)
        closed = dp[-1] + finish
        last, exit_port = np.unravel_index(closed.argmin(), closed.shape)
        total = float(closed[last, exit_port])
        order = []
        mask = (1 << size) - 1
        while mask:
            previous = int(parent[mask, last, exit_port])
            if previous == -1:
                entry_port = (finish[last] + internal[last, :, exit_port]).argmin()
            else:
                prev_group, prev_port = divmod(previous, 3)
                entry_port = (raw[prev_group, last, prev_port] + internal[last, :, exit_port]).argmin()
            order.append((int(route[last]), int(ports[last, entry_port]), int(ports[last, exit_port])))
            mask ^= 1 << last
            last, exit_port = divmod(previous, 3)
        return total, order[::-1]

    def export(self, routes, force=False):
        if len(routes) != self.fleet or sorted(itertools.chain.from_iterable(routes)) != list(range(self.count)):
            return False
        if any(sum(self.weight[list(route)]) > self.cap for route in routes):
            return False
        estimate = sum(self.pool.get(route, np.inf) for route in routes)
        if not force and estimate >= self.best_value - 0.001:
            return False
        initial = [-1] * self.count
        final = [-1] * self.count
        source = []
        target = []
        value = 0.
        for route in routes:
            if route not in self.reconstructed:
                self.reconstructed[route] = self.route_exact(route)
            cost, order = self.reconstructed[route]
            self.pool[route] = cost
            previous = self.node_count
            for group, entry, exit in order:
                initial[group], final[group] = entry, exit
                source.append(previous)
                target.append(entry)
                previous = exit
            source.append(previous)
            target.append(self.node_count)
            value += cost
        if value >= self.best_value - 1e-7:
            return False
        self.best = list(routes)
        self.best_value = value
        payload = {'objective': value, 'decisions': dict(source=source, target=target, entry=initial, exit=final)}
        temporary = self.output.with_name(self.output.name + '.tmp')
        temporary.write_text(json.dumps(payload, separators=(',', ':'), allow_nan=False) + '\n')
        os.replace(temporary, self.output)
        self.log('incumbent', round(value, 7), 'pool', len(self.pool))
        return True

    def add_routes(self, routes, costs):
        for route, cost in zip(routes, costs):
            if route not in self.pool:
                self.pool[route] = cost

    def sweep(self, order):
        max_size = min(12, self.count)
        size = len(order)
        loads = np.r_[0, np.cumsum(self.weight[order])]
        dp = self.first[order].astype('f')
        intervals = np.full((max_size + 1, size + 1), np.inf, dtype='f')
        intervals[1, 1:] = (dp + self.terminal[order]).min(axis=1)
        for length in range(2, max_size + 1):
            conversion = self.trans[order[length-2:-1], order[length-1:]]
            dp = (dp[:-1, :, None] + conversion).min(axis=-2)
            length_load = loads[length:] - loads[:-length]
            intervals[length, length:] = np.where(length_load <= self.cap,
                (dp + self.terminal[order[length-1:]]).min(axis=1), np.inf)
        cost = np.full(size + 1, np.inf, dtype='f')
        cost[0] = 0.
        parent = np.zeros((self.fleet + 1, size + 1), dtype='i1')
        for vehicle in range(1, self.fleet + 1):
            next_cost = np.full_like(cost, np.inf)
            for length in range(1, max_size+1):
                trial = cost[:-length] + intervals[length, length:]
                better = trial < next_cost[length:]
                next_cost[length:][better] = trial[better]
                parent[vehicle, length:][better] = length
            cost = next_cost
        if not np.isfinite(cost[-1]):
            return None
        end = size
        solution = []
        for vehicle in range(self.fleet, 0, -1):
            length = int(parent[vehicle, end])
            solution.append(tuple(sorted(order[end-length:end].tolist())))
            end -= length
        return solution

    def evaluate_sets(self, routes):
        by_size = defaultdict(list)
        for route in routes:
            if route not in self.pool:
                by_size[len(route)].append(route)
        for size, entries in by_size.items():
            if size > 8:
                for route in entries:
                    self.pool[route] = self.route_exact(route)[0]
                continue
            for offset in range(0, len(entries), 256):
                bags = np.asarray(entries[offset:offset+256])
                keys, costs = self.subset_dp(bags, size, score=np.zeros(self.count), top=1, threshold=np.inf)
                for route, cost in zip(keys, costs):
                    if len(route) == size:
                        self.pool[route] = cost

    def seed(self):
        single = [(index,) for index in range(self.count)]
        self.add_routes(single, (self.first + self.terminal).min(axis=1))
        azimuth = np.argsort(self.theta)
        first = self.sweep(azimuth)
        if first is None:
            partial = []
            loads = []
            for group in sorted(range(self.count), key=lambda index: -self.weight[index]):
                for slot, load in enumerate(loads):
                    if load + self.weight[group] <= self.cap:
                        partial[slot].append(group)
                        loads[slot] += self.weight[group]
                        break
                else:
                    partial.append([group])
                    loads.append(self.weight[group])
            if len(partial) > self.fleet:
                raise RuntimeError('Initial bin packing over fleet size')
            while len(partial) < self.fleet:
                largest = max(partial, key=len)
                partial.append([largest.pop()])
            first = [tuple(sorted(route)) for route in partial]
        self.evaluate_sets(first)
        self.export(first, force=True)
        for index in range(60):
            if self.left() < 12:
                break
            shift = self.rng.integers(0, self.count)
            if index < 8:
                order = azimuth
            else:
                center = self.depot + self.rng.normal(0, 2.0, 2)
                theta = np.arctan2(*(self.center - center)[:, ::-1].T)
                theta += self.rng.uniform(-0.055, 0.055, self.count)
                theta += self.rng.uniform(-0.018, 0.018) * self.radial
                order = np.argsort(theta)
            solution = self.sweep(np.roll(order, shift))
            if solution is not None:
                self.evaluate_sets(solution)
                self.export(solution)

    def generate(self, bags, dual, vehicle_dual=0., top=130, slack=6., limit=8, root=True, seconds=60):
        end = time.monotonic() + min(seconds, max(0, self.left() - 3))
        buckets = defaultdict(list)
        for bag in bags:
            bag = tuple(map(int, dict.fromkeys(bag)))
            if not bag:
                continue
            buckets[len(bag)].append(bag)
        before = len(self.pool)
        for width, rows in sorted(buckets.items()):
            batch_size = max(3, min(256, 32000 >> width))
            for pos in range(0, len(rows), batch_size):
                if time.monotonic() >= end:
                    break
                block = np.asarray(rows[pos:pos+batch_size])
                sets, costs = self.subset_dp(block, limit, score=dual, top=min(top, 150), require_root=root,
                    threshold=vehicle_dual+slack, top_global=top)
                self.add_routes(sets, costs)
        return len(self.pool)-before

    def beam_price(self, dual, beam=14, neighbors=24, slack=.75, variant=0, duration=30.):
        end = time.monotonic() + min(duration, self.left()-3)
        adjusted_dual = dual[:-1].astype('f')
        terminal = self.terminal.astype('f')
        max_length = min(12, self.cap//int(self.weight.min()))
        incoming_metric = self.geom - .65*np.abs(self.radial[:, None]-self.radial) + .3*self.near
        if variant % 3 == 1:
            incoming_metric = .4*self.geom + self.near
        elif variant % 3 == 2:
            incoming_metric *= self.rng.uniform(.68, 1.32, incoming_metric.shape)
        np.fill_diagonal(incoming_metric, np.inf)
        incoming = np.argsort(incoming_metric, axis=1)[:, :neighbors]
        edge = self.trans[incoming, np.arange(self.count)[:, None]]
        rows_by_weight = [(load, np.flatnonzero(self.weight == load)) for load in np.unique(self.weight)]
        depot_cost = self.first.astype('f') - adjusted_dual[:, None]
        path = np.full((self.cap+1, self.count, beam, max_length), self.count, dtype='u2')
        hash_value = self.rng.integers(0, np.iinfo(np.uint64).max, self.count, dtype='u8')
        hashes = np.zeros(path.shape[:3], dtype='u8')
        labels = np.full((*path.shape[:3], 3), np.inf, dtype='f')
        lengths = np.zeros(path.shape[:3], dtype='u1')
        found = {}
        min_weight = self.weight.min()
        for load in range(min_weight, self.cap+1):
            if time.monotonic() >= end:
                break
            for weight, indices in rows_by_weight:
                if weight > load:
                    break
                remaining = load-weight
                if remaining == 0:
                    labels[load, indices, 0] = depot_cost[indices]
                    lengths[load, indices, 0] = 1
                    hashes[load, indices, 0] = hash_value[indices]
                    path[load, indices, 0, 0] = indices
                elif remaining >= min_weight:
                    previous = incoming[indices]
                    paths = path[remaining, previous]
                    old_costs = labels[remaining, previous]
                    old_lengths = lengths[remaining, previous]
                    edges = edge[indices]
                    ext = edges[:, :, None, 0, :] + old_costs[..., 0, None]
                    np.minimum(ext, edges[:, :, None, 1, :] + old_costs[..., 1, None], out=ext)
                    np.minimum(ext, edges[:, :, None, 2, :] + old_costs[..., 2, None], out=ext)
                    ext -= adjusted_dual[indices, None, None, None]
                    feasible = ((paths[..., :min(max_length, remaining//min_weight)] != indices[:, None, None, None]).all(axis=-1)
                              & (old_lengths < max_length))
                    ext[~feasible] = np.inf
                    closed = (ext + terminal[indices, None, None, :]).min(axis=-1).reshape(len(indices), -1)
                    n_options = min(beam * 3, closed.shape[1])
                    shortlist = np.argpartition(closed, n_options-1, axis=1)[:, :n_options]
                    if variant:
                        port_values = ext.reshape(len(indices), -1, 3)
                        n_port = max(4, beam//2)
                        for port in range(3):
                            best_at_port = np.argpartition(port_values[:, :, port], n_port-1, axis=1)[:, :n_port]
                            shortlist = np.concatenate((shortlist, best_at_port), axis=1)
                    local_rows = np.arange(len(indices))[:, None]
                    rank = closed[local_rows, shortlist]
                    if variant:
                        best_port = np.min(ext, axis=(1, 2))
                        delta = ext.reshape(len(indices), -1, 3)[local_rows, shortlist].copy()
                        delta -= np.where(np.isfinite(best_port), best_port, 0.)[:, None, :]
                        advantage = delta.min(axis=2)
                        rank -= np.where(np.isfinite(advantage), np.maximum(2.0-advantage, 0.)*.65, 0.)
                    hsh = hashes[remaining, previous].reshape(len(indices), -1)[local_rows, shortlist]
                    order = np.lexsort((rank, hsh), axis=1)
                    ordered_hash = hsh[local_rows, order]
                    sorted_rank = rank[local_rows, order]
                    sorted_rank[:, 1:][ordered_hash[:, 1:] == ordered_hash[:, :-1]] = np.inf
                    chosen = np.argsort(sorted_rank, axis=1)[:, :beam]
                    final_slots = shortlist[local_rows, order[local_rows, chosen]]
                    col, depth = np.divmod(final_slots, beam)
                    vertex = previous[local_rows, col]
                    chosen_lengths = lengths[remaining, vertex, depth]
                    valid = np.isfinite(sorted_rank[local_rows, chosen])
                    chosen_paths = path[remaining, vertex, depth]
                    chosen_paths[local_rows, np.arange(beam)[None, :], np.minimum(chosen_lengths, max_length-1)] = indices[:, None]
                    chosen_paths[~valid] = self.count
                    path[load, indices] = chosen_paths
                    labels[load, indices] = np.where(valid[..., None], ext[local_rows, col, depth], np.inf)
                    hashes[load, indices] = np.where(valid, hashes[remaining, vertex, depth] ^ hash_value[indices, None], 0)
                    lengths[load, indices] = np.where(valid, chosen_lengths + 1, 0)
            closed_all = (labels[load] + terminal[:, None]).min(axis=2) - dual[-1]
            row, col = np.nonzero(closed_all < slack)
            for ordered, rc in zip(path[load, row, col].tolist(), closed_all[row, col].tolist()):
                key = tuple(sorted(vertex for vertex in ordered if vertex < self.count))
                if key not in self.pool:
                    found[key] = min(found.get(key, np.inf), rc)
        total_new = len(found)
        if total_new > 50000:
            candidates = sorted(found, key=found.get)[:50000]
        else:
            candidates = list(found)
        self.evaluate_sets(candidates)
        self.log('label pricing', beam, neighbors, len(candidates), 'of', total_new)
        return len(candidates)

    def geometry_bags(self, kind, width):
        radial_diff = np.abs(self.radial[:, None] - self.radial)
        if kind == 0:
            metric = self.geom.copy()
        elif kind == 1:
            metric = self.geom - .62*radial_diff + .25*self.near
        elif kind == 2:
            metric = 0.24*self.geom + self.near
        elif kind == 3:
            metric = self.geom + .65*radial_diff
        else:
            metric = self.geom - self.rng.uniform(.0, .65)*radial_diff + .3*self.near
            metric *= self.rng.uniform(.70, 1.30, metric.shape)
        np.fill_diagonal(metric, -1e6)
        ids = np.argsort(metric, axis=1)[:, :width]
        order = self.rng.permutation(self.count)
        return ids[order]

    def matrix(self, routes, count=None, labels=None):
        if count is None:
            count = self.count
        sizes = np.fromiter(map(len, routes), dtype=np.int32, count=len(routes))
        indptr = np.r_[0, np.cumsum(sizes+1, dtype=np.int32)].astype('i')
        indices = np.empty(indptr[-1], dtype='i')
        mask = np.ones(indptr[-1], dtype=bool)
        mask[indptr[1:]-1] = False
        groups = np.fromiter(itertools.chain.from_iterable(routes), dtype=np.int32, count=int(sizes.sum()))
        indices[mask] = groups if labels is None else labels[groups]
        indices[~mask] = count
        matrix = sparse.csc_matrix((np.ones(indptr[-1]), indices, indptr), shape=(count+1, len(routes)))
        costs = np.fromiter((self.pool[route] for route in routes), dtype=float, count=len(routes))
        return matrix, costs

    def lp(self, limit=35):
        routes = list(self.pool)
        matrix, costs = self.matrix(routes)
        rhs = np.ones(self.count+1)
        rhs[-1] = self.fleet
        deadline = time.monotonic() + min(limit, self.left()-3.)
        count = len(routes)
        if not hasattr(self, 'lp_dual'):
            active = np.ones(count, dtype=bool)
        else:
            reduced = costs - matrix.T@self.lp_dual
            active = (reduced < (2.0 if count < 145000 else 0.85))
            active[np.array(self.lp_support, dtype='i')] = True
        result = None
        for iteration in range(4):
            seconds = deadline-time.monotonic()
            if seconds < .15:
                break
            selected = np.flatnonzero(active)
            current = linprog(costs[selected], A_eq=matrix[:, selected], b_eq=rhs, method='highs-ipm', options={
                'time_limit': max(.1, seconds), 'threads': 1,
            })
            if current.x is None or current.eqlin.marginals is None:
                self.log('LP unfinished:', current.message)
                break
            result = current, selected
            dual = current.eqlin.marginals
            reduced = costs - matrix.T@dual
            additions = ~active & (reduced < -.001)
            if not additions.any():
                break
            active |= (~active & (reduced < .07))
        if result is None:
            return None
        result, selected = result
        dual = result.eqlin.marginals
        self.lp_dual = dual
        self.lp_support = selected[result.x > 1e-7]
        values = np.zeros(count)
        values[selected] = result.x
        reduced = costs-matrix.T@dual
        self.log('restricted LP', round(result.fun, 4), 'columns', count, 'active',len(selected),'support',len(self.lp_support))
        if np.max(np.abs(result.x - np.round(result.x))) < 1e-6:
            self.export([routes[index] for index in np.flatnonzero(values > .5)])
        return dual, routes, matrix, costs, reduced, values

    def solve_highs(self, routes, limit, focus=False):
        from scipy.optimize._highspy import _core as hs
        matrix, costs = self.matrix(routes)
        num_cols = len(routes)
        rhs = np.ones(self.count+1)
        rhs[-1] = self.fleet
        model = hs._Highs()
        model.setOptionValue('output_flag', False)
        model.setOptionValue('threads', 1)
        model.setOptionValue('time_limit', max(.1, min(limit, self.left()-2)))
        model.setOptionValue('mip_rel_gap', .000005)
        model.setOptionValue('mip_heuristic_effort', .24 if focus else .10)
        zeros = np.zeros(num_cols)
        ones = np.ones(num_cols)
        model.passModel(num_cols, self.count+1, matrix.nnz, 1, 1, 0., costs, zeros, ones, rhs, rhs,
            matrix.indptr, matrix.indices, matrix.data, np.ones(num_cols, dtype='i'))
        best_set = set(self.best)
        incumbent = np.array([index for index, route in enumerate(routes) if route in best_set], dtype='i')
        if len(incumbent) == self.fleet:
            start = np.zeros(num_cols)
            start[incumbent] = 1.
            model.setSolution(num_cols, np.arange(num_cols, dtype='i'), start)
        model.run()
        info = model.getInfo()
        solution = model.getSolution()
        if solution.value_valid:
            picked = [routes[index] for index in np.flatnonzero(np.asarray(solution.col_value) > .5)]
            self.export(picked)
        self.log('global MIP', len(routes), round(info.objective_function_value, 3), 'bound', round(info.mip_dual_bound, 3))

    def core(self, snapshot, per_group=22, randomness=0.):
        dual, routes, matrix, costs, reduced, values = snapshot
        priority = reduced.copy()
        if randomness:
            priority -= self.rng.exponential(randomness, len(routes))
        order = np.argsort(priority)
        transposed = matrix[:-1, order].tocsr()
        counts = np.diff(transposed.indptr)
        starts = np.repeat(transposed.indptr[:-1], counts)
        core = set(self.best)
        options = order[transposed.indices[np.arange(len(starts)) < starts + per_group]]
        core.update(routes[index] for index in options)
        core.update(routes[index] for index in np.flatnonzero(values > 1e-7))
        return sorted(core)

    def import_gurobi(self):
        try:
            import gurobipy as grb
            self.grb = grb
            self.env = grb.Env(empty=True)
            self.env.setParam('OutputFlag', 0)
            self.env.setParam('Threads', 1)
            self.env.start()
        except Exception as exc:
            self.log('Gurobi unavailable:', exc)
            self.grb = None

    def local_model(self, routes, current, region, seconds, dual=None, noise=0.):
        if len(routes) <= len(current):
            return current
        grb = self.grb
        labels = np.zeros(self.count, dtype='i')
        labels[region] = np.arange(len(region))
        matrix, costs = self.matrix(routes, len(region), labels)
        rhs = np.ones(len(region)+1)
        rhs[-1] = len(current)
        if dual is not None:
            costs -= matrix.T@np.r_[dual[region],dual[-1]]
        if noise:
            costs += self.rng.normal(0,noise,len(costs))
        if grb is not None:
            try:
                with grb.Model(env=self.env) as model:
                    model.Params.TimeLimit = seconds
                    model.Params.MIPGap = 1e-6
                    model.Params.Seed = int(self.rng.integers(10000))
                    x = model.addMVar(len(routes), vtype=grb.GRB.BINARY, obj=costs)
                    starts = set(current)
                    x.Start = np.array([float(route in starts) for route in routes])
                    model.addMConstr(matrix, x, '=', rhs)
                    model.optimize()
                    if model.SolCount:
                        return [routes[index] for index in np.flatnonzero(x.X > .5)]
            except grb.GurobiError as exc:
                self.log('Switching local MIP to HiGHS:', exc)
                self.grb = None
        result = milp(costs, integrality=np.ones(len(routes)), bounds=Bounds(0, 1),
                      constraints=LinearConstraint(matrix, rhs, rhs), options={'time_limit':seconds, 'threads':1})
        if result.x is not None:
            return [routes[index] for index in np.flatnonzero(result.x > .5)]
        return current

    def local_round(self, snapshot, duration, mode=0, regional_size=23):
        dual, routes, matrix, costs, reduced, values = snapshot
        target = time.monotonic() + min(duration, max(0, self.left()-3))
        if time.monotonic() >= target:
            return
        index_by_group = matrix[:-1].tocsr()
        priority = (reduced - .10*(values > 1e-5))
        sizes = np.diff(matrix.indptr)-1
        groups = [index_by_group.indices[index_by_group.indptr[group]:index_by_group.indptr[group+1]] for group in range(self.count)]
        current = list(self.best)
        sequence = self.rng.permutation(self.count)
        gain = 0.
        iterations = 0
        for seed in sequence:
            left = target - time.monotonic()
            if left < .45:
                break
            centers = np.array([self.center[list(route)].mean(axis=0) for route in current])
            if mode % 5 == 1:
                direction = self.center[seed] - self.depot
                direction /= max(1e-6, np.linalg.norm(direction))
                diff = centers - self.center[seed]
                distance = np.linalg.norm(diff, axis=1) - .55*np.abs(diff@direction)
            elif mode % 5 == 2:
                direction = self.rng.normal(size=2)
                direction /= np.linalg.norm(direction)
                diff = centers - self.center[seed]
                distance = np.linalg.norm(diff, axis=1) - .65*np.abs(diff@direction)
            else:
                distance = np.linalg.norm(centers - self.center[seed], axis=1)
            if mode >= 3:
                distance *= self.rng.uniform(.68, 1.32, len(current))
            region_size = int(regional_size*self.rng.uniform(.76, 1.25))
            indices = np.argsort(distance)[:region_size]
            subset = [current[index] for index in indices]
            region = np.array(list(itertools.chain.from_iterable(subset)), dtype=int)
            column_indices, hits = np.unique(np.concatenate([groups[group] for group in region]), return_counts=True)
            options = column_indices[hits == sizes[column_indices]]
            if len(options) > 2000-len(subset):
                priority_sub = priority[options].copy()
                if mode >= 3:
                    priority_sub -= self.rng.exponential(.17, len(options))
                options = options[np.argpartition(priority_sub, 1999-len(subset))[:2000-len(subset)]]
            options = set(routes[index] for index in options)
            options.update(subset)
            before = sum(self.pool[route] for route in subset)
            solution = self.local_model(sorted(options), subset, region, min(left-.12, 1.2 if mode < 3 else 2.1), dual=dual)
            after = sum(self.pool[route] for route in solution)
            if after < before - 1e-4 and len(solution) == len(subset):
                if sorted(itertools.chain.from_iterable(solution)) != sorted(region.tolist()):
                    continue
                for index, route in zip(indices, solution):
                    current[index] = route
                gain += before-after
                if gain > 3.0 or self.best_value - sum(self.pool[route] for route in current) > .6:
                    self.export(current)
            iterations += 1
        self.export(current)
        self.log('regional search', iterations, 'moves gain', round(gain, 4))

    def graph_round(self, snapshot, duration, intensity=20, diversify=False):
        dual, routes, matrix, costs, reduced, values = snapshot
        end = time.monotonic() + min(duration, self.left()-3)
        current = list(self.best)
        rowmat = matrix[:-1].tocsr()
        by_group = [rowmat.indices[rowmat.indptr[i]:rowmat.indptr[i+1]] for i in range(self.count)]
        sizes = np.diff(matrix.indptr)-1
        good_columns = np.flatnonzero((reduced < .42) | (values > 1e-6))
        coeff = np.exp(-np.maximum(0., reduced[good_columns])*3.) * (.18+values[good_columns]*4.)
        right = max(len(routes[index]) for index in good_columns) if len(good_columns) else 0
        block_routes = np.full((len(good_columns),right), self.count, dtype='i')
        for index,col in enumerate(good_columns):
            block_routes[index, :sizes[col]] = routes[col]
        global_priority = reduced - .55*np.sqrt(np.maximum(0,values))
        visit = np.zeros(len(current))
        initial_obj = sum(self.pool[route] for route in current)
        improvements = 0
        counter = 0
        working_objective = initial_obj
        owner = np.zeros(self.count+1,dtype='i')
        while time.monotonic() < end-.3:
            counter += 1
            for index,route in enumerate(current):
                owner[list(route)] = index
            owner[-1] = len(current)
            columns_to_routes = owner[block_routes]
            graph = np.zeros((len(current)+1,len(current)+1))
            for position in range(right):
                for second in range(position):
                    row, col = columns_to_routes[:,position],columns_to_routes[:,second]
                    result = np.bincount(row*(len(current)+1)+col, weights=coeff, minlength=(len(current)+1)**2)
                    graph += result.reshape(graph.shape)
            graph = graph[:-1,:-1] + graph[:-1,:-1].T
            np.fill_diagonal(graph, 0.)
            centers = np.array([self.center[list(route)].mean(axis=0) for route in current])
            dist = cdist(centers,centers)
            geographic = np.exp(-dist*.33)
            loss = np.array([self.pool[route]-dual[list(route)].sum()-dual[-1] for route in current])
            high_cost = np.maximum(loss, 0.)
            bias = np.log1p(high_cost*5) + self.rng.gumbel(0,.5,len(current)) - visit*.35
            seed = bias.argmax()
            visit[seed] += 1
            quantity = int(intensity*self.rng.uniform(.65, 1.30))
            affinity = (graph + (0.15+1.0*self.rng.random()) * geographic) * self.rng.uniform(.8,1.2,graph.shape)
            pick = [int(seed)]
            weights = affinity[seed].copy()
            for _ in range(min(quantity, len(current))-1):
                grow = weights * (geographic[seed]**(.16+.4*self.rng.random()))
                if counter % 4 == 2:
                    grow *= 1+.21*np.log1p(high_cost)
                grow[pick] = -1.
                best_id = grow.argmax()
                pick.append(int(best_id))
                weights += affinity[best_id]
            restricted = [current[index] for index in pick]
            region = np.array(list(itertools.chain.from_iterable(restricted)),dtype='i')
            indices,hits = np.unique(np.concatenate([by_group[group] for group in region]),return_counts=True)
            options = indices[hits==sizes[indices]]
            if len(options)>2000-len(pick):
                n = 2000-len(pick)
                ranks = global_priority[options].copy()
                if counter%3:
                    ranks -= self.rng.exponential(.12+.03*(counter%7), len(options))
                ranks /= .55 + .10*sizes[options]
                options = options[np.argpartition(ranks,n-1)[:n]]
            columns = sorted(set(routes[index] for index in options) | set(restricted))
            if len(columns)==len(pick):
                continue
            noise = 0.
            if diversify and counter%4==0:
                noise = self.rng.uniform(.08,.31)
            solution = self.local_model(columns, restricted, region, max(.1,min(end-time.monotonic()-.1,.7+1.4*self.rng.random())), dual=dual, noise=noise)
            if len(solution)!=len(restricted) or sorted(itertools.chain.from_iterable(solution))!=sorted(region.tolist()):
                continue
            delta = sum(self.pool[route] for route in solution) - sum(self.pool[route] for route in restricted)
            if delta < -.0005 or (noise>0 and delta<.55 and working_objective < self.best_value+2.5):
                working_objective += delta
                for index,route in zip(pick,solution):
                    current[index]=route
                if working_objective < self.best_value-.001:
                    self.export(current)
                    improvements += 1
        self.export(current)
        self.log('affinity search', counter,'moves', improvements,'record gain',round(initial_obj-self.best_value,5))

    def decompose(self, snapshot, duration, mode=0, target_size=9, reset=False):
        dual, routes, matrix, costs, reduced, values = snapshot
        end = time.monotonic() + min(duration, max(0., self.left()-3))
        current = list(self.best)
        row_matrix = matrix[:-1].tocsr()
        by_group = [row_matrix.indices[row_matrix.indptr[i]:row_matrix.indptr[i+1]] for i in range(self.count)]
        sizes = np.diff(matrix.indptr)-1
        centers = self.center if reset else np.array([self.center[list(route)].mean(axis=0) for route in current])
        angle = self.rng.uniform(0, math.pi)
        rotation = np.array([[math.cos(angle), math.sin(angle)], [-math.sin(angle), math.cos(angle)]])
        coords = (centers - self.depot) @ rotation
        if mode % 4 == 1:
            radii = np.linalg.norm(coords, axis=1)
            angles = np.arctan2(coords[:, 1], coords[:, 0])
            coords = np.column_stack((radii, angles * 11))
        elif mode % 4 == 2:
            coords *= [1.8, .75]
        coords += self.rng.normal(0, .4, coords.shape)
        def divide(nodes):
            if len(nodes) <= max(3, target_size):
                return [nodes]
            spread = np.ptp(coords[nodes], axis=0) * self.rng.uniform(.8, 1.25, 2)
            axis = spread.argmax()
            ordered = nodes[np.argsort(coords[nodes, axis])]
            split = int(len(nodes)*self.rng.uniform(.42, .58))
            return divide(ordered[:split]) + divide(ordered[split:])
        blocks = divide(np.arange(len(centers)))
        self.rng.shuffle(blocks)
        table = {0:(0., [])}
        ntested = 0
        for block in blocks:
            if reset:
                assigned = []
                loads = []
                for index in block[np.argsort(-self.weight[block])]:
                    available = [pos for pos, load in enumerate(loads) if load + self.weight[index] <= self.cap]
                    if not available:
                        assigned.append([int(index)])
                        loads.append(self.weight[index])
                    else:
                        pos = max(available, key=lambda group: loads[group])
                        assigned[pos].append(int(index))
                        loads[pos] += self.weight[index]
                start = [tuple(sorted(groups)) for groups in assigned]
                self.evaluate_sets(start)
            else:
                start = [current[index] for index in block]
            count = len(start)
            region = np.array(list(itertools.chain.from_iterable(start)), dtype=int)
            exact = {count:(sum(self.pool[route] for route in start), start)}
            left = end - time.monotonic()
            if left > .7 and len(region) > 1:
                ntested += 1
                indices, hits = np.unique(np.concatenate([by_group[index] for index in region]), return_counts=True)
                options = indices[hits == sizes[indices]]
                if len(options) >= 2000-count-len(region):
                    rank = reduced[options] - 1.5*(values[options] > 1e-7)
                    if mode >= 2:
                        rank -= self.rng.exponential(.12, len(rank))
                    slots = 2000 - count - len(region)
                    options = options[np.argpartition(rank, slots-1)[:slots]]
                columns = sorted(set(routes[index] for index in options) | set(start) | {(int(index),) for index in region})
                labels = np.zeros(self.count, dtype=int)
                labels[region] = np.arange(len(region))
                covering, original = self.matrix(columns, len(region), labels)
                relative = original - (covering.T@np.r_[dual[region],dual[-1]])
                minimum = (self.weight[region].sum()+self.cap-1)//self.cap
                maximum = len(region)
                if self.grb is not None:
                    grb = self.grb
                    with grb.Model(env=self.env) as model:
                        x = model.addMVar(len(columns), vtype=grb.GRB.BINARY, obj=relative)
                        model.addMConstr(covering[:-1], x, '=', np.ones(len(region)))
                        fleet = model.addConstr(x.sum() == count)
                        starts = set(start)
                        x.Start = np.array([float(route in starts) for route in columns])
                        model.Params.MIPGap = .0003
                        model.Params.Seed = int(self.rng.integers(100000))
                        slot = max(.14, min(1.75, left / (len(blocks)-ntested+1) / 3.2))
                        desired = count
                        if reset:
                            fleet.RHS = maximum
                            fleet.Sense = '<'
                            model.Params.TimeLimit = slot
                            model.optimize()
                            if model.SolCount:
                                picked = np.flatnonzero(x.X > .5)
                                desired = len(picked)
                                exact[desired] = original[picked].sum(), [columns[index] for index in picked]
                            fleet.Sense = '='
                        test = [] if reset and model.SolCount else [desired]
                        for delta in range(1, 5 if mode == 0 and not reset else 3):
                            if desired - delta >= minimum:
                                test.append(desired-delta)
                            if desired + delta <= maximum:
                                test.append(desired+delta)
                        for demand in test:
                            left = end - time.monotonic()
                            if left < .15:
                                break
                            fleet.RHS = demand
                            model.Params.TimeLimit = min(left-.10, slot*(1.25 if demand == count else 1.))
                            model.optimize()
                            if model.SolCount:
                                picked = np.flatnonzero(x.X > .5)
                                value = original[picked].sum()
                                if len(picked)==demand and value < exact.get(demand,(np.inf,None))[0]-1e-7:
                                    exact[demand] = value, [columns[index] for index in picked]
            combined = {}
            for old_count, (old_cost, old_list) in table.items():
                for size, (val, new_routes) in exact.items():
                    total = old_count + size
                    cost = old_cost + val
                    if cost < combined.get(total, (np.inf, None))[0]:
                        combined[total] = cost, old_list+new_routes
            table = combined
        if self.fleet in table:
            score, decision = table[self.fleet]
            self.export(decision)
        else:
            score = np.inf
        self.log('spatial reset' if reset else 'fleet redistribution', ntested, 'regions of', len(blocks), 'best', round(score, 5))

    def exact_pair(self, bags):
        width = bags.shape[1]
        local_trans = self.trans[bags[:, :, None], bags[:, None, :]]
        finish = self.terminal[bags].astype('f')
        demands = self.weight[bags]
        values = self.first[bags].astype('f')[:, :, None, :]
        full = (1 << width) - 1
        cost = np.full((len(bags), full+1), np.inf, dtype='f')
        upper = min(width-1, max(1, self.cap // int(demands.min())))
        minimum_load = demands.sum(axis=1) - self.cap
        for size, (subsets, masks, steps) in enumerate(layers(width, upper)[1:], start=1):
            if size > 1:
                updated = np.empty((len(bags), len(subsets), size, 3), dtype='f')
                for last, (indices, other, destination) in enumerate(steps):
                    origins = values[:, indices]
                    edges = local_trans[:, other, destination]
                    merged = edges[..., 0, :] + origins[..., 0, None]
                    np.minimum(merged, edges[..., 1, :] + origins[..., 1, None], out=merged)
                    np.minimum(merged, edges[..., 2, :] + origins[..., 2, None], out=merged)
                    updated[:, :, last] = merged.min(axis=2)
                values = updated
            weights = demands[:, subsets].sum(axis=-1)
            closed = (values + finish[:, subsets]).min(axis=(2, 3))
            cost[:, masks] = np.where((weights <= self.cap) & (weights >= minimum_load[:, None]), closed, np.inf)
        half = 1 << (width-1)
        paired = cost[:, :half] + cost[:, full:half-1:-1]
        selected = paired.argmin(axis=1)
        return selected, cost[np.arange(len(bags)), selected], cost[np.arange(len(bags)), full-selected]

    def pair_round(self, duration, neighbors=14, passes=4, mild=False):
        deadline = time.monotonic() + max(0, min(self.left()-3., duration))
        routes = list(self.best)
        total_gain = 0.
        for iteration in range(passes):
            if time.monotonic() > deadline:
                break
            centers = np.array([self.center[list(route)].mean(axis=0) for route in routes])
            metric = cdist(centers, centers)
            if iteration % 2:
                rr = np.linalg.norm(centers-self.depot, axis=1)
                metric -= .62*np.abs(rr[:, None]-rr)
                metric *= self.rng.uniform(.8, 1.2, metric.shape)
            near = np.argsort(metric, axis=1)[:, 1:neighbors+1]
            pairs = set()
            buckets = defaultdict(list)
            for i, adjacent in enumerate(near):
                for j in adjacent:
                    if i < j:
                        pair = int(i), int(j)
                    else:
                        pair = int(j), int(i)
                    if pair in pairs:
                        continue
                    pairs.add(pair)
                    a,b = pair
                    sz = len(routes[a])+len(routes[b])
                    if sz <= 13 and sz > 2:
                        buckets[sz].append(pair)
            improvements = []
            for width, pairs in sorted(buckets.items()):
                if time.monotonic() > deadline:
                    break
                batch_size = max(4, min(256, 36000 >> width))
                self.rng.shuffle(pairs)
                for pos in range(0, len(pairs), batch_size):
                    if time.monotonic() > deadline:
                        break
                    block = pairs[pos:pos+batch_size]
                    bags = np.array([routes[a]+routes[b] for a,b in block])
                    old = np.array([self.pool[routes[a]]+self.pool[routes[b]] for a,b in block])
                    mask, cost_a, cost_b = self.exact_pair(bags)
                    gain = old - cost_a - cost_b
                    for index in np.flatnonzero(gain > .0001):
                        arr = bags[index]
                        matching = (mask[index] & (1 << np.arange(len(arr)))) != 0
                        key_a = tuple(sorted(arr[matching].tolist()))
                        key_b = tuple(sorted(arr[~matching].tolist()))
                        self.add_routes([key_a,key_b], [float(cost_a[index]),float(cost_b[index])])
                        improvements.append((float(gain[index]), *block[index], key_a,key_b))
            occupied = set()
            for gain, a, b, route_a, route_b in sorted(improvements, reverse=True):
                if a in occupied or b in occupied:
                    continue
                occupied.update((a,b))
                routes[a], routes[b] = route_a, route_b
                total_gain += gain
            if not occupied and (mild or iteration % 2):
                break
        self.export(routes)
        self.log('exact exchanges', 'gain', round(total_gain, 5))

    def relocate_bags(self, width, maximum=430, spread=1.):
        routes = list(self.best)
        centers = np.array([self.center[list(route)].mean(axis=0) for route in routes])
        distances = cdist(centers, centers)
        near = np.argsort(distances, axis=1)[:, 1:15]
        bags = []
        order = self.rng.permutation(len(routes))
        for index in itertools.islice(itertools.cycle(order), maximum*20):
            if len(bags) >= maximum:
                break
            row = near[index]
            second = row[min(len(row)-1, int(self.rng.exponential(spread)))]
            bag = list(routes[index] + routes[second])
            if len(bag) > width:
                bag = bag[:width]
            center = self.center[bag].mean(axis=0)
            metric = ((self.center-center)**2).sum(axis=1) + .26*(self.geom[bag].min(axis=0)**2)
            metric[bag] = np.inf
            metric *= self.rng.uniform(.88, 1.12, len(metric))
            extra = np.argsort(metric)[:width-len(bag)]
            bag.extend(extra.tolist())
            key = tuple(sorted(bag))
            if key in self.seen_bags:
                continue
            self.seen_bags.add(key)
            bags.append(bag)
        return bags

    def run(self):
        self.seed()
        if self.left() < 7:
            return
        self.import_gurobi()
        estimate = self.minimum + self.weight/self.cap*(2*self.radial+1.8) + 1.7
        raw = self.generate(self.geometry_bags(0, 11), estimate, top=95, slack=100, seconds=min(15,self.left()/3))
        self.log('initial geographical columns', raw)
        snapshot = self.lp()
        if snapshot is None:
            return
        for iteration in range(4):
            if self.left() < 15:
                break
            self.beam_price(snapshot[0], beam=14+iteration*5, neighbors=24+iteration*5,
                            slack=[2.,1.1,.8,.65][iteration], variant=iteration+1)
            revised = self.lp()
            if revised is not None:
                snapshot = revised
            if iteration in (0,2):
                if iteration == 0 and self.grb is not None:
                    self.decompose(snapshot, min(32,self.left()/2), mode=0, target_size=42, reset=True)
                else:
                    self.decompose(snapshot, min(32, self.left()/3), mode=iteration, target_size=11+iteration)
                self.pair_round(min(8, self.left()/6), neighbors=12, passes=4)
                self.graph_round(snapshot, min(22,self.left()/4), intensity=18+2*iteration)
        iteration = 0
        while self.left() > 10:
            iteration += 1
            dual = snapshot[0]
            if iteration % 4 == 1:
                self.beam_price(dual, beam=28+(iteration%5)*10, neighbors=33+4*(iteration%6),
                                slack=min(1.4, .65+.05*iteration), variant=iteration+1, duration=35)
                new = 1
            else:
                width = 12+(iteration%3)
                bags = self.relocate_bags(width, maximum=350, spread=1+0.25*iteration)
                new = self.generate(bags, dual[:-1], dual[-1], top=115, slack=1.3, root=False, seconds=min(self.left()/4, 23))
                self.log('regional pricing', iteration, new)
            if new:
                current = self.lp()
                if current is not None:
                    snapshot = current
            if iteration % 4 == 3 and self.left() > 18:
                per_group = [12,22,35,50][(iteration//4)%4]
                self.solve_highs(self.core(snapshot, per_group=per_group, randomness=.045 if iteration>3 else 0.),
                                 min(self.left()/5, 23+iteration*2), focus=True)
            if iteration % 3 != 0:
                self.decompose(snapshot, min(32,self.left()/3), mode=iteration%4, target_size=9+(iteration%5)*2)
            if iteration%4 in (1,3):
                self.pair_round(min(8, self.left()/6), neighbors=12+iteration%6, passes=3, mild=True)
            if iteration%3:
                self.graph_round(snapshot, min(28, self.left()-2), intensity=13+(iteration%5)*5, diversify=iteration>4)
            else:
                self.local_round(snapshot, min(28, self.left()-2), mode=iteration+2, regional_size=12+3*(iteration%7))


def main():
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    task = Solver(sys.argv[1], sys.argv[2], seconds)
    task.run()


if __name__ == '__main__':
    main()
