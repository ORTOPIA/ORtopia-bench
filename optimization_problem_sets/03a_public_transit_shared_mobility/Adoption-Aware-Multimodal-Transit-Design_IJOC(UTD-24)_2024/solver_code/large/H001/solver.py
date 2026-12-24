import base64
import io
import itertools
import json
import os
import sys
import time

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'

import numpy as np


class Data:
    def __init__(self, instance_path):
        with open(instance_path, encoding='utf-8') as file:
            info = json.load(file)
        with np.load(os.path.join(os.path.dirname(instance_path), info['data_file']),
                     allow_pickle=False) as file:
            self.origin = file['edge_from']
            self.end = file['edge_to']
            self.opening = file['opening']
            self.fixed = file['fixed']
            self.pe = file['path_edges']
            trip = file['trip']
            paths = file['path']
            cost = file['route_cost']
            accepted = file['accepted']
            self.direct = file['direct']
            self.latent = file['latent']
            self.passengers = file['passengers']
        self.fare = info['fare']
        self.hubs = info['hubs']
        self.edges = len(self.origin)
        self.paths = len(self.pe)
        self.trips = len(self.direct)
        self.allowed = np.ones(self.edges, dtype=bool)
        self.allowed[self.fixed] = False
        self.order = order = np.lexsort((cost, trip)).astype(np.int32)
        self.route = cost[order]
        self.accepted = accepted[order]
        self.tp = np.r_[trip[order], -1].astype(np.int32)
        self.pi = np.r_[paths[order], self.paths].astype(np.int32)
        self.sentinel = len(order)
        self.indices = np.arange(len(order), dtype=np.int32)
        self.start = np.searchsorted(self.tp[:-1], np.arange(self.trips))
        self.basevalue = self.direct * self.passengers * ~self.latent
        row_latent = self.latent[self.tp[:-1]]
        self.value = np.r_[self.passengers[self.tp[:-1]] * np.where(
            row_latent, np.where(self.accepted, self.route - self.fare, 0.), self.route), 0.]
        self.by_edge = [np.nonzero(self.pe == edge)[0].astype(np.int32)
                        for edge in range(self.edges)]
        self.pe_short = (self.pe != self.edges).sum(axis=1)
        self.path_order = np.argsort(self.pi[:-1], kind='stable').astype(np.int32)
        self.path_count = np.bincount(self.pi[:-1], minlength=self.paths).astype(np.int32)
        self.path_start = np.r_[0, self.path_count.cumsum(dtype=np.int32)]
        self.lookup = np.full((self.hubs, self.hubs), self.edges, dtype=np.int32)
        self.lookup[self.origin, self.end] = np.arange(self.edges)
        self.reverse = self.lookup[self.end, self.origin]
        self.ranges = np.arange(self.sentinel + 1, dtype=np.int32)

    def balance(self, network):
        return (np.bincount(self.origin[network], minlength=self.hubs) -
                np.bincount(self.end[network], minlength=self.hubs))

    def scores(self, ranks, trips=None):
        base = self.basevalue if trips is None else self.basevalue[trips]
        return np.where(ranks == self.sentinel, base, self.value[ranks])

    def full(self, network):
        missing = (~np.r_[network, True][self.pe]).sum(axis=1, dtype=np.int8)
        active = np.r_[missing == 0, True]
        best = np.minimum.reduceat(np.where(active[self.pi[:-1]], self.indices,
                                           self.sentinel), self.start)
        return missing, active, best, self.opening[network].sum() + self.scores(best).sum()

    def export(self, network, output):
        assert network[self.fixed].all() and not self.balance(network).any()
        _, active, best, objective = self.full(network)
        trip_ids = np.flatnonzero(best != self.sentinel)
        rows = best[trip_ids]
        chosen = np.zeros(self.sentinel, dtype=bool)
        chosen[self.order[rows]] = True
        costs = self.direct.copy()
        costs[trip_ids] = self.route[rows]
        buf = io.BytesIO()
        np.savez_compressed(buf, open=network, path_open=active[:-1], chosen=chosen, cost=costs)
        staging = output + '.tmp'
        with open(staging, 'w', encoding='utf-8') as file:
            json.dump({'npz_base64': base64.b64encode(buf.getvalue()).decode('ascii'),
                       'objective': float(objective)}, file, separators=(',', ':'))
        os.replace(staging, output)
        return float(objective)


class Snapshot:
    def __init__(self, data, network):
        self.data = data
        self.network = network
        self.missing, self.active, self.best, self.objective = data.full(network)
        self.bestpath = data.pi[self.best]
        self.trip_score = data.scores(self.best)
        self.edge_delta = np.where(network, -data.opening, data.opening)
        self.active_rows = np.r_[np.flatnonzero(self.active[data.pi[:-1]]).astype(np.int32),
                                 data.sentinel].astype(np.int32)
        count = np.bincount(data.tp[self.active_rows[:-1]], minlength=data.trips)
        self.first = np.r_[0, count.cumsum()]
        self.touched = self.missing.copy()
        self.now = self.active.copy()

    def added_rows(self, paths):
        data = self.data
        lengths = data.path_count[paths]
        end = lengths.cumsum(dtype=np.int32)
        shift = (data.path_start[paths] + lengths - end).repeat(lengths)
        return data.path_order[shift + data.ranges[:len(shift)]]

    def value(self, move, parts=False):
        data = self.data
        missing = self.touched
        now = self.now
        edge_ids = tuple(move)
        groups = [data.by_edge[edge] for edge in edge_ids]
        if len(groups) == 1:
            touched = groups[0]
        else:
            touched = np.concatenate(groups)
        for edge, group in zip(edge_ids, groups):
            if self.network[edge]:
                missing[group] += 1
            else:
                missing[group] -= 1
        available = missing[touched] == 0
        prior = self.active[touched]
        additions = touched[available & ~prior]
        closures = touched[prior & ~available]
        missing[touched] = self.missing[touched]
        if not len(additions) and not len(closures):
            return float(self.edge_delta[list(edge_ids)].sum())
        best_new = self.best.copy()
        if len(closures):
            now[closures] = False
            lost = np.flatnonzero(~now[self.bestpath])
            best_new[lost] = data.sentinel
            idx = self.first[lost] + 1
            end = self.first[lost + 1]
            step = 1
            while len(lost):
                keep = idx < end
                if not keep.any():
                    break
                lost, idx, end = lost[keep], idx[keep], end[keep]
                if step == 1:
                    alt = self.active_rows[idx]
                    valid = now[data.pi[alt]]
                    best_new[lost[valid]] = alt[valid]
                else:
                    positions = idx[:, None] + np.arange(step)
                    valid_pos = positions < end[:, None]
                    alt = self.active_rows[np.where(valid_pos, positions, 0)]
                    matches = valid_pos & now[data.pi[alt]]
                    valid = matches.any(axis=1)
                    best_new[lost[valid]] = alt[np.arange(len(lost)), matches.argmax(axis=1)][valid]
                lost, idx, end = lost[~valid], idx[~valid] + step, end[~valid]
                step = min(step * 2, 32)
            now[closures] = True
        if len(additions):
            if len(groups) > 1:
                additions = np.unique(additions)
            rows = self.added_rows(additions)
            np.minimum.at(best_new, data.tp[rows], rows)
        changed = np.flatnonzero(best_new != self.best)
        delta = data.scores(best_new[changed], changed) - self.trip_score[changed]
        return float(delta.sum() + self.edge_delta[list(edge_ids)].sum())

    def unary(self):
        return np.array([self.value((edge,)) if self.data.allowed[edge] else 0.
                         for edge in range(self.data.edges)])

    def path_goals(self):
        data = self.data
        possible = (self.missing[data.pi[:-1]] > 1) & (data.indices < self.best[data.tp[:-1]])
        rows = np.flatnonzero(possible)
        effect = data.value[rows] - self.trip_score[data.tp[rows]]
        gain = np.bincount(data.pi[rows], weights=effect, minlength=data.paths)
        return gain


def cycle_templates(data, max_length=5):
    adjacent = [np.flatnonzero(data.lookup[hub] < data.edges).tolist()
                for hub in range(data.hubs)]
    result = [[] for _ in range(max_length + 1)]
    for start in range(data.hubs):
        queue = [(start,)]
        for length in range(2, max_length + 1):
            queue = [path + (node,) for path in queue for node in adjacent[path[-1]]
                     if node > start and node not in path]
            result[length].extend(path for path in queue if start in adjacent[path[-1]])
    templates = []
    for length in range(2, max_length + 1):
        if result[length]:
            nodes = np.array(result[length], dtype=np.int16)
            forward = data.lookup[nodes, np.roll(nodes, -1, axis=1)].astype(np.int16)
            templates.append(forward)
    return templates


def residual_cycles(data, network, templates, unary, rng, noise, limit, extended=False):
    count = data.edges
    rev = data.reverse
    can_add = ~network
    can_drop = network & data.allowed
    add = np.r_[np.where(can_add, unary, np.inf), np.inf]
    drop = np.r_[np.where(can_drop, unary, np.inf), np.inf]
    keep = np.minimum(add[:-1], drop[rev]) < np.inf
    choices = set()
    for mat in templates:
        eligible = mat[np.all(keep[mat], axis=1)]
        if not len(eligible):
            continue
        length = eligible.shape[1]
        for repeat in range(3 if extended else 1):
            jitter = 0. if not repeat and noise == 0 else np.r_[rng.normal(0, noise * (1 + repeat), count), 0.]
            cost_add = add + jitter
            cost_drop = drop + jitter
            selected = np.where(cost_add[:-1] <= cost_drop[rev], np.arange(count), rev)
            least = np.minimum(cost_add[:-1], cost_drop[rev])
            order = least[eligible].sum(axis=1)
            kbest = min(len(order), limit[length])
            if kbest == 0:
                continue
            ids = np.argpartition(order, kbest - 1)[:kbest]
            for row in eligible[ids]:
                move = tuple(sorted(int(edge) for edge in selected[row]))
                choices.add(move)
                if repeat == 0 and (extended or length <= 3):
                    for col, arc in enumerate(row):
                        other = rev[arc] if selected[arc] == arc else arc
                        if other < count and (can_add[arc] and can_drop[rev[arc]]):
                            alt = selected[row].copy()
                            alt[col] = other
                            choices.add(tuple(sorted(map(int, alt))))
    return choices


def guided_moves(snapshot, unary, rng, count, noise):
    data = snapshot.data
    network = snapshot.network
    gain = snapshot.path_goals()
    multiply = np.r_[np.maximum(unary, 0.) * ~network, 0.]
    score = gain + multiply[data.pe].sum(axis=1) * 0.68
    score[snapshot.missing < 2] = np.inf
    if noise:
        score += rng.normal(0., noise, len(score))
    candidates = np.argpartition(score, count - 1)[:count]
    answer = set()
    source = np.where(network, data.end, data.origin)
    target = np.where(network, data.origin, data.end)
    base = np.maximum(unary, 0.) + 200 + rng.random(data.edges) * (200 + noise)
    from scipy.sparse.csgraph import floyd_warshall
    for path in candidates:
        required = data.pe[path]
        required = required[required < data.edges]
        required = required[~network[required]]
        can_flip = data.allowed.copy()
        can_flip[required] = False
        need = np.bincount(target[required], minlength=data.hubs) - np.bincount(
            source[required], minlength=data.hubs)
        move = list(required)
        for _ in range(len(required)):
            send = np.flatnonzero(need > 0)
            recv = np.flatnonzero(need < 0)
            if not len(send):
                break
            direct = np.full((data.hubs, data.hubs), np.inf)
            arc = np.full((data.hubs, data.hubs), -1, dtype=np.int32)
            for edge in np.flatnonzero(can_flip):
                start, end = source[edge], target[edge]
                if base[edge] < direct[start, end]:
                    direct[start, end] = base[edge]
                    arc[start, end] = edge
            dist, prev = floyd_warshall(direct, directed=True, return_predecessors=True)
            small = dist[np.ix_(send, recv)]
            irow, icol = np.unravel_index(np.argmin(small), small.shape)
            if not np.isfinite(small[irow, icol]):
                break
            start, end = send[irow], recv[icol]
            need[start] -= 1
            need[end] += 1
            tail = end
            while tail != start:
                head = prev[start, tail]
                edge = arc[head, tail]
                can_flip[edge] = False
                move.append(edge)
                tail = head
        if not need.any() and move:
            answer.add(tuple(sorted(map(int, move))))
    return answer


def restricted_milp(snapshot, free, time_limit):
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_matrix
    import warnings

    data = snapshot.data
    network = snapshot.network
    n = len(free)
    if n < 3 or n > 60:
        return None
    free = np.asarray(free, dtype=np.int32)
    fixed_closed = np.r_[~network, False]
    fixed_closed[free] = False
    valid = ~fixed_closed[data.pe].any(axis=1)
    bit = np.zeros(data.edges + 1, dtype=np.uint64)
    bit[free] = np.uint64(1) << np.arange(n, dtype=np.uint64)
    req = np.r_[np.bitwise_or.reduce(bit[data.pe], axis=1), np.uint64(0)]
    const_available = np.r_[valid, True] & (req == 0)
    fallback = np.minimum.reduceat(np.where(const_available[data.pi[:-1]], data.indices,
                                            data.sentinel), data.start)
    rel = np.flatnonzero(np.r_[valid, True][data.pi[:-1]] &
                         (data.indices < fallback[data.tp[:-1]]))
    involved = data.tp[rel]
    if len(rel) > 140000:
        return None
    cuts = np.r_[0, np.flatnonzero(np.diff(involved)) + 1, len(rel)]
    masks = req[data.pi[rel]].tolist()
    values = data.value[rel].tolist()
    outside = data.scores(fallback)
    weights = {1 << k: float(data.opening[edge]) for k, edge in enumerate(free)}
    for lo, hi in zip(cuts[:-1], cuts[1:]):
        if lo == hi:
            continue
        base = float(outside[involved[lo]])
        if hi == lo + 1:
            option = masks[lo]
            weights[option] = weights.get(option, 0.) + values[lo] - base
            continue
        active_mask = []
        active_score = []
        for i in range(lo, hi):
            mask = masks[i]
            if not any(mask & earlier == earlier for earlier in active_mask):
                active_mask.append(mask)
                active_score.append(values[i] - base)
        poly = {}
        for mask, amount in zip(reversed(active_mask), reversed(active_score)):
            adjustment = [(mask | term, -value) for term, value in poly.items()]
            poly[mask] = poly.get(mask, 0.) + amount
            for term, value in adjustment:
                poly[term] = poly.get(term, 0.) + value
            if len(poly) > 768:
                return None
        for term, value in poly.items():
            weights[term] = weights.get(term, 0.) + value
    obj = [weights.pop(1 << k, 0.) for k in range(n)]
    fixed = network.copy()
    fixed[free] = False
    residual = -data.balance(fixed)
    row = np.r_[data.origin[free], data.end[free]].tolist()
    col = list(range(n)) * 2
    value = [1.] * n + [-1.] * n
    lb, ub = residual.astype(float).tolist(), residual.astype(float).tolist()
    incumbent_mask = sum(1 << k for k, edge in enumerate(free) if network[edge])
    incumbent_obj = sum(v for k, v in enumerate(obj) if incumbent_mask >> k & 1)
    for mask, weight in weights.items():
        if abs(weight) < 1e-10:
            continue
        if mask & incumbent_mask == mask:
            incumbent_obj += weight
        bits = []
        while mask:
            lowest = mask & -mask
            bits.append(lowest.bit_length() - 1)
            mask ^= lowest
        new = len(obj)
        obj.append(weight)
        if weight > 0:
            r = len(lb)
            row.extend([r] * (1 + len(bits)))
            col.extend([new] + bits)
            value.extend([-1.] + [1.] * len(bits))
            lb.append(-np.inf)
            ub.append(len(bits) - 1.)
        else:
            for k in bits:
                r = len(lb)
                row.extend([r, r])
                col.extend([new, k])
                value.extend([1., -1.])
                lb.append(-np.inf)
                ub.append(0.)
    row.extend([len(lb)] * len(obj))
    col.extend(range(len(obj)))
    value.extend(obj)
    lb.append(-np.inf)
    ub.append(incumbent_obj - .005)
    matrix = coo_matrix((value, (row, col)), shape=(len(lb), len(obj))).tocsc()
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore', message='Unrecognized options detected')
        result = milp(obj, integrality=np.arange(len(obj)) < n, bounds=Bounds(0., 1.),
                      constraints=LinearConstraint(matrix, lb, ub),
                      options={'time_limit': time_limit, 'threads': 1, 'mip_rel_gap': 0.})
    if result.x is None:
        return None
    neighbor = network.copy()
    neighbor[free] = result.x[:n] > .5
    if data.balance(neighbor).any():
        return None
    return neighbor


def restricted_set(data, ranked, rng, attempt):
    n = min(len(ranked), 34 if not attempt else 110 + 20 * attempt)
    if n == 0:
        return []
    circuits = [move for delta, move in ranked[:n]]
    free = set()
    if attempt == 0:
        for move in circuits:
            if len(free | set(move)) <= 33:
                free.update(move)
    else:
        target = int(rng.integers(23, 51))
        if attempt % 3 == 1:
            anchor = circuits[int(rng.integers(min(24, n)))]
            free.update(anchor)
            hubs = np.unique(np.r_[data.origin[list(anchor)], data.end[list(anchor)]])
            if attempt % 6 == 1:
                keep = np.isin(data.origin, hubs) | np.isin(data.end, hubs)
            else:
                keep = np.isin(data.origin, hubs) & np.isin(data.end, hubs)
            closeness = np.array([keep[list(move)].sum() for move in circuits])
        else:
            closeness = 0.
        priority = np.arange(n) - 18 * closeness + rng.gumbel(0., 45., size=n)
        for j in np.argsort(priority):
            move = circuits[j]
            if len(free | set(move)) <= target:
                free.update(move)
    return sorted(free)


def optimize(data, output, start, deadline):
    rng = np.random.default_rng(329457)
    full = np.ones(data.edges, dtype=bool)
    small = ~data.allowed
    network = small if not data.balance(small).any() else full
    best = network.copy()
    best_score = data.export(best, output)
    fullscore = data.full(full)[-1]
    if fullscore < best_score and not data.balance(full).any():
        best, best_score = full.copy(), data.export(full, output)
    if time.monotonic() >= deadline:
        return
    templates = cycle_templates(data)
    network = best.copy()
    iteration = epoch = stall = lns_attempt = 0
    visited = set()
    pool = {}
    while time.monotonic() < deadline:
        iteration += 1
        snap = Snapshot(data, network)
        unary = snap.unary()
        visited.add(network.tobytes())
        extended = stall > 0
        level = 25. if not extended else 350. * min(stall, 4)
        limit = (0, 0, 110, 110, 100, 85) if not extended else (0, 0, 120, 120, 170, 220)
        moves = residual_cycles(data, network, templates, unary, rng,
                                level, limit, extended=extended)
        if extended or iteration % 4 == 0:
            moves |= guided_moves(snap, unary, rng, 32 if extended else 12, level)
        ranked = []
        choice = None
        best_delta = -1e-7
        for move in sorted(moves, key=lambda m: (unary[list(m)].sum(), m)):
            if time.monotonic() >= deadline:
                break
            delta = snap.value(move)
            ranked.append((delta, move))
            if delta < best_delta:
                neighbor = network.copy()
                neighbor[list(move)] ^= True
                if neighbor.tobytes() not in visited:
                    best_delta, choice = delta, neighbor
        if choice is None and extended and time.monotonic() < deadline:
            ranked.sort()
            for _ in range(3 if epoch < 4 else 2):
                remaining = deadline - time.monotonic()
                if remaining < 1.5:
                    break
                free = restricted_set(data, ranked, rng, lns_attempt)
                lns_attempt += 1
                candidate = restricted_milp(snap, free, min(4., remaining - .75))
                if candidate is not None and candidate.tobytes() not in visited:
                    delta = data.full(candidate)[-1] - snap.objective
                    if delta < best_delta:
                        best_delta, choice = delta, candidate
                        break
            seeds = ranked[:38] if choice is None else []
            tried = set(moves)
            for (delta1, move1), (delta2, move2) in itertools.combinations(seeds, 2):
                if time.monotonic() >= deadline:
                    break
                union = tuple(sorted(set(move1) | set(move2)))
                if len(union) != len(move1) + len(move2) or union in tried:
                    continue
                tried.add(union)
                delta = snap.value(union)
                if delta < best_delta:
                    neighbor = network.copy()
                    neighbor[list(union)] ^= True
                    if neighbor.tobytes() not in visited:
                        best_delta, choice = delta, neighbor
        if choice is not None:
            network = choice
            if snap.objective + best_delta < best_score - 1e-6:
                best = network.copy()
                best_score = data.export(best, output)
                print(f'{time.monotonic()-start:.2f}s: {best_score:.6f}, {best.sum()} services',
                      file=sys.stderr, flush=True)
            stall = 0
        elif not extended:
            stall = 1
        else:
            pool[network.tobytes()] = (snap.objective, network.copy())
            pool = dict(sorted(pool.items(), key=lambda item: item[1][0])[:12])
            epoch += 1
            if epoch == 1:
                network = small.copy() if not data.balance(small).any() else best.copy()
            else:
                if epoch > 2 and epoch % 5 == 0:
                    networks = list(pool.values())
                    network = networks[int(rng.integers(len(networks)))][1].copy()
                else:
                    network = best.copy()
                for _ in range(int(rng.integers(2, 8 if epoch % 3 else 15))):
                    kick = residual_cycles(data, network, templates[:3],
                                           np.zeros(data.edges), rng, 1000.,
                                           (0, 0, 10, 10, 10, 0))
                    if kick:
                        selected = sorted(kick)[int(rng.integers(len(kick)))]
                        network[list(selected)] ^= True
            stall = 0
    print(f'Best objective: {best_score:.6f}', file=sys.stderr, flush=True)


def main():
    start = time.monotonic()
    seconds = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3600'))
    reserve = min(35, max(1.0, seconds * .10))
    instance, output = sys.argv[1:]
    data = Data(instance)
    optimize(data, output, start, start + seconds - reserve)


if __name__ == '__main__':
    main()
