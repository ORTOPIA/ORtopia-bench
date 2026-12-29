"""P0154 large H001. Run with Python 3.10+, NumPy, SciPy and Numba.

A shortest path over speeds yields feasible braking profiles. Separate searches
in the two directions minimize the weighted headways by exchanging trains,
moving consecutive blocks and reassigning non-neighboring departures.
"""
import base64
import io
import json
import os
import sys

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from numba import njit
from scipy.optimize import linear_sum_assignment


def flag_order(flags):
    """Find a sequence whose two successors contain one through train
    after every nonterminal ordinary train."""
    n = len(flags)
    ones_needed = int(sum(flags))
    states = {(0, 0, 0): []}
    for pos in range(n):
        next_states = {}
        for (prev2, prev1, used), seq in states.items():
            for bit in (0, 1):
                count = used + bit
                if count > ones_needed or count + n - pos - 1 < ones_needed:
                    continue
                if pos >= 2 and ((seq[pos - 2] == 0 and prev1 + bit != 1) or (seq[pos - 2] == 1 and prev1 + bit > 1)):
                    continue
                key = (prev1, bit, count)
                if key not in next_states:
                    next_states[key] = seq + [bit]
        states = next_states

    for (_, _, used), seq in states.items():
        if used != ones_needed:
            continue
        valid = True
        for i in range(n):
            if seq[i] == 0:
                successor_count = min(2, n - i - 1)
                through_count = sum(seq[i + 1:i + 1 + successor_count])
                if through_count != (1 if i < n - 1 else 0):
                    valid = False
                    break
        if valid:
            return seq
    raise RuntimeError("No valid through/ordinary sequence found")


def lag_matrix(prefix, moving, cruise, instance):
    """Minimum gap for an ordered pair, with its chronology fixed at every boundary."""
    clearance = instance['clearance']
    required = np.ceil(clearance + cruise / instance['emergency'] + 1e-9).astype(np.int64)
    lag = np.full((len(prefix), len(prefix)), instance['hmin'], dtype=np.int64)
    for section, is_moving in enumerate(moving):
        difference = prefix[:, None, section] - prefix[None, :, section]
        np.maximum(lag, difference + 1, out=lag)
        if is_moving:
            ends = prefix[:, section + 1]
            np.maximum(lag, ends[:, None] - ends[None, :] + required[:, section], out=lag)
        else:
            np.maximum(lag, prefix[:, None, section + 1] - prefix[None, :, section] + clearance,
                       out=lag)
            if section + 1 < len(moving) and not moving[section + 1]:
                np.maximum(lag, prefix[:, None, section + 2] - prefix[None, :, section + 1]
                           + required[:, section], out=lag)
    return lag


def grid_section(duration, distance, limit, accel, brake, grid, clearance, emergency):
    """Build a discrete endpoint-speed transition graph; each edge is an exact profile."""
    left = grid[:, None]
    right = grid[None, :]
    lower = np.maximum(left, right)
    gap = np.abs(left - right)
    duration_a = np.zeros(lower.shape, dtype=np.int16)
    duration_b = np.zeros_like(duration_a)
    best = np.full(lower.shape, np.inf)
    earliest = int(np.ceil(clearance + distance / duration / emergency))
    latest = int(np.ceil(clearance + limit / emergency))
    for target in range(earliest, latest + 1):
        ceiling = min(limit, (target - clearance) * emergency - 1e-7)
        if ceiling < distance / duration:
            continue
        # A shorter phase can be better when the required duration jumps at a breakpoint.
        largest_a = np.maximum(0, np.ceil((ceiling - left) / accel)).astype(np.int16)
        largest_b = np.maximum(0, np.ceil((ceiling - right) / brake)).astype(np.int16)
        for skip_a, skip_b in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2)):
            accel_seconds = np.maximum(0, largest_a - skip_a)
            brake_seconds = np.maximum(0, largest_b - skip_b)
            floor_distance = (duration * lower - 0.5 * accel_seconds * (lower - left)
                              - 0.5 * brake_seconds * (lower - right))
            more = np.where(floor_distance > distance + 1e-10,
                            np.ceil(2 * (floor_distance - distance) / np.maximum(gap, 1e-6)), 0)
            possible = (lower <= ceiling) & (accel_seconds + brake_seconds + more <= duration)
            more = np.where(possible, more, 0).astype(np.int16)
            accel_seconds = accel_seconds + more * (left < right)
            brake_seconds = brake_seconds + more * (left > right)
            speed = ((distance - 0.5 * (accel_seconds * left + brake_seconds * right))
                     / np.maximum(1., duration - 0.5 * (accel_seconds + brake_seconds)))
            feasible = (possible & (speed >= lower - 1e-10) & (speed <= ceiling + 1e-10)
                        & (speed <= left + accel * accel_seconds + 1e-10)
                        & (speed <= right + brake * brake_seconds + 1e-10))
            use = feasible & (speed < best - 1e-10)
            best[use] = speed[use]
            duration_a[use] = accel_seconds[use]
            duration_b[use] = brake_seconds[use]
        if np.any(np.isfinite(best)):
            # Caps more than two seconds above the best are rarely useful, but keep a
            # generous transition graph to allow continuity across unlike sections.
            if target >= earliest + 4:
                break
    return best, duration_a, duration_b


def grid_profile(runtime, length, limit, weights, settings, cache):
    grid = np.arange(0., max(limit) + .01, .5)
    values = np.full(len(grid), np.inf)
    values[0] = 0
    choices = []
    sections = []
    for section, duration in enumerate(runtime):
        key = (section, duration)
        if key not in cache:
            cache[key] = grid_section(duration, length[section], limit[section],
                                      settings['max_accel'], settings['max_brake'], grid,
                                      settings['clearance'], settings['emergency'])
        speed, _, _ = cache[key]
        cost = (np.ceil(settings['clearance'] + speed / settings['emergency'] + 1e-9)
                * weights[section] + .015 * speed)
        cost = cost + values[:, None]
        predecessor = np.argmin(cost, axis=0)
        values = cost[predecessor, np.arange(len(grid))]
        choices.append(predecessor)
        sections.append(cache[key])
    if not np.isfinite(values[0]):
        return None
    end = 0
    boundaries = [end]
    cruising, accelerate, brake = [], [], []
    for (speed, accel_seconds, brake_seconds), predecessor in zip(sections[::-1], choices[::-1]):
        start = predecessor[end]
        cruising.append(speed[start, end])
        accelerate.append(accel_seconds[start, end])
        brake.append(brake_seconds[start, end])
        end = start
        boundaries.append(end)
    return (grid[boundaries[::-1]], np.array(cruising[::-1]),
            np.array(accelerate[::-1]), np.array(brake[::-1]))


def valid_flags(bits):
    padded = np.r_[bits, 0, 1]
    count = padded[1:-1] + padded[2:]
    return bool(np.all(np.where(bits, count <= 1, count == 1)))


def random_flags(flags, rng):
    n = len(flags)
    through = int(flags.sum())
    ordinary = n - through
    options = [(prefix, tail) for prefix in (0, 1, 2) for tail in (0, 1)
               if through >= prefix and through - prefix <= ordinary - tail <= 2 * (through - prefix)]
    if not options:
        return np.array(flag_order(flags), dtype=np.int64)
    prefix, tail = options[rng.integers(len(options))]
    block_count = through - prefix
    doubles = ordinary - tail - block_count
    sizes = np.r_[np.ones(block_count - doubles, dtype=np.int64),
                  np.full(doubles, 2, dtype=np.int64)]
    rng.shuffle(sizes)
    bits = np.zeros(n, dtype=np.int64)
    bits[:prefix] = 1
    bits[prefix - 1 + np.cumsum(sizes + 1)] = 1
    if not valid_flags(bits):
        return np.asarray(flag_order(flags), dtype=np.int64)
    return bits


@njit
def exchange(route, flags, arcs):
    n = len(route)
    first = second = -1
    best = 0
    for i in range(n-1):
        a, prev_a, next_a = route[i], route[i-1] if i else n, route[i+1]
        for j in range(i+1, n):
            b = route[j]
            if flags[a] != flags[b]:
                continue
            prev_b, next_b = route[j-1], route[j+1] if j+1 < n else n
            change = ((n-i) * (arcs[prev_a, b] - arcs[prev_a, a])
                    + (n-i-1) * (arcs[b, next_a] - arcs[a, next_a])
                    + (n-j) * (arcs[prev_b, a] - arcs[prev_b, b])
                    + (n-j-1) * (arcs[a, next_b] - arcs[b, next_b]))
            if j == i + 1:
                change += (n-j) * (arcs[b,a]+arcs[a,b]-arcs[a,a]-arcs[b,b])
            if change < best:
                best, first, second = change, i, j
    if first < 0:
        return False
    route[first], route[second] = route[second], route[first]
    return True


@njit(inline='always')
def moved_index(i, start, end, dest, pos, width):
    if pos <= i < pos + width:
        return i + start - pos
    if dest < start and dest + width <= i < end:
        return i - width
    if dest >= start and start <= i < pos:
        return i + width
    return i


@njit
def legal_moves(bits):
    n = len(bits)
    entries = np.empty((6*n*(n+1), 3), np.int64)
    nr = 0
    padded = np.empty(n+2, np.int64)
    padded[:n] = bits
    padded[n], padded[n+1] = 0, 1
    for width in range(1,7):
        for start in range(n-width+1):
            end = start + width
            for dest in range(n+1):
                if start <= dest <= end:
                    continue
                earlier = dest < start
                pos = dest if earlier else dest - width
                # The only newly formed successor triples straddle one of three cuts.
                valid = True
                for cut in (end if earlier else start, pos, pos+width):
                    for i in range(cut-2, cut):
                        if i < 0 or i >= n:
                            continue
                        a = padded[moved_index(i, start, end, dest, pos, width)]
                        b = padded[moved_index(i+1, start, end, dest, pos, width)]
                        c = padded[moved_index(i+2, start, end, dest, pos, width)]
                        if b+c > 1 or a+b+c == 0:
                            valid = False
                            break
                    if not valid:
                        break
                if valid:
                    entries[nr,0], entries[nr,1], entries[nr,2] = start, end, dest
                    nr += 1
    return entries[:nr].copy()


@njit
def best_move(route, arcs, moves):
    n = len(route)
    extended = np.empty(n+2, np.int64)
    extended[0], extended[-1] = n, n
    extended[1:-1] = route
    prefix = np.zeros(n+2, np.int64)
    weighted = np.zeros(n+1, np.int64)
    for i in range(n+1):
        edge = arcs[extended[i], extended[i+1]]
        prefix[i+1] = prefix[i] + edge
        weighted[i] = (n-i) * edge
    best = 0
    idx = -1
    for row in range(len(moves)):
        start, end, dest = moves[row,0], moves[row,1], moves[row,2]
        width = end - start
        earlier = dest < start
        newstart = dest if earlier else dest - width
        close_gap = end if earlier else start
        change = ((n-close_gap) * arcs[extended[start],extended[end+1]]
                  + (n-newstart) * arcs[extended[dest],extended[start+1]]
                  + (n-newstart-width) * arcs[extended[end],extended[dest+1]]
                  - weighted[start] - weighted[end] - weighted[dest]
                  + (start-newstart) * (prefix[end] - prefix[start+1]))
        if earlier:
            change -= width * (prefix[start]-prefix[dest+1])
        else:
            change += width * (prefix[dest]-prefix[end+1])
        if change < best:
            best, idx = change, row
    return idx


class RouteSearch:
    def __init__(self, lag, flags, prefix, hmax, seed):
        self.n = n = len(flags)
        self.rng = np.random.default_rng(seed)
        self.flags = flags
        self.prefix = prefix
        self.widths = np.arange(n - 1, 0, -1, dtype=np.int64)
        self.weights = np.arange(n, -1, -1, dtype=np.int64)
        self.index = np.arange(n, dtype=np.int64)
        self.arcs = np.zeros((n + 1, n + 1), dtype=np.int64)
        self.arcs[:-1, :-1] = np.where(lag > hmax, lag + 1000000, lag)
        self.legal_cache = {}

    def score(self, route):
        return int(np.dot(self.widths, self.arcs[route[:-1], route[1:]]))

    def seed(self, trial):
        bits = random_flags(self.flags, self.rng)
        departure_cut = self.prefix[:, -1].astype(float)
        if trial % 4 == 0:
            key = departure_cut + self.rng.normal(0., 4. if trial == 0 else 24., self.n)
            order = np.argsort(key)
            route = np.empty(self.n, dtype=np.int64)
            for bit in (0, 1):
                route[bits == bit] = order[self.flags[order] == bit]
            return route
        route = np.empty(self.n, dtype=np.int64)
        free = np.ones(self.n, dtype=bool)
        latest = self.n
        bias = self.rng.uniform(.14, .65)
        for rank, bit in enumerate(bits):
            priority = self.arcs[latest, :self.n] + bias * departure_cut
            priority = priority + self.rng.uniform(0., 8., self.n)
            priority[~free | (self.flags != bit)] = np.inf
            latest = np.argmin(priority)
            route[rank] = latest
            free[latest] = False
        return route

    def swap(self, route):
        return exchange(route, self.flags, self.arcs)

    def relocate(self, route):
        bits = self.flags[route]
        key = bits.tobytes()
        if key not in self.legal_cache:
            if len(self.legal_cache) > 32:
                self.legal_cache.clear()
            self.legal_cache[key] = legal_moves(bits)
        moves = self.legal_cache[key]
        choice = best_move(route, self.arcs, moves)
        if choice < 0:
            return False
        start, end, dest = moves[choice]
        if dest < start:
            route[dest:end] = np.r_[route[start:end], route[dest:start]]
        else:
            route[start:dest] = np.r_[route[end:dest], route[start:end]]
        return True

    def assignment(self, route, noise=0.):
        selected = self.rng.random(self.n + 2)
        spaced = (selected[1:-1] < selected[:-2]) & (selected[1:-1] < selected[2:])
        bits = self.flags[route]
        extended = np.r_[self.n, route, self.n]
        for bit in (0, 1):
            slots = self.index[spaced & (bits == bit)]
            trains = route[slots]
            objective = (self.weights[slots, None] * self.arcs[extended[slots, None], trains]
                         + self.weights[slots + 1, None] * self.arcs[trains, extended[slots[:, None] + 2]])
            if noise:
                objective = objective + self.rng.normal(0., noise, objective.shape)
            row, col = linear_sum_assignment(objective)
            route[slots[row]] = trains[col]

    def descend(self, route, steps=200):
        lowest = self.score(route)
        stalled = 0
        for step in range(steps):
            improved = self.swap(route)
            if not improved or step % 18 == 17:
                improved = self.relocate(route) or improved
            if not improved or step % 8 == 7:
                self.assignment(route)
            cost = self.score(route)
            if cost < lowest:
                stalled = 0
                lowest = cost
            else:
                stalled += 1
                if stalled > 10:
                    break
        return lowest

    def kick(self, route, strength):
        if self.rng.random() < .65:
            radius = int(self.rng.choice([9, 14, 24, 38]))
            start = self.rng.integers(self.n - radius + 1)
            block = self.index[start:start + radius]
            bits = self.flags[route[block]]
            if self.rng.random() < .65:
                for bit in (0, 1):
                    slots = block[bits == bit]
                    route[slots] = self.rng.permutation(route[slots])
            else:
                for _ in range(strength):
                    bit = self.rng.integers(2)
                    slots = block[bits == bit]
                    if len(slots) > 1:
                        pos1, pos2 = self.rng.choice(slots, 2, replace=False)
                        route[pos1], route[pos2] = route[pos2], route[pos1]
        else:
            for _ in range(strength):
                self.assignment(route, noise=self.rng.uniform(100, 500))


def validate_and_export(path, groups, routes, lag, prefix, runtime, direction, through,
                        moving, length, limit, entry_speed, cruise, phase_seconds, settings):
    departure = np.zeros(len(runtime), dtype=np.int64)
    rank = np.empty(len(runtime), dtype=np.int64)
    for ids, route in zip(groups, routes):
        ordered = ids[route]
        assert np.array_equal(np.sort(ordered), ids)
        assert valid_flags(through[ordered])
        gaps = lag[ordered[:-1], ordered[1:]]
        assert np.all((gaps >= settings['hmin']) & (gaps <= settings['hmax']))
        departure[ordered[1:]] = gaps.cumsum()
        rank[ordered] = np.arange(len(ordered))

    accelerate, brake = phase_seconds
    start_brake = runtime - brake
    speed_increase = cruise - entry_speed[:, :-1]
    speed_decrease = cruise - entry_speed[:, 1:]
    eps = 3e-7
    assert np.all(accelerate >= 0) and np.all(start_brake >= accelerate) and np.all(brake >= 0)
    assert np.all(np.abs(entry_speed[:, [0, -1]]) < eps)
    assert np.min(entry_speed) >= -eps and np.min(cruise) >= -eps
    assert np.all(cruise <= limit + eps)
    assert np.min(speed_increase) >= -eps and np.min(speed_decrease) >= -eps
    assert np.all(speed_increase <= settings['max_accel'] * accelerate + eps)
    assert np.all(speed_decrease <= settings['max_brake'] * brake + eps)
    assert np.max(np.abs(cruise * runtime - 0.5 * (speed_increase * accelerate
                                                  + speed_decrease * brake) - length)) < eps

    first, second = np.triu_indices(len(runtime), k=1)
    both = direction[first] == direction[second]
    first, second = first[both], second[both]
    precedence = rank[first] < rank[second]
    lead = np.where(precedence, first, second)
    follow = np.where(precedence, second, first)
    section_times = departure[:, None] + prefix
    lead_time, follow_time = section_times[lead], section_times[follow]
    assert np.all(follow_time[:, :-1] > lead_time[:, :-1])
    fixed = np.flatnonzero(~moving)
    assert np.all(follow_time[:, fixed] >= lead_time[:, fixed + 1] + settings['clearance'])
    safety = cruise[follow] / settings['emergency'] + settings['clearance']
    for checked in range(len(moving)):
        if moving[checked]:
            checking_sections = (checked,)
        else:
            checking_sections = [adjacent for adjacent in (checked - 1, checked + 1)
                                 if adjacent in fixed]
        for checking in checking_sections:
            checking_exit = lead_time[:, checking + 1]
            gap = follow_time[:, checked + 1] - checking_exit
            active = (follow_time[:, checked] <= checking_exit) & (gap >= 0)
            assert np.all(gap[active] >= safety[active, checked] - eps)
    arrays = {
        'departure': departure,
        'phase_seconds': phase_seconds,
        'entry_speed': entry_speed,
        'cruise': cruise,
        'section_order': np.broadcast_to(precedence[:, None].astype(np.int64),
                                         (len(precedence), len(moving))),
    }
    objective = int(section_times[:, -1].sum())
    buffer = io.BytesIO()
    np.savez_compressed(buffer, **arrays)
    document = {'npz_base64': base64.b64encode(buffer.getbuffer()).decode('ascii'),
                'objective': objective}
    temp = path + '.tmp'
    with open(temp, 'w', encoding='utf-8') as saved:
        json.dump(document, saved, separators=(',', ':'))
    os.replace(temp, path)
    return objective


def main(instance_path, output_path):
    with open(instance_path, encoding='utf-8') as instance_file:
        settings = json.load(instance_file)
    data_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)),
                             settings.get('data_file', 'data.npz'))
    with np.load(data_path, allow_pickle=False) as data:
        runtime = data['runtime'].astype(np.int64)
        length, direction, through = data['length'], data['direction'], data['through'].astype(np.int64)
        limit, moving = data['limit'], data['moving']
    train_count, section_count = runtime.shape
    prefix = np.c_[np.zeros(train_count, dtype=np.int64), runtime.cumsum(axis=1)]
    groups = [np.flatnonzero(direction == value) for value in np.unique(direction)]
    phase_seconds = np.empty((2, train_count, section_count), dtype=np.int64)
    entry_speed = np.empty((train_count, section_count + 1))
    cruise = np.empty((train_count, section_count))
    cache = {}
    importance = np.where(moving, 1., .01)
    importance[:-1] += 3. * (~moving[:-1] & ~moving[1:])
    for train in range(train_count):
        profile = grid_profile(runtime[train], length, limit, importance, settings, cache)
        if profile is None:
            raise ValueError('No compatible speed profile for this timetable')
        entry_speed[train], cruise[train], accelerate, brake = profile
        phase_seconds[0, train] = accelerate
        phase_seconds[1, train] = brake
    lag = lag_matrix(prefix, moving, cruise, settings)
    engines = [RouteSearch(lag[np.ix_(ids, ids)], through[ids], prefix[ids], settings['hmax'],
                           seed=2701 + i) for i, ids in enumerate(groups)]

    def save(routes):
        return validate_and_export(output_path, groups, routes, lag, prefix, runtime,
                                   direction, through, moving, length, limit, entry_speed,
                                   cruise, phase_seconds, settings)

    best = [engine.seed(0) for engine in engines]
    best_cost = [engine.score(route) for engine, route in zip(engines, best)]
    if max(best_cost) >= 1000000:
        for group, engine in enumerate(engines):
            for trial in range(1, 300):
                if best_cost[group] < 1000000:
                    break
                route = engine.seed(trial)
                value = engine.score(route)
                if value < best_cost[group]:
                    best_cost[group], best[group] = value, route
    working = [route.copy() for route in best]
    working_cost = best_cost.copy()
    stale = [0] * len(groups)
    # Fix the search budget in iterations to make the two seeded runs reproducible.
    for trial in range(561):
        for group_index, engine in enumerate(engines):
            if not trial:
                route = best[group_index].copy()
            elif trial < 5 or trial % 113 == 112:
                route = engine.seed(trial)
            else:
                if stale[group_index] >= 75 or trial % 29 == 0:
                    working[group_index] = best[group_index].copy()
                    working_cost[group_index] = best_cost[group_index]
                    stale[group_index] = 0
                route = working[group_index].copy()
                engine.kick(route, 1 + min(4, stale[group_index] // 14))
            value = engine.descend(route, steps=175 if trial < 5 else 100)
            stale[group_index] += 1
            if value < best_cost[group_index]:
                best[group_index], best_cost[group_index] = route.copy(), value
                stale[group_index] = 0
            tolerance = 750 + 27 * min(stale[group_index], 65)
            if value <= working_cost[group_index] or (
                    value < best_cost[group_index] + tolerance and engine.rng.random() < .23):
                working[group_index], working_cost[group_index] = route, value
    save(best)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: solver.py INSTANCE_PATH OUTPUT_PATH')
    main(sys.argv[1], sys.argv[2])
