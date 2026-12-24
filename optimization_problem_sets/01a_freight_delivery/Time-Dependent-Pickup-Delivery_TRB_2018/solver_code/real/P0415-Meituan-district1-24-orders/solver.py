"""Exact route labeling and disjoint-subset selection for the supplied case."""
import bisect
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path


class Instance:
    def __init__(self, data):
        self.n = data['n']
        self.end = 2 * self.n + 1
        self.capacity = data['unit_capacity']
        self.fleet = data['vehicle_limit']
        self.rewards = tuple(data['rewards'])
        self.loads = tuple(data['request_loads'])
        self.dist = tuple(tuple(row) for row in data['distances'])
        self.service = tuple(data['service_seconds'])
        self.windows = ([(0, 0)] + data['pickup_windows'] + data['delivery_windows']
                        + [data.get('return_window', (0, math.inf))])
        self.rate = data['per_minute_cost'] / 60.0
        self.fixed = data['fixed_cost']
        self.bands = tuple(data['band_starts'])
        exact_speeds = tuple(Fraction(value) for value in data['speed_units_per_second'])
        self.speeds = tuple(map(float, exact_speeds))
        accum = [Fraction(0)]
        for index in range(1, len(self.bands)):
            accum.append(accum[-1] + exact_speeds[index - 1] *
                         (self.bands[index] - self.bands[index - 1]))
        self.accum = tuple(map(float, accum))
        self.early = tuple(self.to_distance(window[0]) for window in self.windows)
        self.late = tuple(self.to_distance(window[1]) for window in self.windows)

    def to_distance(self, seconds):
        band = bisect.bisect_right(self.bands, seconds) - 1
        return self.accum[band] + self.speeds[band] * (seconds - self.bands[band])

    def to_seconds(self, distance):
        band = bisect.bisect_right(self.accum, distance) - 1
        return self.bands[band] + (distance - self.accum[band]) / self.speeds[band]

    def schedule(self, nodes):
        result = [0.0]
        departure = self.to_distance(self.service[0])
        for origin, node in zip(nodes, nodes[1:]):
            arrival = departure + self.dist[origin][node]
            if arrival <= self.early[node]:
                seconds = float(self.windows[node][0])
                start = self.early[node]
            else:
                start = arrival
                seconds = self.to_seconds(start)
            result.append(seconds)
            departure = self.to_distance(seconds + self.service[node]) if self.service[node] else start
        return result


def choices(records, fleet, n, deadline):
    if fleet <= 0 or len(records) == 1:
        return (0,), 0.0
    order = sorted(records, key=lambda mask: records[mask][0], reverse=True)
    top = order[0]
    incumbent = records[top][0]
    chosen = (top,)
    if fleet == 1:
        return chosen, incumbent
    if fleet != 2:
        raise ValueError('This solver expects a fleet allowance of at most two.')
    comparisons = 0
    for index, first in enumerate(order):
        first_score = records[first][0]
        if 2 * first_score <= incumbent:
            break
        for second_index in range(index + 1, len(order)):
            second = order[second_index]
            score = first_score + records[second][0]
            if score <= incumbent:
                break
            if not (first & second):
                incumbent, chosen = score, (first, second)
                break
            comparisons += 1
            if comparisons >= 1_000_000:
                return subset_transform(records, n, chosen, incumbent, deadline)
        if index % 128 == 0 and time.monotonic() >= deadline:
            break
    return chosen, incumbent


def subset_transform(records, n, chosen, incumbent, deadline):
    """Find the best route mask contained in each complement."""
    if time.monotonic() >= deadline or n > 25:
        return chosen, incumbent
    import numpy as np

    size = 1 << n
    full = size - 1
    mask = np.fromiter(records, np.int32, len(records))
    scores = np.fromiter((item[0] for item in records.values()), float, len(records))
    best = np.zeros(size, dtype=np.int32)
    best[mask] = np.arange(len(mask), dtype=np.int32)
    for bit in range(n):
        half = 1 << bit
        left, right = best.reshape(-1, 2, half).transpose(1, 0, 2)
        np.copyto(right, left, where=scores[left] > scores[right])
        if time.monotonic() >= deadline:
            return chosen, incumbent
    partner = best[full ^ mask]
    combined = scores + scores[partner]
    index = int(np.argmax(combined))
    if combined[index] > incumbent:
        return (int(mask[index]), int(mask[partner[index]])), float(combined[index])
    return chosen, incumbent


def enumerate_routes(instance, deadline, checkpoint):
    """At equal picked mask, onboard mask and last node, keep earliest departure."""
    n, end = instance.n, instance.end
    dist, early, late = instance.dist, instance.early, instance.late
    loads, service = instance.loads, instance.service
    capacity = instance.capacity
    accum, speeds, bands = instance.accum, instance.speeds, instance.bands
    rate, fixed = instance.rate, instance.fixed
    all_requests = (1 << n) - 1
    width = end.bit_length()
    node_mask = (1 << width) - 1
    open_shift = width
    picked_shift = n + width
    bits = tuple(1 << index for index in range(n))
    reward = {0: 0}
    records = {0: (0.0, 0)}
    epsilon = 1e-8
    metric = all(dist[origin][target] <= dist[origin][via] + dist[via][target] + epsilon
                 for via in range(end + 1) for origin in range(end + 1)
                 for target in range(end + 1))
    service_zero_deliveries = not any(service[n+1:end])
    pickup_data = tuple((index + 1, index + 1 + n, bits[index], loads[index],
                         early[index + 1], late[index + 1], service[index + 1])
                        for index in range(n))
    pickup_limits = []
    for row in dist:
        if metric:
            pickup_limits.append(tuple(min(latest, late[delivery] - dist[pickup][delivery])
                                       - row[pickup]
                                       for pickup, delivery, _, _, _, latest, _ in pickup_data))
        else:
            pickup_limits.append(tuple(latest - row[pickup]
                                       for pickup, _, _, _, _, latest, _ in pickup_data))
    initial = instance.to_distance(service[0])
    layers = {0: (initial, 0)}
    next_checkpoint = time.monotonic()
    to_distance, to_seconds = instance.to_distance, instance.to_seconds
    return_early, return_late = early[end], late[end]
    remaining = 0
    for depth in range(2 * n + 1):
        if not layers:
            return records, True
        following = {}
        counter = 0
        for state, (departure, path) in layers.items():
            counter += 1
            if counter % 4096 == 0 and time.monotonic() >= deadline:
                return records, False
            picked = state >> picked_shift
            onboard = (state >> open_shift) & all_requests
            last = state & node_mask
            row = dist[last]
            new_path = path << width
            base_state = state ^ last
            open_load = 0
            open_scan = onboard
            earliest_delivery = None
            while open_scan:
                bit = open_scan & -open_scan
                index = bit.bit_length() - 1
                open_scan ^= bit
                open_load += loads[index]
                delivery = index + n + 1
                earliest_delivery = delivery
                start = departure + row[delivery]
                if start < early[delivery]:
                    start = early[delivery]
                if start > late[delivery] + epsilon:
                    continue
                after = to_distance(to_seconds(start) + service[delivery]) if service[delivery] else start
                new_state = (base_state ^ (bit << open_shift)) | delivery
                old = following.get(new_state)
                if old is None or after < old[0]:
                    following[new_state] = (after, new_path | delivery)
            if not onboard and picked:
                finish = max(return_early, departure + row[end])
                if finish <= return_late + epsilon:
                    score = reward[picked] - fixed - rate * to_seconds(finish)
                    if score > 0 and (picked not in records or score > records[picked][0]):
                        records[picked] = (score, path)
            if open_load >= capacity:
                continue
            available = all_requests ^ picked
            limits = pickup_limits[last]
            while available:
                bit = available & -available
                available ^= bit
                index = bit.bit_length() - 1
                if departure > limits[index] + epsilon:
                    continue
                pickup, delivery, _, load, earliest, _, duration = pickup_data[index]
                if open_load + load > capacity:
                    continue
                start = departure + row[pickup]
                if start < earliest:
                    start = earliest
                if duration:
                    band = bisect.bisect_right(accum, start) - 1
                    after = start + duration * speeds[band]
                    if band + 1 < len(accum) and after > accum[band+1]:
                        after = to_distance(bands[band] + (start - accum[band]) / speeds[band] + duration)
                else:
                    after = start
                if metric:
                    reach_delivery = max(early[delivery], after + dist[pickup][delivery])
                    if reach_delivery > late[delivery] + epsilon:
                        continue
                    if onboard and capacity == 2 and service_zero_deliveries:
                        other = earliest_delivery
                        reach_other = max(early[other], after + dist[pickup][other])
                        if reach_other > late[other] + epsilon:
                            continue
                        if (reach_other + dist[other][delivery] > late[delivery] + epsilon and
                                reach_delivery + dist[delivery][other] > late[other] + epsilon):
                            continue
                new_picked = picked | bit
                new_state = (base_state | (bit << open_shift) | (bit << picked_shift) | pickup)
                old = following.get(new_state)
                if old is None or after < old[0]:
                    following[new_state] = (after, new_path | pickup)
                    if new_picked not in reward:
                        reward[new_picked] = reward[picked] + instance.rewards[index]
        layers = following
        remaining = len(layers)
        now = time.monotonic()
        if now >= next_checkpoint:
            checkpoint(records, min(deadline, now + 2.0))
            next_checkpoint = now + 20.0
        if now >= deadline:
            return records, not remaining
    return records, not remaining


def unpack(path, end):
    width = end.bit_length()
    mask = (1 << width) - 1
    reversed_nodes = [end]
    while path:
        reversed_nodes.append(path & mask)
        path >>= width
    reversed_nodes.append(0)
    return reversed_nodes[::-1]


def main():
    start = time.monotonic()
    budget = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3599'))
    deadline = start + max(0, budget - 5)
    input_path, output_path = map(Path, sys.argv[1:3])
    raw = input_path.read_bytes()
    data = json.loads(raw)
    instance = Instance(data)
    best_score = -math.inf
    digest = hashlib.sha256(raw).hexdigest()

    def export(paths, force=False):
        nonlocal best_score
        routes = []
        accepted = []
        for path in paths:
            if not path:
                continue
            nodes = unpack(path, instance.end)
            starts = instance.schedule(nodes)
            accepted.extend(node for node in nodes if 1 <= node <= instance.n)
            routes.append({'nodes': nodes, 'service_start_seconds': starts,
                           'return_seconds': starts[-1]})
        score = (sum(instance.rewards[node - 1] for node in accepted) - instance.fixed * len(routes)
                 - instance.rate * sum(route['return_seconds'] for route in routes))
        if score <= best_score and not force:
            return
        best_score = score
        result = {'problem_id': data['problem'], 'schema_version': 'benchmark.template.v1',
                  'instance_sha256': digest, 'objective': score,
                  'decisions': {'accepted_requests': sorted(accepted), 'routes': routes}}
        temporary = output_path.with_name(output_path.name + '.tmp')
        temporary.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')
        temporary.replace(output_path)

    def checkpoint(records, selection_deadline):
        chosen, score = choices(records, instance.fleet, instance.n, selection_deadline)
        if score > best_score - 1e-8:
            export([records[mask][1] for mask in chosen])

    export([])
    records, complete = enumerate_routes(instance, deadline, checkpoint)
    checkpoint(records, start + max(0, budget - 1))
    print(f'{len(records) - 1} profitable route subsets; '
          f'{"complete enumeration" if complete else "time-limited enumeration"}; '
          f'objective {best_score:.9f}', file=sys.stderr)


if __name__ == '__main__':
    main()
