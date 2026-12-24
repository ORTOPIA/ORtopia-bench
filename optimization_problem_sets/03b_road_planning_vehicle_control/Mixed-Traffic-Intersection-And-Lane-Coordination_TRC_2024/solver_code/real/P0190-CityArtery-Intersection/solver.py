#!/usr/bin/env python3
"""Exact finite-pattern optimization for the assigned intersection layout."""

import hashlib
import itertools
import json
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def centi(value):
    return Fraction(value, 100)


def earliest_arrival(car, params):
    distance, speed = centi(car['D']), centi(car['v'])
    limit, crossing = centi(params['speed']), centi(params['pass_speed'])
    accel, decel = Fraction(params['accel']), Fraction(params['decel'])
    accel_dist = (limit**2 - speed**2) / (2 * accel)
    decel_dist = (limit**2 - crossing**2) / (2 * decel)
    if distance >= accel_dist + decel_dist:
        return ((distance - accel_dist - decel_dist) / limit
                + (limit - speed) / accel + (limit - crossing) / decel)
    if car['cav']:
        return distance / centi(params['CAV_mean'])
    return distance / max(centi(params['OV_mean']), speed)


def lane_options(vehicles, signal, params):
    """Return admissible final lanes and original destination gap of each change."""
    lane_vehicles = defaultdict(list)
    for index, car in enumerate(vehicles):
        lane_vehicles[car['i'], car['j']].append(index)

    def longitudinal(index):
        return vehicles[index]['D'], index

    for indices in lane_vehicles.values():
        indices.sort(key=longitudinal)

    options, requested, gaps = [], [], {}
    base_clearance = Fraction(params['dv']) + Fraction(params['dg'])
    twice_braking = 2 * Fraction(params['decel'])
    desired_headway = Fraction(params['desired'])
    for index, car in enumerate(vehicles):
        lane, arm = car['j'], car['i']
        options.append([lane])
        if centi(car['D']) <= params['CNL']:
            continue
        if not car['cav']:
            if car['vl'] > 0 and car['lat'] >= 20:
                options[index] = [lane + 1]
            elif car['vl'] < 0 and car['lat'] <= -20:
                options[index] = [lane - 1]
            if not 1 <= options[index][0] <= len(signal[arm]):
                raise ValueError('Observed ordinary action exceeds road edge')
        elif car['v'] < params['tlc']:
            continue
        targets = car['target']
        for candidate in (lane - 1, lane + 1):
            if not 1 <= candidate <= len(signal[arm]):
                continue
            if car['cav']:
                if not targets:
                    continue
                current_distance = min(abs(lane - target) for target in targets)
                candidate_distance = min(abs(candidate - target) for target in targets)
                if not (candidate in targets or candidate_distance < current_distance):
                    continue
            elif candidate not in options[index]:
                continue

            indices = lane_vehicles[arm, candidate]
            slot = sum(longitudinal(other) < longitudinal(index) for other in indices)
            gap = arm, candidate, slot
            if not car['cav']:
                gaps[index, candidate] = gap
                continue

            own_speed = centi(car['v'])
            desired = base_clearance + desired_headway * own_speed
            safe = True
            for offset, sign in ((-1, 1), (0, -1)):
                position = slot + offset
                if 0 <= position < len(indices):
                    neighbor = vehicles[indices[position]]
                    separation = sign * centi(car['D'] - neighbor['D'])
                    braking = (base_clearance + sign *
                               (own_speed**2 - centi(neighbor['v'])**2) / twice_braking)
                    if separation < max(braking, desired):
                        safe = False
                        break
            if safe:
                options[index].append(candidate)
                gaps[index, candidate] = gap
                if (lane < min(targets) and candidate > lane
                        or lane > max(targets) and candidate < lane):
                    requested.append((index, candidate))

    priority = {}
    for index, candidate in sorted(gaps, key=lambda item: longitudinal(item[0])):
        priority.setdefault(gaps[index, candidate], index)
    for index, candidate in requested:
        if priority[gaps[index, candidate]] == index:
            options[index] = [candidate]
    return options, gaps


def least_schedule(node_count, edges):
    """Least nonnegative solution of target >= source + weight, node 0 fixed at zero."""
    values = [0] * node_count
    for _ in range(node_count):
        changed = False
        for origin, target, weight in edges:
            bound = values[origin] + weight
            if bound > values[target]:
                if target == 0:
                    return None
                values[target] = bound
                changed = True
        if not changed:
            return values
    return None


def solve(instance, deadline):
    """Enumerate lane actions and green prefixes; solve each pattern by longest paths."""
    vehicles, signal, params = (instance[key] for key in ('vehicles', 'signal', 'params'))
    green = set(instance['green'])
    if green != {1, 5}:
        raise ValueError('This trial model requires the first phase of each ring to be green')

    choices, gap_lookup = lane_options(vehicles, signal, params)
    limit = centi(params['speed'])
    free_times = [centi(car['D']) / limit for car in vehicles]
    dynamics = [max(free, earliest_arrival(car, params))
                for car, free in zip(vehicles, free_times)]
    constants = [Fraction(value) for value in (
        params['discharge'], params['min_phase'], params['max_phase'],
        instance['elapsed'], params['lost'], params['M'])]
    units = math.lcm(*(value.denominator for value in dynamics + free_times + constants))
    headway, phase_min, phase_max, elapsed, lost, large = [int(value * units) for value in constants]
    dynamics = [int(value * units) for value in dynamics]
    free_total = sum(int(value * units) for value in free_times)
    clearing = [centi(car['D']) <= params['clear'] and bool(car['red_entry'])
                for car in vehicles]

    phase_end = [0, 1, 2, 3, 4, 5, 2, 6, 4]
    phase_start = [0, 0, 1, 2, 3, 0, 5, 2, 6]
    cycle_node, vehicle_offset = 4, 7
    phase_edges = []
    for phase in range(1, 9):
        start, end = phase_start[phase], phase_end[phase]
        minimum = max(phase_min, elapsed + lost) if phase in green else phase_min
        phase_edges.extend(((start, end, minimum), (end, start, -phase_max)))
    phase_edges.extend((0, index + vehicle_offset, bound) for index, bound in enumerate(dynamics))

    best, screened, solved = None, 0, 0
    for lanes in itertools.product(*choices):
        if best is not None and time.monotonic() >= deadline:
            break
        screened += 1
        used_gaps = [gap_lookup[index, lane] for index, lane in enumerate(lanes)
                     if (index, lane) in gap_lookup]
        if len(used_gaps) != len(set(used_gaps)):
            continue
        groups = defaultdict(list)
        changes = 0
        for index, (car, lane) in enumerate(zip(vehicles, lanes)):
            groups[car['i'], lane].append(index)
            changes += lane != car['j']
        for indices in groups.values():
            indices.sort(key=lambda index: (vehicles[index]['D'], index))

        edges = phase_edges.copy()
        green_lanes, prefix_choices = [], []
        for (arm, lane), indices in groups.items():
            phase = signal[arm][lane - 1]
            nodes = [index + vehicle_offset for index in indices]
            edges.extend((front, follower, headway) for front, follower in zip(nodes, nodes[1:]))
            if phase in green:
                required_prefix = max((rank + 1 for rank, index in enumerate(indices)
                                       if clearing[index]), default=0)
                green_lanes.append((indices, phase_end[phase]))
                prefix_choices.append(range(len(indices), required_prefix - 1, -1))
            else:
                red_start, red_end = phase_start[phase], phase_end[phase]
                for rank, node in enumerate(nodes):
                    edges.extend(((red_start, node, rank * headway - elapsed),
                                  (node, red_end, elapsed),
                                  (red_end, node, -elapsed - large)))

        for prefixes in itertools.product(*prefix_choices):
            if best is not None and time.monotonic() >= deadline:
                break
            solved += 1
            pattern_edges = edges.copy()
            alpha = [int(forced) for forced in clearing]
            for prefix, (indices, green_end) in zip(prefixes, green_lanes):
                for rank, index in enumerate(indices):
                    node = index + vehicle_offset
                    passes_now = int(rank < prefix)
                    queue = max(0, rank - prefix) * headway
                    alpha[index] = passes_now
                    pattern_edges.extend((
                        (green_end, node, -elapsed - lost - large * passes_now),
                        (node, green_end, elapsed + lost - large * (1 - passes_now)),
                        (node, cycle_node, elapsed - queue - large * (1 - passes_now)),
                        (cycle_node, node, -elapsed + queue - large * passes_now),
                    ))
            schedule = least_schedule(vehicle_offset + len(vehicles), pattern_edges)
            if schedule is None:
                continue
            arrivals = schedule[vehicle_offset:]
            objective = sum(arrivals) - free_total + changes * units
            if best is not None and objective >= best:
                continue
            best = objective
            durations = [schedule[phase_end[phase]] - schedule[phase_start[phase]]
                         for phase in range(1, 9)]
            remaining_red = [0 if phase in green else schedule[phase_start[phase]] - elapsed
                             for phase in range(1, 9)]
            beta = [int(signal[car['i']][lane - 1] not in green)
                    for car, lane in zip(vehicles, lanes)]
            plan = {'t': arrivals, 'theta': durations, 'cycle': schedule[cycle_node],
                    'red': remaining_red, 'alpha': alpha, 'beta': beta, 'lane': list(lanes)}
            common = math.gcd(units, *arrivals, *durations, *remaining_red, plan['cycle'])
            for key in ('t', 'theta', 'red'):
                plan[key] = [value // common for value in plan[key]]
            plan['cycle'] //= common
            yield Fraction(objective, units), {'units': units // common, 'plan': plan}
    print(f'Examined {screened} lane assignments and solved {solved} passage patterns.', file=sys.stderr)


def main():
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    reserve = min(5.0, max(0.1, seconds_left * 0.05))
    deadline = time.monotonic() + max(0, seconds_left - reserve)
    instance_path, output_path = map(Path, sys.argv[1:])
    raw = instance_path.read_bytes()
    instance = json.loads(raw)
    metadata = {
        'schema_version': 'benchmark.template.v1',
        'problem_id': instance['topic'],
        'instance_sha256': hashlib.sha256(raw).hexdigest(),
    }
    found = False
    pending_path = output_path.with_name(output_path.name + '.tmp')
    for objective, original in solve(instance, deadline):
        result = dict(metadata, objective=float(objective), decisions={'original': original})
        pending_path.write_text(json.dumps(result, separators=(',', ':')) + '\n', encoding='utf-8')
        os.replace(pending_path, output_path)
        print(f'Incumbent objective: {float(objective):.10f}', file=sys.stderr)
        found = True
    if not found:
        raise RuntimeError('No feasible schedule found')


if __name__ == '__main__':
    main()
