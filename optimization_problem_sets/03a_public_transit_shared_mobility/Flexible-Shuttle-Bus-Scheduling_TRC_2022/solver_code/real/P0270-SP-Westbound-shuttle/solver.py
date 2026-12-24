import hashlib
import json
import os
import sys
import time

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '2'
import numpy as np


def solve(path, output, deadline):
    raw = open(path, 'rb').read()
    data = json.loads(raw)
    groups = data['groups']
    vehicles = data['vehicles']
    stops = data['stops']
    now = data['now']
    window = data['start_window']
    big_m = data['big_M']
    turnaround = data['turnaround']
    waiting_weight, ride_weight, trip_weight = data['weights']
    assert len(vehicles) == 3 and data['trips'] == 2 and waiting_weight >= ride_weight >= 0
    new_groups = [idx for idx, group in enumerate(groups) if group['boarded'] is None]
    size = 1 << len(new_groups)
    full = size - 1
    masks = np.arange(size, dtype=np.int32)
    selected = ((masks[:, None] >> np.arange(len(new_groups), dtype=np.int32)) & 1).astype(np.int32)
    origins = np.array([group['origin'] for group in groups])
    destinations = np.array([group['destination'] for group in groups])
    counts = np.array([group['count'] for group in groups])
    desired = np.array([group['desired'] for group in groups])
    boardings = np.zeros((len(groups), stops), dtype=np.int32)
    alightings = np.zeros_like(boardings)
    boardings[np.arange(len(groups)), origins] = counts
    alightings[np.arange(len(groups)), destinations] = counts
    new_boards = selected @ boardings[new_groups]
    new_alights = selected @ alightings[new_groups]
    zero = np.zeros(size)
    pickups = np.zeros((size, stops))
    for bit, group in enumerate(new_groups):
        idx = origins[group]
        pickups[:, idx] = np.maximum(pickups[:, idx], selected[:, bit] * desired[group])
    new_constant = selected @ (waiting_weight * counts[new_groups] * desired[new_groups])
    min_travel = np.array(data['segment_metres']) / data['max_mps']
    max_travel = np.array(data['segment_metres']) / data['min_mps']

    def schedules(vehicle_id, trip_id):
        vehicle = vehicles[vehicle_id]
        mode = vehicle['mode'] if trip_id == 0 else 'idle'
        ongoing = mode != 'idle'
        route_start = vehicle['index'] if ongoing else 0
        fixed = [idx for idx, group in enumerate(groups) if group['boarded'] is not None
                 and group['boarded'][:2] == [vehicle_id, trip_id]]
        all_boards = new_boards + boardings[fixed].sum(axis=0)
        all_alights = new_alights + alightings[fixed].sum(axis=0)
        loads = np.cumsum(all_boards - all_alights, axis=1)
        feasible = (loads[:, route_start:] <= vehicle['capacity']).all(axis=1)
        for bit, group in enumerate(new_groups):
            if origins[group] < route_start:
                feasible &= selected[:, bit] == 0
        minimum_dwell = np.maximum(new_boards * data['boarding'], all_alights * data['alighting'])
        maximum_dwell = np.minimum(data['max_dwell'], big_m * (new_boards + all_alights))
        if mode == 'dwelling':
            minimum_dwell[:, route_start] = np.maximum(all_boards[:, route_start] * data['boarding'],
                                                       all_alights[:, route_start] * data['alighting'])
            maximum_dwell[:, route_start] = data['max_dwell']
        feasible &= (minimum_dwell[:, route_start:] <= maximum_dwell[:, route_start:]).all(axis=1)
        length = 2 * (stops - route_start)
        lower = np.zeros((size, length))
        upper = np.full((size, length), np.inf)
        lower[:, ::2] = pickups[:, route_start:]
        for group in fixed:
            idx = 2 * (destinations[group] - route_start)
            assert idx >= 0
            lower[:, idx] = np.maximum(lower[:, idx], now)
        if mode == 'dwelling':
            lower[:, 0] = np.maximum(lower[:, 0], vehicle['arrived'])
            upper[:, 0] = vehicle['arrived']
            lower[:, 1] = now
        elif mode == 'travelling':
            lower[:, 0] = np.maximum(lower[:, 0], now + vehicle['remaining'] / data['max_mps'])
            upper[:, 0] = now + vehicle['remaining'] / data['min_mps']
        else:
            earliest = now
            if trip_id == 0:
                earliest = max(earliest, vehicle['last_terminal'] + turnaround)
            lower[:, 0] = np.maximum(lower[:, 0], earliest)
            if trip_id == 0:
                upper[1:, 0] = now + window
            else:
                upper[1 if not fixed else 0:, 0] = now + window
        fast = np.zeros_like(lower)
        slow = np.zeros_like(lower)
        fast[:, 1::2] = minimum_dwell[:, route_start:]
        slow[:, 1::2] = maximum_dwell[:, route_start:]
        fast[:, 2::2] = min_travel[route_start:]
        slow[:, 2::2] = max_travel[route_start:]
        np.cumsum(fast, axis=1, out=fast)
        np.cumsum(slow, axis=1, out=slow)
        forward = np.maximum.accumulate(lower - fast, axis=1) + fast
        backward = np.maximum.accumulate((lower - slow)[:, ::-1], axis=1)[:, ::-1] + slow
        schedule = np.maximum(forward, backward)
        feasible &= (schedule <= upper + 1e-9).all(axis=1)
        used = (masks != 0) | bool(fixed) | ongoing
        coeff = (waiting_weight - ride_weight) * new_boards + ride_weight * all_alights
        constant = used * (trip_weight * vehicle['vehicle_trip_cost']) - new_constant
        constant -= ride_weight * sum(counts[idx] * groups[idx]['boarded'][2] for idx in fixed)
        arrival = schedule[:, ::2]
        score = np.einsum('ij,ij->i', coeff[:, route_start:], arrival) + constant
        score[~feasible] = np.inf
        return schedule, fast, coeff, constant, score, fixed, route_start

    firsts = [schedules(idx, 0) for idx in range(len(vehicles))]
    seconds = [schedules(idx, 1) for idx in range(len(vehicles))]
    half = len(new_groups) // 2

    def small_subsets(bits):
        result = [np.array([0], dtype=np.int32)]
        for mask in range(1, 1 << bits):
            bit = mask & -mask
            tail = result[mask ^ bit]
            result.append(np.concatenate((tail, tail | bit)))
        return result

    low_subsets = small_subsets(half)
    high_subsets = [arr << half for arr in small_subsets(len(new_groups) - half)]
    low_mask = (1 << half) - 1

    def submasks(mask):
        return (high_subsets[mask >> half][:, None] | low_subsets[mask & low_mask]).ravel()

    def export(split):
        trips = []
        times = [None] * len(groups)
        trip_cost = 0
        for vid, (first_mask, second_mask) in enumerate(split):
            row = []
            earliest = 0
            for tid, (mask, table) in enumerate(zip((first_mask, second_mask), (firsts[vid], seconds[vid]))):
                schedule, fast, _, _, _, fixed, route_start = table
                values = np.maximum(schedule[mask], earliest + fast[mask]) if tid else schedule[mask]
                arrival = np.zeros(stops)
                departure = np.zeros(stops)
                arrival[route_start:] = values[::2]
                departure[route_start:] = values[1::2]
                passengers = sorted(fixed + [group for bit, group in enumerate(new_groups) if mask & (1 << bit)])
                used = bool(passengers) or tid == 0 and vehicles[vid]['mode'] != 'idle'
                if used:
                    trip_cost += vehicles[vid]['vehicle_trip_cost']
                for group in passengers:
                    boarded = groups[group]['boarded']
                    if boarded and origins[group] < route_start:
                        arrival[origins[group]] = boarded[2]
                        departure[origins[group]] = boarded[2]
                    times[group] = {'group': group,
                                    'origin_arrival': float(boarded[2] if boarded else arrival[origins[group]]),
                                    'destination_arrival': float(arrival[destinations[group]])}
                row.append({'used': used, 'passengers': passengers,
                            'arrival': arrival.tolist(), 'departure': departure.tolist()})
                earliest = departure[-1] + turnaround
            trips.append(row)
        waits = sum(counts[idx] * (times[idx]['origin_arrival'] - desired[idx]) for idx in new_groups)
        ride = sum(counts[idx] * (item['destination_arrival'] - item['origin_arrival']) for idx, item in enumerate(times))
        objective = waiting_weight * waits + ride_weight * ride + trip_weight * trip_cost
        decisions = {'trips': trips, 'group_times': times,
                     'waiting_upper_record': float(max(times[idx]['origin_arrival'] - desired[idx] for idx in new_groups)),
                     'objective': float(objective), 'objective_components': {'waiting_person_seconds': float(waits),
                                                                         'onboard_person_seconds': float(ride),
                                                                         'trip_cost': trip_cost}}
        times_array = [value for row in trips for trip in row for kind in ('arrival', 'departure') for value in trip[kind]]
        assert max(times_array) <= big_m and min(times_array) >= 0
        document = {'problem_id': data['topic'], 'schema_version': 'benchmark.template.v1',
                    'instance_sha256': hashlib.sha256(raw).hexdigest(), 'decisions': decisions}
        with open(output + '.tmp', 'w') as handle:
            json.dump(document, handle, indent=2)
        os.replace(output + '.tmp', output)
        return objective

    costs = []
    choices = []
    for vid in range(len(vehicles)):
        first_schedule, _, _, _, first_score, first_fixed, _ = firsts[vid]
        second_schedule, second_fast, second_coeff, second_const, second_score, second_fixed, _ = seconds[vid]
        assert not second_fixed
        arrivals = second_schedule[:, ::2].copy()
        lower_offsets = second_fast[:, ::2].copy()
        best = np.full(size, np.inf)
        best_first = np.zeros(size, dtype=np.int32)
        idle = vehicles[vid]['mode'] == 'idle'
        for first in np.flatnonzero(np.isfinite(first_score)):
            if (first == 0 and idle and not first_fixed):
                second_set = masks[:1]
            else:
                second_set = submasks(full ^ first)
            release = first_schedule[first, -1] + turnaround
            if release > now + window:
                second_set = second_set[second_set == 0]
            second_set = second_set[np.isfinite(second_score[second_set])]
            joined = first | second_set
            lower_bound = first_score[first] + second_score[second_set]
            second_set = second_set[lower_bound < best[joined] - 1e-9]
            joined = first | second_set
            updated_arrivals = np.maximum(arrivals[second_set], release + lower_offsets[second_set])
            total = first_score[first] + second_const[second_set] + np.einsum('ij,ij->i', second_coeff[second_set], updated_arrivals)
            improve = total < best[joined] - 1e-9
            best[joined[improve]] = total[improve]
            best_first[joined[improve]] = first
        costs.append(best)
        choices.append(best_first)

    best_score = np.inf
    for first_mask in np.flatnonzero(np.isfinite(costs[0])):
        available = full ^ first_mask
        middle = submasks(available)
        last = available ^ middle
        scores = costs[0][first_mask] + costs[1][middle] + costs[2][last]
        argmin = np.argmin(scores)
        if scores[argmin] < best_score:
            best_score = scores[argmin]
            union = (first_mask, middle[argmin], last[argmin])
            split = [(int(choices[vid][mask]), int(mask ^ choices[vid][mask])) for vid, mask in enumerate(union)]
            objective = export(split)
            assert abs(objective - best_score) < 1e-5
        if time.monotonic() >= deadline and np.isfinite(best_score):
            print(f'Feasible objective: {best_score:g}')
            return
    if not np.isfinite(best_score):
        raise RuntimeError('No feasible shuttle schedule was found')
    print(f'Optimal objective: {best_score:g}')


if __name__ == '__main__':
    seconds_left = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3500'))
    solve(sys.argv[1], sys.argv[2], time.monotonic() + max(0, seconds_left - 2))
