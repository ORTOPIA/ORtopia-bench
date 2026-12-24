"""Exact binary variable elimination for the block-chain charging instance."""

import base64
import io
import json
import os
import sys
import time
from functools import lru_cache
from pathlib import Path

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'

import numpy as np
from scipy.special import ndtr


BLOCK = 20
PREV = BLOCK
NEXT = BLOCK + 1
BOUNDARY = (PREV, 0, BLOCK - 1, NEXT)
STATES = np.arange(16, dtype=np.intp)


def road_tables(data, instance):
    """Solve the monotone scalar probit equilibrium for each route set."""
    free = data['free'].astype(float)
    ev = data['ev'].astype(float)
    gas = data['gas'].astype(float)
    length = data['length'].astype(float)
    risk_distance = instance['risk_probability'] * instance['range_uniform_upper_km']
    if not (np.all(length.max(axis=-1) <= risk_distance)
            and np.all(length.sum(axis=-1) > risk_distance)):
        raise ValueError('Expected two routes each requiring exactly one stop')
    deviation = instance['perception_scale'] * np.sqrt(np.sum(free ** 2, axis=(1, 2)))
    kappa = 0.15 * free / data['cap'].astype(float) ** 4
    poisson_coeff = 6 * kappa * data['centre'].astype(float) ** 2

    def times(flow):
        volume = flow[..., None]
        return free + kappa * volume ** 4 + poisson_coeff * volume

    road = np.full((ev.size, 4), np.inf)
    ev_left = np.zeros_like(road)
    ev_right = np.zeros_like(road)
    for status in (1, 2, 3):
        if status == 3:
            fixed = np.zeros((ev.size, 2))
            variable = gas + ev
        else:
            fixed = np.zeros((ev.size, 2))
            fixed[:, status - 1] = ev
            variable = gas

        def loads(share):
            return fixed + variable[:, None] * np.column_stack((share, 1 - share))

        lo = np.zeros(ev.size)
        hi = np.ones(ev.size)
        for _ in range(53):
            mid = (lo + hi) * 0.5
            route_time = times(loads(mid)).sum(axis=2)
            predicted = ndtr((route_time[:, 1] - route_time[:, 0]) / deviation)
            move_up = predicted > mid
            lo = np.where(move_up, mid, lo)
            hi = np.where(move_up, hi, mid)
        share = (lo + hi) * 0.5
        flow = loads(share)
        link_time = times(flow)
        gas_flow = gas[:, None] * np.column_stack((share, 1 - share))
        road[:, status] = (
            instance['value_of_time'] * (flow * link_time.sum(axis=2)).sum(axis=1)
            + instance['co_unit_cost'] * (gas_flow[..., None] * 11.063927 * link_time
                * np.exp(0.008493 * length / link_time)).sum(axis=(1, 2))
        )
        ev_left[:, status] = ev * share if status == 3 else fixed[:, 0]
        ev_right[:, status] = ev * (1 - share) if status == 3 else fixed[:, 1]
    return road, ev_left, ev_right


def queue_cost(arrival, service, chargers):
    """Total customer time at a site, including service, for a fixed count."""
    slack = chargers * service - arrival
    with np.errstate(divide='ignore', invalid='ignore', over='ignore'):
        if chargers == 1:
            wait_mass = arrival ** 2 / (slack * service)
        elif chargers == 2:
            wait_mass = arrival ** 3 / (slack * service * (2 * service + arrival))
        else:
            raise ValueError('Unsupported charger count')
    return np.where(slack > 0, arrival / service + wait_mass, np.inf)


def site_tables(data, instance, ev_left, ev_right):
    """Minimize the charger count locally for every tuple of neighbor bits."""
    left, right, profile = (data[key] for key in ('left', 'right', 'profile'))
    size = instance['sites']
    degrees = np.bincount(left, minlength=size) + np.bincount(right, minlength=size)
    if degrees.max() > 3:
        raise ValueError('Expected site degree at most three')
    source = np.concatenate((left, right))
    target = np.concatenate((right, left))
    order = np.argsort(source, kind='stable')
    bases = np.cumsum(degrees) - degrees
    sorted_source = source[order]
    slots = np.arange(order.size) - bases[sorted_source]
    neighbors = np.full((size, 3), -1, dtype=np.int32)
    neighbors[sorted_source, slots] = target[order]
    full = np.zeros((size, 3))
    split = np.zeros_like(full)
    full[sorted_source, slots] = np.concatenate((ev_left[profile, 1], ev_right[profile, 2]))[order]
    split[sorted_source, slots] = np.concatenate((ev_left[profile, 3], ev_right[profile, 3]))[order]
    costs = np.empty((size, 8))
    counts = np.empty((size, 8), dtype=np.uint8)
    fixed = data['fixed_cents'] / instance['cost_units_per_currency']
    unit = data['unit_cents'] / instance['cost_units_per_currency']
    service = data['mu'].astype(float)
    value = instance['value_of_time']
    for mask in range(8):
        load = sum((split if mask & (1 << slot) else full)[:, slot] for slot in range(3))
        one = fixed + unit + value * queue_cost(load, service, 1)
        two = fixed + 2 * unit + value * queue_cost(load, service, 2)
        costs[:, mask] = np.minimum(one, two)
        counts[:, mask] = np.where(one <= two, 1, 2)
    return neighbors, degrees, costs, counts


def neighbor_masks(opened, neighbors):
    mask = np.zeros(opened.size, dtype=np.uint8)
    for slot in range(neighbors.shape[1]):
        ids = neighbors[:, slot]
        mask |= ((ids >= 0) & opened[ids]).astype(np.uint8) << slot
    return mask


def evaluate(opened, neighbors, counts, data, instance, road, ev_left, ev_right):
    """Compute a score and check capacity directly from the exported counts."""
    mask = neighbor_masks(opened, neighbors)
    chargers = np.where(opened, counts[np.arange(opened.size), mask], 0).astype(np.uint8)
    left, right, profile = (data[key] for key in ('left', 'right', 'profile'))
    status = opened[left].astype(np.uint8) + 2 * opened[right]
    arrival = np.bincount(left, ev_left[profile, status], minlength=opened.size)
    arrival += np.bincount(right, ev_right[profile, status], minlength=opened.size)
    if np.any(status == 0) or np.any(arrival[~opened] != 0):
        raise ValueError('A trip lacks its required station')
    if np.any(arrival[opened] >= chargers[opened] * data['mu'][opened]):
        raise ValueError('An open station is unstable')
    total = float(road[profile, status].sum())
    construction = data['fixed_cents'][opened].sum(dtype=np.int64)
    construction += np.dot(chargers[opened].astype(np.int64), data['unit_cents'][opened].astype(np.int64))
    total += construction / instance['cost_units_per_currency']
    for count in (1, 2):
        use = chargers == count
        total += instance['value_of_time'] * queue_cost(arrival[use], data['mu'][use], count).sum()
    return chargers, float(total)


def export(path, chargers, objective):
    buffer = io.BytesIO()
    np.savez_compressed(buffer, chargers=chargers)
    obj = {'npz_base64': base64.b64encode(buffer.getvalue()).decode('ascii'), 'objective': objective}
    temp = path.with_name(path.name + '.tmp')
    with temp.open('w') as output:
        json.dump(obj, output, allow_nan=False, separators=(',', ':'))
    temp.replace(path)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@lru_cache(maxsize=None)
def shape_for(axes, placement):
    return tuple(2 if placement & (1 << index) else 1 for index in range(axes))


def expand(array, scope, combined):
    if scope == combined:
        return array
    placement = 0
    for axis, var in enumerate(combined):
        if scope & (1 << var):
            placement |= 1 << axis
    return array.reshape(shape_for(len(combined), placement))


@lru_cache(maxsize=None)
def site_permutation(degree, order):
    return np.argsort(order), np.array(list(range(1 << degree)), dtype=np.intp).reshape((2,) * degree, order='F')


def solve_block(start, total_sites, neighbors, degrees, costs, road_factors):
    """Eliminate 18 internal variables, preserving the four boundary bits."""
    buckets = [dict() for _ in range(BLOCK + 2)]
    graph = [0] * (BLOCK + 2)
    factor_id = 0

    def insert(scope, array):
        nonlocal factor_id
        for var in bits(scope):
            buckets[var][factor_id] = (scope, array)
            graph[var] |= scope ^ (1 << var)
        factor_id += 1

    def local(index):
        if index == start - 1:
            return PREV
        if index == start + BLOCK:
            return NEXT
        if not start <= index < start + BLOCK:
            raise ValueError('Edge spans more than one block boundary')
        return index - start

    for center in range(BLOCK):
        site = start + center
        degree = int(degrees[site])
        near = tuple(local(int(nearby)) for nearby in neighbors[site, :degree])
        order = (center,) + near
        scope = sum(1 << var for var in order)
        ranking = tuple(sorted(range(len(order)), key=order.__getitem__))
        _, lookup = site_permutation(degree, ranking)
        array = np.zeros((2,) * (degree + 1))
        array[1] = costs[site, lookup]
        insert(scope, array.transpose(ranking))

    for source, target, table in road_factors:
        local_source, local_target = local(int(source)), local(int(target))
        scope = (1 << local_source) | (1 << local_target)
        insert(scope, table if local_source < local_target else table.T)

    remaining = list(range(1, BLOCK - 1))
    trace = []
    while remaining:
        chosen = min(remaining, key=lambda var: graph[var].bit_count())
        remaining.remove(chosen)
        chosen_bit = 1 << chosen
        combined = graph[chosen] | chosen_bit
        axis_ids = tuple(bits(combined))
        accum = None
        for identifier, (scope, table) in buckets[chosen].items():
            shaped = expand(table, scope, axis_ids)
            accum = shaped.copy() if accum is None else accum + shaped
            for involved in bits(scope ^ chosen_bit):
                del buckets[involved][identifier]
        buckets[chosen].clear()
        axis = axis_ids.index(chosen)
        ordered = np.moveaxis(accum, axis, 0)
        keep = combined ^ chosen_bit
        near = axis_ids[:axis] + axis_ids[axis + 1:]
        trace.append((chosen, near, ordered[1] < ordered[0]))
        for var in near:
            graph[var] ^= chosen_bit
        insert(keep, np.minimum(ordered[0], ordered[1]))

    last_factors = {}
    for var in BOUNDARY:
        last_factors.update(buckets[var])
    sorted_boundary = tuple(sorted(BOUNDARY))
    transfer = np.zeros((2, 2, 2, 2))
    for scope, table in last_factors.values():
        transfer += expand(table, scope, sorted_boundary)
    transfer = transfer.transpose(tuple(sorted_boundary.index(var) for var in BOUNDARY)).reshape(4, 4)
    assignments = [None] * (BLOCK + 2)
    for axis, var in enumerate(BOUNDARY):
        assignments[var] = (STATES >> (3 - axis)) & 1
    for var, near, choices in reversed(trace):
        assignments[var] = choices[tuple(assignments[other] for other in near)].astype(np.intp)
    packed = np.zeros(16, dtype=np.uint32)
    for var in range(BLOCK):
        packed |= assignments[var].astype(np.uint32) << var
    return transfer, packed


def optimize(left, right, profile, road, neighbors, degrees, costs, baseline, deadline):
    size = baseline.size
    if size % BLOCK or np.any((left // BLOCK != right // BLOCK)
                              & ((right != left + 1) | (right % BLOCK != 0))):
        raise ValueError('Expected the supplied chain of 20-site blocks')
    if not np.all(left < right):
        raise ValueError('Unexpected orientation')
    num_blocks = size // BLOCK
    order = np.argsort(left // BLOCK, kind='stable')
    starts = np.searchsorted(left[order] // BLOCK, np.arange(num_blocks + 1))
    endpoints = list(zip(left[order].tolist(), right[order].tolist(), profile[order].tolist()))
    per_profile = road[:, [0, 2, 1, 3]].reshape(-1, 2, 2)
    endpoints = [(source, target, per_profile[kind]) for source, target, kind in endpoints]
    parents = np.empty((num_blocks, 4), dtype=np.uint8)
    choices = np.empty((num_blocks, 4), dtype=np.uint32)
    prior = np.array([0, 0, np.inf, np.inf])
    outgoing = np.arange(4)
    completed = 0
    for block in range(num_blocks):
        if block % 32 == 0 and time.monotonic() >= deadline:
            break
        start = block * BLOCK
        transfer, packed = solve_block(start, size, neighbors, degrees, costs,
                                       endpoints[starts[block]:starts[block + 1]])
        values = prior[:, None] + transfer
        parent = values.argmin(axis=0)
        prior = values[parent, outgoing]
        parents[block] = parent
        choices[block] = packed[4 * parent + outgoing]
        completed += 1
        if completed % 10000 == 0:
            print(f'Optimized {completed:,}/{num_blocks:,} blocks', file=sys.stderr, flush=True)
    if not completed:
        return baseline, completed, np.nan
    end = completed * BLOCK
    if completed == num_blocks:
        state = 0 if prior[0] <= prior[2] else 2
    else:
        state = 2 * int(baseline[end - 1]) + int(baseline[end])
    if not np.isfinite(prior[state]):
        raise ValueError('No feasible block-chain deployment')
    score = float(prior[state]) if completed == num_blocks else np.nan
    masks = np.empty(completed, dtype=np.uint32)
    for block in range(completed - 1, -1, -1):
        masks[block] = choices[block, state]
        state = parents[block, state]
    opened = baseline.copy()
    opened[:end] = ((masks[:, None] >> np.arange(BLOCK, dtype=np.uint32)) & 1).reshape(-1)
    return opened, completed, score


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = started + seconds - min(15, max(3, seconds * 0.1))
    instance_path, output_path = map(Path, sys.argv[1:])
    instance = json.loads(instance_path.read_text())
    with np.load(instance_path.parent / instance['data_file'], allow_pickle=False) as archive:
        data = {key: archive[key] for key in archive.files}
    road, ev_left, ev_right = road_tables(data, instance)
    neighbors, degrees, costs, counts = site_tables(data, instance, ev_left, ev_right)
    baseline = np.ones(instance['sites'], dtype=bool)
    while True:
        mask = neighbor_masks(baseline, neighbors)
        unstable = baseline & ~np.isfinite(costs[np.arange(baseline.size), mask])
        if not np.any(unstable):
            break
        baseline[unstable] = False
    chargers, objective = evaluate(baseline, neighbors, counts, data, instance, road, ev_left, ev_right)
    export(output_path, chargers, objective)
    print(f'Feasible initial objective: {objective:.9f}', file=sys.stderr, flush=True)
    opened, completed, optimum = optimize(data['left'], data['right'], data['profile'], road,
                                           neighbors, degrees, costs, baseline, deadline)
    chargers, objective = evaluate(opened, neighbors, counts, data, instance, road, ev_left, ev_right)
    if np.isfinite(optimum) and not np.isclose(optimum, objective, rtol=1e-11, atol=1e-6):
        raise ValueError(f'DP objective {optimum} differs from evaluated objective {objective}')
    export(output_path, chargers, objective)
    print(f'Final objective: {objective:.9f}; optimized {completed:,} blocks; '
          f'elapsed {time.monotonic() - started:.2f}s', file=sys.stderr, flush=True)


if __name__ == '__main__':
    main()
