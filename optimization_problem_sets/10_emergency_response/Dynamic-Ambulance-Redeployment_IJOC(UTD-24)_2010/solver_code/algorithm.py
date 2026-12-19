import hashlib
import json
import math
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from random import Random

import numpy as np


TICKS = 4
RATE_SCALE = 512
DISCOUNT_SCALE = 2 ** 17
VALUE_SCALE = 2 ** 41
TIERS = {'small': (100, 3), 'medium': (10000, 4), 'large': (1000000, 3)}


def make_instance(base, instance_id, seed, target):
    tier, suffix = instance_id.split('_')
    threshold, cases = TIERS[tier]
    if target != threshold or suffix not in [f'{j:02d}' for j in range(1, cases + 1)]:
        raise ValueError('invalid instance ID or target')
    p = base['parameters']
    initial, laws, arrival = p['initial_state'], p['laws'], p['arrival']
    activity, intensity = laws['activity_durations'], arrival['intensity']
    if (intensity['type'], activity['scene']['type'], activity['hospital']['type'],
            activity['turnout']['type'], laws['transport']['probability']) != (
            'cell_step', 'exponential', 'deterministic', 'deterministic', 1):
        raise ValueError('unsupported strip-family laws')
    priority = laws['call_priority']
    urgent = priority['urgent']
    urgent_prob = math.fsum(priority['probabilities'][name] for name in urgent)
    n = p['fleet_size']
    base_ids, hospital_ids = sorted(p['bases']), sorted(p['hospitals'])
    bases = [p['bases'][name] for name in base_ids]
    hospitals = [p['hospitals'][name] for name in hospital_ids]
    centers = arrival['representatives']
    b, h, z = len(bases), len(hospitals), len(centers)
    free = b * (1 + h)
    approach, transfer = free + z, free + 2 * z
    residual = transfer + h
    speed = p['travel']['feature_time']['speed']
    limit = p['response_threshold']
    if not 0 < limit < 1 / TICKS or p['queue_capacity'] < n + 1:
        raise ValueError('incompatible response threshold or call capacity')

    key = json.dumps([instance_id, str(seed)], separators=(',', ':')).encode('utf-8')
    rng = Random(int.from_bytes(hashlib.sha256(key).digest(), 'big'))
    scene_factor = 1 + (int(suffix) - 1) / 8
    scene_means = [activity['scene']['mean'] * scene_factor]
    scene_means.extend(activity['scene']['mean'] * (scene_factor + rng.randrange(-8, 9) / 128)
                       for _ in range(1, z))

    def travel(origin, destination):
        return math.hypot(origin[0] - destination[0], origin[1] - destination[1]) / speed

    def weight(rate):
        return max(1, round(rate * RATE_SCALE)) if rate > 0 else 0

    positions = list(bases)
    events = [[] for _ in range(residual + 1)]
    hospital_prob = [laws['hospital_selection']['probabilities'][name] for name in hospital_ids]
    for j, point in enumerate(hospitals):
        for k, base_point in enumerate(bases):
            kind = b * (j + 1) + k
            positions.append([(x + y) / 2 for x, y in zip(point, base_point)])
            duration = travel(point, base_point) or 1 / TICKS
            events[kind] = [[weight(1 / duration), k, 0]]
        events[transfer + j] = [[weight(1 / activity['hospital']['value']), ~j, 0]]

    order, late = [], []
    turnout = activity['turnout']['value']
    for zone, point in enumerate(centers):
        distances = [travel(origin, point) for origin in positions]
        response = [distance + (turnout if k < b else 0) for k, distance in enumerate(distances)]
        order.append(sorted(range(free), key=lambda k: (distances[k], k)))
        late.append([int(duration > limit) for duration in response])
        long_trips = [duration for duration in response if duration > limit]
        approach_mean = math.fsum(long_trips) / len(long_trips) if long_trips else 1 / TICKS
        events[approach + zone] = [[weight(1 / approach_mean), free + zone, 1]]
        mean = scene_means[zone] + math.fsum(prob * travel(point, hospital)
                                            for prob, hospital in zip(hospital_prob, hospitals))
        events[free + zone] = [[weight(prob / mean), transfer + j, 0]
                               for j, prob in enumerate(hospital_prob) if prob > 0]

    areas = [math.fsum((right - left) * (top - bottom)
                       for left, bottom, right, top in cell['rectangles'])
             for cell in arrival['subregions']]
    arrivals = [[weight(area * density * mark) for area, density in zip(areas, row)
                 for mark in (1 - urgent_prob, urgent_prob)] for row in intensity['densities']]
    if any(len(row) != 2 * z or min(row) <= 0 for row in arrivals):
        raise ValueError('expected positive strip arrival support')

    event = initial['event']
    call, = [record for record in initial['calls'] if record is not None]
    finish, assigned = event['ambulance'] - 1, call['ambulance'] - 1
    units = initial['ambulances']
    trip = units[assigned]
    if (event['type'] != 'finishes_at_hospital' or call['status'] != 'assigned' or finish == assigned
            or len(units) != n or trip['status'] != 'going_to_scene'
            or units[finish]['status'] != 'transferring_at_hospital'):
        raise ValueError('unexpected initial fleet state')
    zone = centers.index(call['location'])
    due = trip['start_time'] + travel(trip['origin'], trip['destination'])
    delay = due - initial['tau']
    initial_late = int(call['priority'] in urgent and due - call['arrival_time'] > limit)
    events[residual] = [[weight(1 / (delay if delay > 0 else 1 / TICKS)), free + zone, initial_late]]
    remaining = [residual]
    for j, unit in enumerate(units):
        if j not in (finish, assigned):
            if unit['status'] != 'idle_at_base':
                raise ValueError('expected other initial units to be idle')
            remaining.append(bases.index(unit['destination']))

    start_hour = int(initial['tau'])
    steps = int((p['horizon'] - start_hour) * TICKS)
    starts = [int(t * TICKS) for t in intensity['time_starts']]
    if (start_hour != initial['tau'] or steps < 0 or start_hour + steps / TICKS != p['horizon']
            or any(g / TICKS != t for g, t in zip(starts, intensity['time_starts']))):
        raise ValueError('source boundaries must align to the date grid')
    alpha = Fraction(str(p['discount_factor']))
    discount = round(float(alpha) ** (1 / TICKS) * DISCOUNT_SCALE)
    if not 0 < discount < DISCOUNT_SCALE:
        raise ValueError('discount out of range')
    instance = dict(id=instance_id, target=threshold, seed=str(seed), fleet_size=n,
                    queue_capacity=1, source_queue_capacity=p['queue_capacity'], bases=base_ids,
                    hospitals=hospital_ids, base_points=bases, hospital_points=hospitals,
                    centers=centers, steps=steps, start_tick=start_hour * TICKS, ticks_per_hour=TICKS,
                    time_starts=starts, arrivals=arrivals, events=events, free=free, approach=approach,
                    dispatch_order=order, late=late, scene_means=scene_means,
                    initial_remaining=sorted(remaining), initial_hospital=hospitals.index(units[finish]['destination']),
                    response_threshold=limit, discount=discount, discount_scale=DISCOUNT_SCALE,
                    initial_discount=list((alpha ** start_hour).as_integer_ratio()),
                    clock_weight=TICKS * RATE_SCALE)
    first, pending_first, root_return, _, _ = _graph(instance, False)
    rows, pending_rows = _dated_counts(steps, first, pending_first, root_return)
    instance.update(variables=rows + b * pending_rows, constraints=rows + pending_rows,
                    regular_rows=rows, pending_rows=pending_rows, initial_pending_return_tick=root_return)
    if min(instance['variables'], instance['constraints']) < threshold:
        raise ValueError('reachable occupancy formulation below target')
    return instance


def _dated_counts(last, first, pending_first, root_return):
    regular = (last + 1) * len(first) - sum(first)
    # pending_first[0] records the exogenous initial state only.
    pending = 1 + (last + 1) * (len(pending_first) - 1) - sum(pending_first[1:])
    if root_return is not None and root_return <= last:
        pending += last - root_return + 1
    return regular, pending


def _replace(fleet, old, new):
    units = list(fleet)
    units.remove(old)
    if new is not None:
        units.append(new)
    return tuple(sorted(units))


def _graph(instance, store):
    last, n = instance['steps'], instance['fleet_size']
    b, h, z = len(instance['bases']), len(instance['hospitals']), len(instance['centers'])
    free, approach, events = instance['free'], instance['approach'], instance['events']
    order, late = instance['dispatch_order'], instance['late']
    states, first, state_id = [], [], {}
    pending_first, pending_id, choices = [], {}, []
    root_return = None
    open_rows = []
    if store:
        kinds = len(events)
        empty_limit = math.comb(kinds + n - 1, n)
        capacity = empty_limit + 2 * z * math.comb(kinds - free + n - 1, n)
        arrival_to = np.empty((2 * z, empty_limit), dtype=np.int32)
        physical_to = np.zeros((n * h, capacity), dtype=np.int32)
        physical_weight = np.zeros((n * h, capacity), dtype=np.int64)
        charge_weight = np.zeros(capacity, dtype=np.int64)

    def regular(fleet, waiting, tick):
        key = (fleet, waiting)
        index = state_id.get(key)
        if index is None:
            index = len(states)
            state_id[key] = index
            states.append(key)
            first.append(tick)
        return index

    def pending(remaining, hospital, tick):
        nonlocal root_return
        key = (remaining, hospital)
        index = pending_id.get(key)
        if index is None:
            index = len(pending_first)
            pending_id[key] = index
            pending_first.append(tick)
            offset = b * (hospital + 1)
            options = [regular(tuple(sorted(remaining + (offset + j,))), -1, tick) for j in range(b)]
            if store:
                choices.append(options)
        elif index == 0 and tick > 0 and (root_return is None or tick < root_return):
            root_return = tick
        return ~index

    pending(tuple(instance['initial_remaining']), instance['initial_hospital'], 0)
    # Appending same-date regular options during expansion preserves BFS order.
    for index, (fleet, waiting) in enumerate(states):
        tick = first[index] + 1
        crossing = tick > last
        if crossing and not store:
            continue
        counts = Counter(fleet)
        if waiting < 0:
            if store:
                column = len(open_rows)
                open_rows.append(index)
            for zone, preference in enumerate(order):
                routine = emergency = index
                if not crossing:
                    if fleet[0] >= free:
                        routine = regular(fleet, 2 * zone, tick)
                        emergency = regular(fleet, 2 * zone + 1, tick)
                    else:
                        chosen = next(kind for kind in preference if kind in counts)
                        routine = regular(_replace(fleet, chosen, free + zone), -1, tick)
                        emergency = (regular(_replace(fleet, chosen, approach + zone), -1, tick)
                                     if late[zone][chosen] else routine)
                if store:
                    arrival_to[2 * zone, column] = routine
                    arrival_to[2 * zone + 1, column] = emergency
        channel = 0
        for kind, multiplicity in counts.items():
            for weight, next_kind, charge in events[kind]:
                if weight <= 0:
                    continue
                successor = index
                if not crossing:
                    if next_kind >= 0:
                        successor = regular(_replace(fleet, kind, next_kind), waiting, tick)
                    elif waiting >= 0:
                        zone, urgent = divmod(waiting, 2)
                        successor = regular(_replace(fleet, kind, (approach if urgent else free) + zone), -1, tick)
                    else:
                        successor = pending(_replace(fleet, kind, None), ~next_kind, tick)
                if store:
                    mass = multiplicity * weight
                    physical_to[channel, index] = successor
                    physical_weight[channel, index] = mass
                    charge_weight[index] += mass * charge
                    channel += 1

    if not store:
        return first, pending_first, root_return, None, None
    size = len(first)
    physical_to = physical_to[:, :size]
    negative = physical_to < 0
    physical_to[negative] = size - 1 - physical_to[negative]
    edges = (np.asarray(open_rows, dtype=np.int32), arrival_to[:, :len(open_rows)], physical_to,
             physical_weight[:, :size], charge_weight[:size], np.asarray(choices, dtype=np.int32))
    return first, pending_first, root_return, edges, pending_id


def _backward(instance, first, pending_first, edges, policy=None):
    open_rows, arrival_to, physical_to, physical_weight, charge_weight, choices = edges
    rates = np.asarray(instance['arrivals'], dtype=np.int64)
    physical_total = physical_weight.sum(axis=0)
    q = instance['clock_weight']
    disc, scale = instance['discount'], instance['discount_scale']
    cap = ((VALUE_SCALE + 2) * scale + scale - disc - 1) // (scale - disc)
    max_total = int(physical_total.max()) + int(rates.sum(axis=1).max())
    max_den = q + max_total
    if max(disc * cap + scale, (VALUE_SCALE + cap + 2) * max_den,
           6 * q ** 3 + 6 * q * q + 3 * q * max_total + max_total ** 2) > int(np.iinfo(np.int64).max):
        raise ArithmeticError('integer overflow bound')

    size, last = len(first), instance['steps']
    discounted = np.zeros(size + len(pending_first), dtype=np.int64)
    tick = last
    start, starts = instance['start_tick'], instance['time_starts']
    previous, previous_pending, active_block = None, 0, -1
    while tick >= 0:
        block = bisect_right(starts, start + tick) - 1
        if block != active_block:
            block_weights = rates[block]
            total = physical_total.copy()
            total[open_rows] += block_weights.sum()
            # With L=total, this is q/(1+L/(2q)+L**2/(6q**2)),
            # rounded to a positive integer. Edge probabilities normalize all weights.
            null_divisor = 6 * q * q + 3 * q * total + total * total
            null = np.maximum(1, (6 * q ** 3 + null_divisor // 2) // null_divisor)
            denominator = total + null
            active_block = block
        r, m = bisect_right(first, tick), bisect_right(pending_first, tick)
        den = denominator[:r]
        numerator = VALUE_SCALE * charge_weight[:r]
        if tick < last:
            numerator += null[:r] * discounted[:r]
            numerator += np.einsum('ij,ij->j', physical_weight[:, :r], discounted[physical_to[:, :r]])
            o = int(np.searchsorted(open_rows, r))
            numerator[open_rows[:o]] += np.einsum('i,ij->j', block_weights, discounted[arrival_to[:, :o]])
        units = (numerator + den // 2) // den
        pending_values = units[choices[:m]]
        floor = tick
        if previous is not None and m == previous_pending and np.array_equal(units, previous):
            # The rounded recurrence is constant until a rate row or prefix changes.
            floor = max(0, starts[block] - start, first[r - 1], pending_first[m - 1])
        if policy is not None:
            policy[floor:tick + 1, :m] = pending_values.argmin(axis=1)
        if floor == 0:
            return pending_values[0]
        discounted[:r] = (disc * units + scale // 2) // scale
        discounted[size:size + m] = (disc * pending_values.min(axis=1) + scale // 2) // scale
        previous, previous_pending = units, m
        tick = floor - 1


def reconstruct_policy(instance):
    first, pending_first, root_return, edges, lookup = _graph(instance, True)
    policy = np.empty((instance['steps'] + 1, len(pending_first)), dtype=np.uint8)
    _backward(instance, first, pending_first, edges, policy)
    return policy, lookup, pending_first, root_return


def policy_base(instance, tick, remaining, hospital, waiting=-1, cache=None):
    if not 0 <= tick <= instance['steps']:
        raise ValueError('decision date outside the horizon')
    if waiting >= 0:
        return instance['bases'][0]
    if cache is None:
        cache = reconstruct_policy(instance)
    policy, lookup, pending_first, root_return = cache
    index = lookup[(tuple(sorted(remaining)), hospital)]
    if tick < pending_first[index] or (index == 0 and tick > 0 and (root_return is None or tick < root_return)):
        raise ValueError('unreachable decision date')
    return instance['bases'][int(policy[tick, index])]


def advance(instance, history):
    if history != []:
        raise ValueError('advance expects empty history')
    first, pending_first, root_return, edges, _ = _graph(instance, True)
    rows, pending_rows = _dated_counts(instance['steps'], first, pending_first, root_return)
    if (rows != instance['regular_rows'] or pending_rows != instance['pending_rows']
            or root_return != instance['initial_pending_return_tick']
            or rows + pending_rows != instance['constraints']
            or rows + len(instance['bases']) * pending_rows != instance['variables']
            or min(instance['constraints'], instance['variables']) < instance['target']):
        raise ValueError('occupancy dimensions disagree with reachability')
    root_choices = _backward(instance, first, pending_first, edges)
    certified = certify_policy(instance, first, pending_first, edges, root_return)
    action = int(root_choices.argmin())
    root_units = int(root_choices[action])
    factor = Fraction(*instance['initial_discount'])
    disc, scale = instance['discount'], instance['discount_scale']
    estimate = factor * Fraction(root_units, VALUE_SCALE)
    error = factor * Fraction(scale, VALUE_SCALE * (scale - disc))
    low, high = max(Fraction(0), estimate - error), estimate + error
    value = float(estimate)
    value_error = error + abs(Fraction(value) - estimate)
    witness = dict(all_reachable_actions_certified=certified,initial_base=instance['bases'][action], root_grid_units=root_units,
                   value_scale=VALUE_SCALE, exact_lower=list(low.as_integer_ratio()),
                   exact_upper=list(high.as_integer_ratio()),
                   initial_pending_return_tick=root_return,
                   value_abs_error=math.nextafter(float(value_error), math.inf),
                   policy=('Build one cache with reconstruct_policy. At a hospital completion pass the elapsed '
                           'grid date, the other units\' sorted phase codes, the zero-based hospital index and '
                           'waiting code to policy_base. An empty queue is -1, and an occupied queue uses '
                           '2*zone+priority with urgent priority 1. At other events take the empty action. '
                           'Phase codes in order are bases, returns ordered by hospital then base, zone scene '
                           'phases, zone late approaches, hospital transfers, and the initial approach.'),
                   evaluation=('The attained expectation is the fixed-policy recursion using the stored '
                               'integer edge weights divided by each row total and the stored rational discount. '
                               'This expectation is approximated by root_grid_units times initial_discount '
                               'divided by value_scale. Use zero continuation beyond the last date.'))
    proof = ('每次对折扣续值及概率加权和的整数取最近操作各引入至多半个值网格单位。'
             '对精确贝尔曼值，概率平均及取最小均在无穷范数下非扩张，误差由折扣几何和控制。'
             '对输出策略，将每个同格最小值换成程序所选动作的分量，得到完全相同的整数递推，'
             '故同一误差界也覆盖该策略的精确期望。选址只使用当前格和待决状态。'
             '初始折扣和区间端点按有理数计算，浮点界向外转换。')
    return dict(operation='finish', result=dict(value=value, sense='min', claim='finite_optimal' if certified else 'feasible',
                lower_bound=math.nextafter(float(low), -math.inf) if low else 0.0,
                upper_bound=math.nextafter(float(high), math.inf), witness=witness, proof=proof + (' The independent downward and upward recurrences prove every reachable selected action optimal.' if certified else '')))
def certify_policy(instance, first, pending_first, edges, root_return):
    """Compare the computed online action's outward upper value with every alternative's lower value."""
    open_rows, arrivals, physical, weights, charge, choices = edges
    S,disc=instance['discount_scale'],instance['discount']
    time_rates=np.asarray(instance['arrivals'],dtype=np.int64)
    physical_total=weights.sum(axis=0)
    regular=len(first)
    vectors=np.zeros((3,regular+len(pending_first)),dtype=np.int64)
    dates,origin=instance['time_starts'],instance['start_tick']
    last=instance['steps'];tick=last;block=-1
    previous=None;prev_dims=None
    while tick>=0:
        band=bisect_right(dates,origin+tick)-1
        if band!=block:
            rate=time_rates[band]
            total=physical_total.copy(); total[open_rows]+=int(rate.sum())
            q=instance['clock_weight']
            div=6*q*q+3*q*total+total*total
            hold=np.maximum(1,(6*q**3+div//2)//div)
            denominator=total+hold
            block=band
        r=bisect_right(first,tick);m=bisect_right(pending_first,tick)
        den=denominator[:r]
        bucket=int(np.searchsorted(open_rows,r))
        tables=[]
        for mode,old in enumerate(vectors):
            numerator=VALUE_SCALE*charge[:r]
            if tick<last:
                numerator+=hold[:r]*old[:r]
                numerator+=np.einsum('ij,ij->j',weights[:,:r],old[physical[:,:r]])
                numerator[open_rows[:bucket]]+=np.einsum('i,ij->j',rate,old[arrivals[:,:bucket]])
            rounding=(0,den//2,den-1)[mode]
            tables.append((numerator+rounding)//den)
        lower,middle,upper=[v[choices[:m]] for v in tables]
        selected=middle.argmin(axis=1)
        row_ids=np.arange(m)
        policy_upper=upper[row_ids,selected]
        beaten=lower<policy_upper[:,None]
        beaten[row_ids,selected]=False
        # Include the initial pending row only at its actually reachable dates.
        if tick>0 and (root_return is None or tick<root_return):
            beaten[0]=False
        if np.any(beaten):
            return False
        earliest=tick
        if prev_dims==(r,m) and all(np.array_equal(a,b) for a,b in zip(tables,previous)):
            earliest=max(0,dates[band]-origin,first[r-1],pending_first[m-1])
            # If this jump contains the reachable initial row at time zero, check its alternatives there.
            if earliest==0 and tick>0:
                alt=lower[0].copy();alt[selected[0]]=policy_upper[0]
                if int(alt.min()) < int(policy_upper[0]):return False
        if earliest==0:return True
        pending=(lower.min(axis=1),middle[row_ids,selected],policy_upper)
        for i,(reg,dec) in enumerate(zip(tables,pending)):
            offset=(0,S//2,S-1)[i]
            vectors[i,:r]=(disc*reg+offset)//S
            vectors[i,regular:regular+m]=(disc*dec+offset)//S
        previous=tables;prev_dims=(r,m);tick=earliest-1
    return True

