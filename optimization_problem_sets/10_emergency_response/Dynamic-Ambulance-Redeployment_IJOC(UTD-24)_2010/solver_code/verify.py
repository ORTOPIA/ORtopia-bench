import math
from bisect import bisect_right
from fractions import Fraction
from itertools import groupby

import numpy as np


GRID = 2 ** 41
SCALE = 2 ** 17
TIERS = {'small': (100, 3), 'medium': (10000, 4), 'large': (1000000, 3)}
POLICY = (
    "Build one cache with reconstruct_policy. At a hospital completion pass the elapsed "
    "grid date, the other units' sorted phase codes, the zero-based hospital index and "
    "waiting code to policy_base. An empty queue is -1, and an occupied queue uses "
    "2*zone+priority with urgent priority 1. At other events take the empty action. "
    "Phase codes in order are bases, returns ordered by hospital then base, zone scene "
    "phases, zone late approaches, hospital transfers, and the initial approach."
)
EVALUATION = (
    'The attained expectation is the fixed-policy recursion using the stored '
    'integer edge weights divided by each row total and the stored rational discount. '
    'This expectation is approximated by root_grid_units times initial_discount '
    'divided by value_scale. Use zero continuation beyond the last date.'
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


def ratio(pair):
    require(len(pair) == 2 and all(map(integer, pair)) and pair[1] > 0,
            'invalid rational encoding')
    return Fraction(*pair)


def number(value):
    require(type(value) in (float, int) and math.isfinite(value), 'expected finite number')
    return Fraction(value)


def decode(case):
    tier, suffix = case['id'].split('_')
    threshold, cases = TIERS[tier]
    require(suffix in [f'{j:02d}' for j in range(1, cases + 1)] and
            integer(case['target']) and case['target'] == threshold, 'invalid ID or target')
    n = case['fleet_size']
    b, h, z = map(len, (case['bases'], case['hospitals'], case['centers']))
    require(integer(n) and n >= 2 and min(b, h, z) > 0 and
            len(set(case['bases'])) == b and len(set(case['hospitals'])) == h,
            'invalid fleet or location dimensions')
    free = b * (1 + h)
    approach, transfer = free + z, free + 2 * z
    last_phase = transfer + h
    require(case['free'] == free and case['approach'] == approach and
            case['queue_capacity'] == 1 and case['source_queue_capacity'] >= n + 1,
            'invalid phase or queue dimensions')
    require(case['ticks_per_hour'] == 4 and case['clock_weight'] == 2048 and
            case['discount_scale'] == SCALE and integer(case['discount']) and
            0 < case['discount'] < SCALE and
            0 < number(case['response_threshold']) < Fraction(1, 4),
            'invalid clock, discount or threshold')
    start, end, starts = case['start_tick'], case['steps'], case['time_starts']
    require(integer(start) and start >= 0 and start % 4 == 0 and integer(end) and end >= 0 and
            starts and all(map(integer, starts)) and starts[0] <= start and
            all(x < y for x, y in zip(starts, starts[1:])), 'invalid calendar')
    factor = ratio(case['initial_discount'])
    require(0 < factor <= 1 and (start != 0 or factor == 1), 'invalid initial discount')
    weights = case['arrivals']
    require(len(weights) == len(starts) and all(len(row) == 2 * z and
            all(integer(w) and w > 0 for w in row) for row in weights), 'invalid arrival support')
    order, late = case['dispatch_order'], case['late']
    require(len(order) == len(late) == z and all(all(map(integer, row)) and
            sorted(row) == list(range(free)) for row in order) and
            all(len(row) == free and all(integer(v) and v in (0, 1) for v in row) for row in late),
            'invalid dispatch or response rows')
    events = case['events']
    require(len(events) == last_phase + 1, 'invalid event dimension')
    for phase, channels in enumerate(events):
        require(all(len(edge) == 3 and all(map(integer, edge)) and edge[0] > 0
                    for edge in channels), 'invalid event weights or codes')
        outputs = [(dest, charge) for _, dest, charge in channels]
        if phase < b:
            valid = not outputs
        elif phase < free:
            valid = outputs == [(phase % b, 0)]
        elif phase < approach:
            valid = (bool(outputs) and len(set(outputs)) == len(outputs) and
                     all(transfer <= dest < last_phase and charge == 0 for dest, charge in outputs))
        elif phase < transfer:
            valid = outputs == [(free + phase - approach, 1)]
        elif phase < last_phase:
            valid = outputs == [(~(phase - transfer), 0)]
        else:
            valid = (len(outputs) == 1 and free <= outputs[0][0] < approach and outputs[0][1] in (0, 1))
        require(valid, 'event does not match its phase')
    home = case['initial_hospital']
    remaining = case['initial_remaining']
    require(integer(home) and 0 <= home < h and len(remaining) == n - 1 and
            all(map(integer, remaining)) and remaining.count(last_phase) == 1 and
            all(0 <= p < b or p == last_phase for p in remaining), 'invalid initial pending state')
    return n, b, h, z, factor


def reachability(case, n, b, h, z, *, pending_states=None):
    free, first_late, end = case['free'], case['approach'], case['steps']
    events = case['events']
    phases = len(events)
    empty_capacity = math.comb(phases + n - 1, n)
    capacity = empty_capacity + 2 * z * math.comb(phases - free + n - 1, n)
    channels = n * max(map(len, events))
    limit = np.iinfo(np.int64).max
    require(n * max(sum(edge[0] for edge in row) for row in events) <= limit and
            max(sum(row) for row in case['arrivals']) <= limit, 'event mass exceeds integer range')
    require(capacity <= 500000 and channels * capacity <= 10000000 and
            2 * z * empty_capacity <= 12000000, 'state dimensions exceed verifier memory budget')
    calls = np.empty((2 * z, empty_capacity), dtype=np.int32)
    successors = np.zeros((channels, capacity), dtype=np.int32)
    masses = np.zeros((channels, capacity), dtype=np.int64)
    charges = np.zeros(capacity, dtype=np.int64)
    states, dates, state_index, open_indices = [], [], {}, []
    pending_index, pending_dates, choices = {}, [], []
    return_date = None
    root = (case['initial_hospital'], tuple(sorted(case['initial_remaining'])))

    def normal(queue, fleet, date):
        key = (queue, fleet)
        if key not in state_index:
            state_index[key] = len(states)
            states.append(key)
            dates.append(date)
        return state_index[key]

    def decision(hospital, fleet, date):
        nonlocal return_date
        key = (hospital, fleet)
        if key not in pending_index:
            pending_index[key] = len(pending_dates)
            pending_dates.append(date)
            choices.append([normal(-1, tuple(sorted(fleet + (b * (hospital + 1) + j,))), date)
                            for j in range(b)])
        elif key == root and date > 0 and (return_date is None or date < return_date):
            return_date = date
        return ~pending_index[key]

    decision(*root, 0)
    row = 0
    while row < len(states):
        waiting, fleet = states[row]
        date = dates[row] + 1
        if waiting == -1:
            col = len(open_indices)
            open_indices.append(row)
            for zone in range(z):
                if date > end:
                    ordinary = urgent = row
                elif fleet[0] >= free:
                    ordinary = normal(2 * zone, fleet, date)
                    urgent = normal(2 * zone + 1, fleet, date)
                else:
                    unit = next(p for p in case['dispatch_order'][zone] if p in fleet)
                    j = fleet.index(unit)
                    rest = fleet[:j] + fleet[j + 1:]
                    ordinary = normal(-1, tuple(sorted(rest + (free + zone,))), date)
                    urgent = (normal(-1, tuple(sorted(rest + (first_late + zone,))), date)
                              if case['late'][zone][unit] else ordinary)
                calls[2 * zone, col] = ordinary
                calls[2 * zone + 1, col] = urgent
        channel = 0
        offset = 0
        for phase, group in groupby(fleet):
            multiplicity = sum(1 for _ in group)
            other = fleet[:offset] + fleet[offset + 1:]
            offset += multiplicity
            for weight, dest, charge in events[phase]:
                child = row
                if date <= end:
                    if dest >= 0:
                        child = normal(waiting, tuple(sorted(other + (dest,))), date)
                    elif waiting == -1:
                        child = decision(~dest, other, date)
                    else:
                        zone, urgent = divmod(waiting, 2)
                        new_phase = (first_late if urgent else free) + zone
                        child = normal(-1, tuple(sorted(other + (new_phase,))), date)
                mass = weight * multiplicity
                successors[channel, row] = child
                masses[channel, row] = mass
                charges[row] += mass * charge
                channel += 1
        row += 1
    successors = successors[:, :row]
    pending_edges = successors < 0
    successors[pending_edges] = row + (~successors[pending_edges])
    graph = (np.array(open_indices, dtype=np.int32), calls[:, :len(open_indices)],
             successors, masses[:, :row], charges[:row], np.array(choices, dtype=np.int32))
    if pending_states is not None:
        pending_states.update(pending_index)
    return dates, pending_dates, return_date, graph


def certificate(case, dates, pending_dates, graph):
    open_indices, calls, successors, masses, charges, choices = graph
    q, discount = case['clock_weight'], case['discount']
    start, starts, day = case['start_tick'], case['time_starts'], case['steps']
    physical_mass = masses.sum(axis=0)
    max_mass = int(physical_mass.max()) + max(sum(row) for row in case['arrivals'])
    gap = SCALE - discount
    ceiling = ((GRID + 2) * SCALE + gap - 1) // gap
    peak = max(discount * ceiling + SCALE, (GRID + ceiling + 2) * (q + max_mass),
               6 * q ** 3 + 6 * q ** 2 + 3 * q * max_mass + max_mass ** 2)
    require(peak <= np.iinfo(np.int64).max, 'integer recurrence could overflow')
    next_value = np.zeros(len(dates) + len(pending_dates), dtype=np.int64)
    previous, signature = None, None
    low_future=next_value.copy(); high_future=next_value.copy()
    last_bounds=None; cert=True
    rate_block = -1
    while day >= 0:
        block = bisect_right(starts, start + day) - 1
        count = bisect_right(dates, day)
        decisions = bisect_right(pending_dates, day)
        if block != rate_block:
            arrivals = np.array(case['arrivals'][block], dtype=np.int64)
            total = physical_mass.copy()
            total[open_indices] += arrivals.sum()
            divisor = total * total + 3 * q * total + 6 * q ** 2
            hold = np.maximum(1, (6 * q ** 3 + divisor // 2) // divisor)
            denominator = total + hold
            rate_block = block
        accum = charges[:count] * GRID
        if day < case['steps']:
            accum += hold[:count] * next_value[:count]
            for to, mass in zip(successors, masses):
                accum += mass[:count] * next_value[to[:count]]
            available = int(np.searchsorted(open_indices, count))
            arrival_part = np.zeros(available, dtype=np.int64)
            for mass, to in zip(arrivals, calls):
                arrival_part += mass * next_value[to[:available]]
            accum[open_indices[:available]] += arrival_part
        divisor = denominator[:count]
        rounded = (accum + divisor // 2) // divisor
        options = rounded[choices[:decisions]]
        if cert:
            interval=[]
            for prev,upward in ((low_future,False),(high_future,True)):
                rhs=charges[:count]*GRID
                if day<case['steps']:
                    rhs+=hold[:count]*prev[:count]
                    for target,mass in zip(successors,masses):
                        rhs+=mass[:count]*prev[target[:count]]
                    prefix=int(np.searchsorted(open_indices,count))
                    for weight,dest in zip(arrivals,calls):
                        rhs[open_indices[:prefix]]+=weight*prev[dest[:prefix]]
                interval.append((rhs+(divisor-1 if upward else 0))//divisor)
            bounds=[v[choices[:decisions]] for v in interval]
            pick=options.argmin(axis=1)
            selected_high=bounds[1][np.arange(decisions),pick]
            competitors=bounds[0].copy()
            competitors[np.arange(decisions),pick]=selected_high
            bad=competitors.min(axis=1)<selected_high
            eligible_root=(day==0 or (case['initial_pending_return_tick'] is not None and day>=case['initial_pending_return_tick']))
            bad_root=bool(bad[0])
            if not eligible_root:bad[0]=False
            if np.any(bad):cert=False
        current = (block, count, decisions)
        earliest = day
        stable_bounds=not cert or (last_bounds is not None and all(np.array_equal(a,b) for a,b in zip(interval,last_bounds)))
        if current == signature and stable_bounds and np.array_equal(rounded, previous):
            earliest = max(0, starts[block] - start, dates[count - 1], pending_dates[decisions - 1])
        if earliest == 0:
            first_options = options[0].tolist()
            action = min(range(len(first_options)), key=first_options.__getitem__)
            if cert and bad_root:cert=False
            return action, first_options[action], cert
        next_value[:count] = (rounded * discount + SCALE // 2) // SCALE
        next_value[len(dates):len(dates) + decisions] = (options.min(axis=1) * discount + SCALE // 2) // SCALE
        if cert:
            low_future[:count]=(discount*interval[0])//SCALE
            low_future[len(dates):len(dates)+decisions]=(discount*bounds[0].min(axis=1))//SCALE
            high_future[:count]=(discount*interval[1]+SCALE-1)//SCALE
            high_future[len(dates):len(dates)+decisions]=(discount*selected_high+SCALE-1)//SCALE
            last_bounds=interval
        previous, signature = rounded, current
        day = earliest - 1
    raise ValueError('missing initial decision')


def packed_policy(case, witness, states, pending_dates, revisit):
    import base64, zlib
    v = witness["policy"]
    rows, cols = case["steps"], len(states)
    require(v["encoding"] == "base64(zlib(2-bit base indices, most significant first))"
            and v["rows"] == rows and v["columns"] == cols and v["first_tick"] == case["start_tick"]
            and v["base_labels"] == case["bases"] and len(case["bases"]) <= 4,
            "Incorrect packed policy dimensions or base labels")
    require(rows * cols <= 20000000 and len(v["column_keys"]) == len(v["first_reachable_tick"]) == cols,
            "Invalid packed policy table or column metadata")
    require(v["order"] == "ascending pending tick, then hospital index, then lexicographically sorted remaining status tuple; all structurally reachable keys across ticks, unreachable cells padded with zero",
            "Unrecognized packed policy row convention")
    size = (rows*cols+3)//4
    dec = zlib.decompressobj()
    try:
        buf = dec.decompress(base64.b64decode(v["data"],validate=True),size+1)
    except zlib.error as exc:
        raise ValueError("Malformed compressed policy") from exc
    require(len(buf)==size and dec.eof and not dec.unused_data and not dec.unconsumed_tail,
            "Invalid packed policy length or trailing data")
    data = np.frombuffer(buf,dtype=np.uint8)
    array = ((data[:,None] >> np.array([6,4,2,0],dtype=np.uint8)) & 3).ravel()
    require(not array[rows*cols:].any(), "Nonzero bit padding")
    array = array[:rows*cols].reshape(rows,cols)
    slots = np.full((rows+1,cols),-1,dtype=np.int32)
    ordered = sorted(states)
    covered = 1
    for j, key in enumerate(ordered):
        hospital, others = key
        raw_key = v["column_keys"][j]
        require(raw_key == [hospital,list(others)] and integer(raw_key[0]) and all(map(integer,raw_key[1])),
                "Noncanonical hospital or fleet key")
        col = states[key]
        first = revisit if col == 0 else pending_dates[col]
        require(first is not None and 1 <= first <= rows and
                v["first_reachable_tick"][j] == case["start_tick"]+first-1, "Invalid first reachable date")
        require(not array[:first-1,j].any(), "Nonzero policy before reachability")
        slots[first:,col] = array[first-1:,j]
        covered += rows+1-first
    require(covered == case["pending_rows"] and array.max() < len(case["bases"]) and
            witness["initial_pending_return_tick"] == revisit, "Incomplete pending decisions")
    slots[0,0] = case["bases"].index(witness["initial_base"])
    return slots


def explicit_policy(case, witness, states, pending_dates, revisit):
    """Read raw rows or inclusive intervals at ticks immediately before a regular step."""
    labels = case['bases']
    first = case['start_tick'] - 1
    last = first + case['steps']
    require(len(states) * (case['steps'] + 1) <= 20000000, 'policy table exceeds memory budget')
    slots = np.full((case['steps'] + 1, len(states)), -1, dtype=np.int32)
    covered = 0
    require(isinstance(witness.get('evaluation'), str) and witness['evaluation'].strip(),
            'missing policy evaluation description')
    for row in witness['policy']:
        if type(row) is list:
            tick, hospital, other, index = row
            intervals = [(tick, tick, index)]
        else:
            require(type(row) is dict and set(row) == {'hospital', 'remaining', 'intervals'},
                    'expected hospital, remaining and intervals')
            hospital, other, intervals = row['hospital'], row['remaining'], row['intervals']
        require(integer(hospital) and type(other) is list and all(map(integer, other)) and
                other == sorted(other), 'invalid waiting fleet or hospital coordinates')
        col = states.get((hospital, tuple(other)))
        require(col is not None, 'unreachable pending fleet or hospital')
        require(type(intervals) is list and intervals, 'empty or malformed policy interval list')
        for begin, end, base in intervals:
            require(integer(begin) and integer(end) and first <= begin <= end <= last,
                    'policy tick outside the service calendar')
            if type(row) is dict:
                require(base in labels, 'unknown base label')
                base = labels.index(base)
            require(integer(base) and 0 <= base < len(labels), 'invalid base index')
            a, b = begin - first, end - first
            if col == 0:
                require(b == 0 or (revisit is not None and (a >= revisit or (a == 0 and revisit == 1))),
                        'policy includes an unreachable initial state date')
            else:
                require(a >= pending_dates[col], 'policy predates the earliest reachable state')
            block = slots[a:b + 1, col]
            require(np.all(block == -1), 'duplicate or overlapping policy rows')
            block[:] = base
            covered += b - a + 1
    require(covered == case['pending_rows'], 'policy does not cover all reachable pending decisions')
    require(slots[0, 0] >= 0 and labels[slots[0, 0]] == witness['initial_base'] and
            witness['initial_pending_return_tick'] == revisit, 'inconsistent initial decision')
    return slots


def replay_explicit(case, dates, pending_dates, graph, slots, factor, candidate):
    """Evaluate only the supplied actions using the public transition probabilities."""
    opened, calls, successors, masses, charges, choices = graph
    q, discount = case['clock_weight'], case['discount']
    physical = masses.sum(axis=0)
    peak = int(physical.max()) + max(sum(a) for a in case['arrivals'])
    ceiling = ((GRID + 2) * SCALE + SCALE - discount - 1) // (SCALE - discount)
    require(max(discount * ceiling + SCALE, (GRID + ceiling + 2) * (q + peak),
                6 * q**3 + 6 * q**2 + 3 * q * peak + peak**2) <= np.iinfo(np.int64).max,
            'integer recurrence could overflow')
    future = np.zeros(len(dates) + len(pending_dates), dtype=np.int64)
    previous_block = -1
    for day in range(case['steps'], -1, -1):
        block = bisect_right(case['time_starts'], case['start_tick'] + day) - 1
        count = bisect_right(dates, day)
        size = bisect_right(pending_dates, day)
        if block != previous_block:
            arrivals = np.array(case['arrivals'][block], dtype=np.int64)
            total = physical.copy()
            total[opened] += arrivals.sum()
            divisor = total * total + 3 * q * total + 6 * q ** 2
            hold = np.maximum(1, (6 * q ** 3 + divisor // 2) // divisor)
            denominator = total + hold
            previous_block = block
        accum = charges[:count] * GRID
        if day < case['steps']:
            accum += hold[:count] * future[:count]
            for dest, mass in zip(successors, masses):
                accum += mass[:count] * future[dest[:count]]
            available = int(np.searchsorted(opened, count))
            for mass, dest in zip(arrivals, calls):
                accum[opened[:available]] += mass * future[dest[:available]]
        rounded = (accum + denominator[:count] // 2) // denominator[:count]
        if not day:
            units = int(rounded[choices[0, slots[0, 0]]])
            break
        future[:count] = (rounded * discount + SCALE // 2) // SCALE
        rows = np.flatnonzero(slots[day, :size] >= 0)
        selected = choices[rows, slots[day, rows]]
        future[len(dates) + rows] = future[selected]

    # As in certificate(), the two rounding errors together cost at most
    # one grid unit per step. Never treat a matching enclosure as a proof
    # of the submitted optimality or of a narrower numerical certificate.
    estimate = factor * Fraction(units, GRID)
    error = factor * Fraction(SCALE, GRID * (SCALE - discount))
    low, high = max(Fraction(), estimate - error), estimate + error
    reason = None
    if candidate.get("value") is not None and not low <= number(candidate["value"]) <= high:
        reason = "Reported objective outside the certified fixed-policy interval"
    elif ((candidate.get("lower_bound") is not None and number(candidate["lower_bound"]) > low)
          or (candidate.get("upper_bound") is not None and number(candidate["upper_bound"]) < high)):
        reason = "Reported bounds do not enclose the certified policy interval"
    elif candidate["claim"] == "finite_optimal":
        reason = "Fixed-policy evaluation alone cannot certify optimality"
    report = dict(passed=reason is None, feasibility_passed=True,
                  objective_verified=True, optimality_passed=None, claim_verified=reason is None,
                  objective_sense="min", variables=case["variables"], constraints=case["constraints"],
                  verified_objective_interval=[str(low),str(high)], policy_rows_checked=case["pending_rows"])
    if reason:
        report.update(reason=reason, issues=[reason])
    return report


def verify(instance, proposal, history):
    variables = constraints = 0
    value = None
    try:
        require(history == [], 'history must be empty')
        n, b, h, z, factor = decode(instance)
        states = {}
        dates, pending_dates, revisit, graph = reachability(instance, n, b, h, z, pending_states=states)
        end = instance['steps']
        regular = sum(end - t + 1 for t in dates)
        pending = 1 + sum(end - t + 1 for t in pending_dates[1:])
        if revisit is not None:
            pending += end - revisit + 1
        variables, constraints = regular + b * pending, regular + pending
        for key, expected in (('variables', variables), ('constraints', constraints),
                              ('regular_rows', regular), ('pending_rows', pending)):
            require(integer(instance[key]) and instance[key] == expected, 'wrong ' + key)
        require(instance['initial_pending_return_tick'] == revisit, 'wrong initial pending return date')
        require(min(variables, constraints) >= instance['target'], 'tier threshold missed')
        if 'operation' in proposal:
            require(proposal['operation'] == 'finish', 'expected finish operation')
            result = proposal['result']
        else:
            result = proposal
        if result.get("claim") == "bounded" and result.get("sense") == "min" and isinstance(result["witness"]["policy"],dict):
            table = packed_policy(instance, result["witness"], states, pending_dates, revisit)
            return replay_explicit(instance, dates, pending_dates, graph, table, factor, result)
        require(result['sense'] == 'min' and result['claim'] in ('feasible','finite_optimal'),
                'the rounded witness certifies feasibility and an interval only')
        witness = result['witness']
        if isinstance(witness['policy'], dict):
            table = packed_policy(instance, witness, states, pending_dates, revisit)
            return replay_explicit(instance, dates, pending_dates, graph, table, factor, result)
        if isinstance(witness['policy'], list):
            table = explicit_policy(instance, witness, states, pending_dates, revisit)
            return replay_explicit(instance, dates, pending_dates, graph, table, factor, result)
        if result.get('proof') is not None:
            require(isinstance(result['proof'], str) and result['proof'].strip(), 'invalid proof text')
        require(witness['policy'] == POLICY and witness['evaluation'] == EVALUATION,
                'witness specifies a different policy or evaluation rule')
        action, units, certified = certificate(instance, dates, pending_dates, graph)
        require(witness['all_reachable_actions_certified'] is certified and result['claim']==('finite_optimal' if certified else 'feasible'), 'Unsupported optimality claim')
        require(integer(witness['root_grid_units']) and witness['root_grid_units'] == units and
                integer(witness['value_scale']) and witness['value_scale'] == GRID and
                witness['initial_base'] == instance['bases'][action] and
                witness['initial_pending_return_tick'] == revisit, 'wrong reconstructed decision witness')
        estimate = factor * Fraction(units, GRID)
        value = float(estimate)
        error = factor * Fraction(SCALE, GRID * (SCALE - instance['discount']))
        low, high = max(Fraction(0), estimate - error), estimate + error
        require(ratio(witness['exact_lower']) == low and ratio(witness['exact_upper']) == high,
                'wrong rational enclosure')
        reported = number(result['value'])
        require(reported == Fraction(value), 'objective disagrees with reconstructed policy')
        require(number(witness['value_abs_error']) >= error + abs(reported - estimate),
                'reported value error is too small')
        require(number(result['lower_bound']) <= low and number(result['upper_bound']) >= high,
                'objective bounds fail to enclose the certified interval')
    except (ArithmeticError, AttributeError, IndexError, KeyError, MemoryError, TypeError, ValueError) as exc:
        return {'passed': False, 'issues': [str(exc) or type(exc).__name__], 'value': value,
                'variables': variables, 'constraints': constraints}
    return {'passed': True, 'issues': [], 'value': value, 'variables': variables, 'constraints': constraints}
