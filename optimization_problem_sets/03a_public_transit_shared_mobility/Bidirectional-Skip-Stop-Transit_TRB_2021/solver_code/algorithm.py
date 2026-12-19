import math
import random
from fractions import Fraction
from itertools import product


G_X = (0.09501250983763744, 0.2816035507792589, 0.4580167776572274,
       0.6178762444026438, 0.7554044083550030, 0.8656312023878318,
       0.9445750230732326, 0.9894009349916499)
G_W = (0.1894506104550685, 0.1826034150449236, 0.1691565193950025,
       0.1495959888165767, 0.1246289712555339, 0.0951585116824928,
       0.0622535239386479, 0.0271524594117541)
RULE = tuple(((1 + sign * x) / 2, w / 2)
             for x, w in zip(G_X, G_W) for sign in (-1, 1))
PHYSICAL_KEYS = ('L', 'K', 'H_min', 'tau', 'walking_speed', 'cruise_speed',
                 'transfer_penalty', 'vehicle_distance_cost', 'vehicle_time_cost',
                 'line_infrastructure_cost', 'stop_infrastructure_cost', 'value_of_time')
ANCHOR_COUNT = 32
QUANTUM = 10**6


def rational(value):
    return Fraction(str(value))


def sinc(turns):
    angle = math.pi * turns
    return math.sin(angle) / angle if angle else 1.0


def offset_density(od, phase):
    return od['rate'] * (1 + od['offset_cos'] * math.cos(phase)
                         + od['offset_sin'] * math.sin(phase))


def centered_spatial(od, origin, destination, phase, width_turns):
    harmonic = (od['origin_cos'] * math.cos(origin - phase / 2)
                + od['destination_cos'] * math.cos(destination + phase / 2))
    return 1 + sinc(width_turns) * harmonic


def anchor_table(p, catalog):
    length = p['L']
    od = p['lambda']
    half = length / 2
    rows = []
    for index in range(ANCHOR_COUNT):
        turn = index / ANCHOR_COUNT
        origin = math.tau * (turn - od['origin_phase'])
        destination = math.tau * (turn - od['destination_phase'])
        endpoints, loads, bays = [], [], []
        for sign in (1, -1):
            endpoint_terms, load_terms = [], []
            for node, weight in RULE:
                trip = half * node
                phase = sign * math.tau * trip / length
                density = half * weight * offset_density(od, phase)
                spatial = (2 + od['origin_cos'] * (math.cos(origin) + math.cos(origin - phase))
                           + od['destination_cos'] * (math.cos(destination) + math.cos(destination + phase)))
                endpoint_terms.append(density * spatial)
                load_terms.append(density * trip * centered_spatial(
                    od, origin, destination, phase, trip / length))
            endpoints.append(math.fsum(endpoint_terms))
            loads.append(math.fsum(load_terms))
        for centimeters, stops in catalog:
            span = centimeters * stops / 100
            terms = []
            for node, weight in RULE:
                trip = span * node
                width = span - trip
                phase = math.tau * trip / length
                terms.append(span * weight * width * offset_density(od, phase)
                             * centered_spatial(od, origin, destination, phase, width / length))
            bays.append(math.fsum(terms))
        rows.append([round(QUANTUM * field) for field in endpoints + loads + bays])
    return rows


def headway_menu(p, table):
    capacity = rational(p['K'])
    separation = rational(p['H_min'])
    dwell = rational(p['tau'])
    menus = []
    for column in (2, 3):
        peak = max(row[column] for row in table)
        upper = math.floor(3600 * capacity * QUANTUM / peak)
        direction = []
        for count in range(1, 5):
            lower = math.ceil(3600 * (separation + (count > 1) * dwell))
            direction.append(sorted({lower, (2 * lower + upper) // 3,
                                     (lower + 2 * upper) // 3, upper}) if lower <= upper else [])
        menus.append(direction)
    return menus


def make_instance(base, instance_id, seed, target):
    source = base['parameters']
    tier_name, suffix = instance_id.split('_')
    tier = ('small', 'medium', 'large').index(tier_name)
    ordinal = int(suffix)
    p = {key: source[key] for key in PHYSICAL_KEYS}
    od = dict(source['lambda'])
    rng = random.Random(seed)
    od['origin_phase'] = (od['origin_phase'] + 0.17 * (ordinal - 1)
                          + 0.07 * tier + rng.uniform(-0.012, 0.012)) % 1
    od['destination_phase'] = (od['destination_phase'] - 0.11 * (ordinal - 1)
                               + 0.03 * tier + rng.uniform(-0.012, 0.012)) % 1
    od['offset_sin'] *= (80 + 7 * ordinal + 3 * tier) / 100
    p['lambda'] = od
    catalog = [[spacing, stops] for spacing, stops in product((40, 55, 70, 90), (1, 3, 6, 10))]
    table = anchor_table(p, catalog)
    group_size = (target + ANCHOR_COUNT - 1) // ANCHOR_COUNT
    strips = ANCHOR_COUNT * group_size
    return {'id': instance_id, 'variables': 3 * strips + 4, 'constraints': 2 * strips,
            'target': target, 'seed': seed, 'parameters': p, 'strips': strips,
            'strips_per_anchor_span': group_size, 'field_quantum_denominator': QUANTUM,
            'catalog_cm_and_stops': catalog, 'periodic_anchors': table,
            'headway_seconds_by_direction_and_count': headway_menu(p, table)}


def compile_modes(p, counts, headways, catalog):
    value_of_time = p['value_of_time']
    distance_rate = p['vehicle_distance_cost'] / value_of_time
    fleet_rate = p['vehicle_time_cost'] / value_of_time
    stop_rate = p['stop_infrastructure_cost'] / value_of_time
    infrastructure = 2 * p['line_infrastructure_cost'] / value_of_time
    fixed_agency = infrastructure + distance_rate * sum(1 / h for h in headways)
    r = tuple(Fraction(m - 1, m) for m in counts)
    cycle_difference = counts[1] * headways[1] - counts[0] * headways[0]
    rows = []
    for index, (centimeters, stops) in enumerate(catalog):
        # At (1,1), T=1 represents every bay type at this spacing.
        if counts == (1, 1) and stops != 1:
            continue
        spacing = Fraction(centimeters, 100)
        span = spacing * stops
        skip = Fraction(stops - 1, stops)**2
        q = tuple(1 / p['cruise_speed'] + p['tau'] * (Fraction(1, m) / spacing + share / span)
                  for m, share in zip(counts, r))
        access = spacing / (4 * p['walking_speed'])
        endpoint_cost = []
        for d, count in enumerate(counts):
            wait = headways[d] * (Fraction(2 * count - 1, 4) - Fraction(count - 1, 2 * stops))
            transfer = p['transfer_penalty'] * r[d] * skip / 2
            endpoint_cost.append(access + wait + transfer)
        bay_wait = cycle_difference * (r[0] - r[1]) * skip / (2 * span)
        bay_ride = sum(r) * skip * sum(q) / 6
        agency = fixed_agency + fleet_rate * sum(q[d] / headways[d] for d in (0, 1)) + stop_rate / spacing
        # Coefficients of W_cw, W_ccw, C_cw, C_ccw, J, and 1.
        coefficients = (*endpoint_cost, q[0], q[0], bay_wait + bay_ride, agency)
        capacity_addition = sum(r) * skip / 2
        rows.append((index, capacity_addition, coefficients))
    denominator = math.lcm(*(c.denominator for _, _, coeffs in rows for c in coeffs))
    compiled = [(index, addition.numerator, addition.denominator,
                 tuple(c.numerator * (denominator // c.denominator) for c in coeffs))
                for index, addition, coeffs in rows]
    return denominator, compiled


def interpolate_blocks(table, group_size):
    blocks = []
    for index, left in enumerate(table):
        right = table[(index + 1) % len(table)]
        delta = tuple(b - a for a, b in zip(left, right))
        start = tuple(2 * group_size * a + d for a, d in zip(left, delta))
        blocks.append((start, tuple(2 * d for d in delta)))
    return blocks


def restrict_interval(left, right, start, slope, upper):
    if slope > 0:
        right = min(right, (upper - start) // slope)
    elif slope < 0:
        left = max(left, -((start - upper) // slope))
    elif start > upper:
        return 1, 0
    return left, right


def envelope_sum(lines, left, right, strip_offset, runs):
    total = 0
    while left <= right:
        intercept, slope, mode = min(lines, key=lambda row: (row[0] + row[1] * left, row[2]))
        last = right
        for other_intercept, other_slope, other_mode in lines:
            if slope > other_slope:
                # With integer costs, subtracting one makes the comparison strict.
                allowance = other_intercept - intercept - int(mode > other_mode)
                last = min(last, allowance // (slope - other_slope))
        size = last - left + 1
        total += size * intercept + slope * (size * (left + last) // 2)
        if runs is not None:
            end = strip_offset + last + 1
            if runs and runs[-1][1] == mode:
                runs[-1][0] = end
            else:
                runs.append([end, mode])
        left = last + 1
    return total


def score_master(blocks, group_size, field_scale, compiled, limits, runs=None):
    total = 0
    for block_index, (start, step) in enumerate(blocks):
        windows = []
        edges = {0, group_size}
        for mode, add_num, add_den, coeffs in compiled:
            bay_start, bay_step = start[4 + mode], step[4 + mode]
            left, right = 0, group_size - 1
            for column, limit in zip((2, 3), limits):
                load_start = limit.denominator * (add_den * start[column] + add_num * bay_start)
                load_step = limit.denominator * (add_den * step[column] + add_num * bay_step)
                upper = limit.numerator * add_den * field_scale
                left, right = restrict_interval(left, right, load_start, load_step, upper)
                if left > right:
                    break
            if left > right:
                continue
            cost_start = sum(a * b for a, b in zip(coeffs, start[:4] + (bay_start, field_scale)))
            cost_step = sum(a * b for a, b in zip(coeffs[:5], step[:4] + (bay_step,)))
            windows.append((left, right, cost_start, cost_step, mode))
            edges.update((left, right + 1))
        cuts = sorted(edges)
        for left, end in zip(cuts, cuts[1:]):
            active = [row[2:] for row in windows if row[0] <= left <= row[1]]
            total += envelope_sum(active, left, end - 1, block_index * group_size, runs)
    return total


def advance(instance, history):
    if history:
        raise ValueError('expected empty history')
    p = {key: rational(instance['parameters'][key]) for key in PHYSICAL_KEYS}
    catalog = instance['catalog_cm_and_stops']
    menus = instance['headway_seconds_by_direction_and_count']
    group_size = instance['strips_per_anchor_span']
    field_scale = 2 * group_size * instance['field_quantum_denominator']
    blocks = interpolate_blocks(instance['periodic_anchors'], group_size)
    best_num = None
    for counts in product(range(1, 5), repeat=2):
        seconds_menus = (menus[0][counts[0] - 1], menus[1][counts[1] - 1])
        for seconds in product(*seconds_menus):
            headways = tuple(Fraction(s, 3600) for s in seconds)
            limits = tuple(p['K'] / h for h in headways)
            denominator, compiled = compile_modes(p, counts, headways, catalog)
            numerator = score_master(blocks, group_size, field_scale, compiled, limits)
            if best_num is None or numerator * best_den < best_num * denominator:
                best_num, best_den = numerator, denominator
                best_counts, best_seconds = counts, seconds
                best_compiled, best_limits = compiled, limits
    runs = []
    score_master(blocks, group_size, field_scale, best_compiled, best_limits, runs)
    exact = Fraction(best_num, best_den * field_scale) * p['L'] / instance['strips']
    value = float(exact)
    encoded = Fraction(value)
    lower = math.nextafter(value, -math.inf) if encoded > exact else value
    upper = math.nextafter(value, math.inf) if encoded < exact else value
    witness = {'direction_order': ['cw', 'ccw'], 'm': list(best_counts),
               'H_seconds': list(best_seconds), 'runs_exclusive_end_and_catalog_index': runs,
               'exact_objective': [str(exact.numerator), str(exact.denominator)]}
    proof = ('All directional line-count and dispatch-menu combinations are enumerated. '
             'For a fixed combination the strip capacities cut each local mode to an exact integer interval '
             'inside each anchor span. Between interval endpoints the feasible set is fixed. '
             'Pairwise affine inequalities determine consecutive local minimizers and integer arithmetic '
             'sums their costs. The reported policy attains the smallest exact rational objective in '
             'the interpolated, quantized menu model. Ties use the catalog order. An all-stop mode is '
             'feasible at each strip because menu ceilings use the maximum baseline anchor load. '
             'The floating bounds enclose the exact attained value.')
    return {'operation': 'finish', 'result': {'value': value, 'sense': 'min', 'claim': 'finite_optimal',
            'lower_bound': lower, 'upper_bound': upper, 'witness': witness, 'proof': proof}}
