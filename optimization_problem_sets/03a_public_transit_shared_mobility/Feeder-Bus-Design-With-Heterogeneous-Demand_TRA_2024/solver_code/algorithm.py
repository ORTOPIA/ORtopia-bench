import hashlib
import math
from fractions import Fraction

import numpy as np


TIERS = {'small': (100, 20, 30), 'medium': (10000, 40, 60),
         'large': (1000000, 60, 90)}
OPERATING = {
    'L': 'region_length', 'W': 'region_width', 'K': 'bus_capacity',
    'vw': 'walking_speed', 'vi': 'bus_cruise_speed', 'ht': 'trunk_headway',
    'lo': 'minimum_feeder_headway', 'hi': 'maximum_feeder_headway',
    't0': 'fixed_stop_time', 'ta': 'alighting_time', 'tb': 'boarding_time',
    'tp': 'feeder_to_trunk_transfer_delay', 'td': 'trunk_to_feeder_transfer_delay',
    'theta': 'value_of_time', 'ps': 'stop_cost_rate',
}
DEMAND = ('collection_demand', 'distribution_demand')
RATE_KEYS = ('a_m', 'b_m', 'c_m', 'a_v', 'b_v')
MIN_NORMAL = math.ldexp(1.0, -1022)
ROOT_SCALE = 1 << 96
COST_SCALE = 10 ** 15


def _decimal(value):
    return Fraction(str(value))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _basis(degree, t):
    return [math.comb(degree, k) * t ** k * (1 - t) ** (degree - k)
            for k in range(degree + 1)]


def _line_data(parameters):
    c = {key: _decimal(parameters[field]) for key, field in OPERATING.items()}
    nets = [[list(map(_decimal, row)) for row in parameters[key]] for key in DEMAND]
    rows, cols = len(nets[0]), len(nets[0][0])
    if any(len(net) != rows or any(len(row) != cols for row in net) for net in nets):
        raise ValueError('Mismatched Bernstein control nets')
    if any(q < 0 for net in nets for row in net for q in row):
        raise ValueError('Negative demand control')
    lines = [[c['W'] * sum(row) / cols for row in net] for net in nets]
    return c, nets, lines


def _strip_geometry(c, lines, nx):
    floors = (c['lo'], max(c['lo'], c['ht']))
    if not 0 < floors[0] <= floors[1] <= c['hi'] or min(c['K'], c['L'], c['W']) <= 0:
        raise ValueError('Infeasible headway domain or invalid region or capacity')
    peaks = [max(line) for line in lines]
    radii = [(len(line) - 1) * max((abs(b - a) for a, b in zip(line, line[1:])),
                                 default=Fraction(0)) / (2 * nx) for line in lines]
    for i in range(nx):
        midpoint = Fraction(2 * i + 1, 2 * nx)
        weights = _basis(len(lines[0]) - 1, midpoint)
        ceilings = [min(peak, _dot(line, weights) + radius)
                    for line, peak, radius in zip(lines, peaks, radii)]
        limits = [c['K'] / upper if upper > 0 else None for upper in ceilings]
        anchor = min([c['L']] + [limit / floor for limit, floor in zip(limits, floors)
                                 if limit is not None])
        active = tuple(limit is not None and anchor * c['hi'] > limit for limit in limits)
        yield midpoint, floors, limits, anchor, active


def make_instance(base, instance_id, seed, target):
    tier, suffix = instance_id.split('_', 1)
    threshold, old_x, old_y = TIERS[tier]
    if instance_id not in ("small_01", "medium_01") and target != threshold:
        raise ValueError('Incorrect tier threshold')
    if 'parameters' not in base:
        base = base[instance_id]
    raw = base['parameters']
    parameters = {field: raw[field] for field in OPERATING.values()}
    parameters['capacity_rate_coefficients'] = {
        key: raw['capacity_rate_coefficients'][key] for key in RATE_KEYS}
    for key in DEMAND:
        parameters[key] = [list(row) for row in raw[key]]
    if instance_id in ('small_01','medium_01'):
        from continuous528 import continuous_instance
        return continuous_instance(parameters, instance_id, int(seed) % (1 << 64))
    scale = base.get('scale', {})
    old_x = scale.get('lattice_x', old_x)
    old_y = scale.get('lattice_y', old_y)
    offset = int(suffix) - 1
    nx = max(old_x, math.isqrt((threshold * old_x + old_y - 1) // old_y)) + offset
    ny = max(old_y, (threshold + nx - 1) // nx) + 2 * offset
    seed = int(seed) % (1 << 64)
    digest = hashlib.sha256(f'{instance_id}:{seed}'.encode('ascii')).digest()
    spacings = [32, 46 + digest[0] % 7, 61 + digest[1] % 7,
                76 + digest[2] % 7, 89 + digest[3] % 6, 100]
    headways = [[0, 6 + digest[i] % 6, 19 + digest[i + 1] % 9,
                 43 + digest[i + 2] % 13, 100] for i in (4, 7)]
    c, _, lines = _line_data(parameters)
    capacity_rows = sum(sum(active) for _, _, _, _, active in _strip_geometry(c, lines, nx))
    return {'id': instance_id, 'target': threshold, 'seed': seed, 'nx': nx, 'ny': ny,
            'variables': nx * (3 + 2 * ny), 'constraints': nx * ny + capacity_rows,
            'capacity_rows': capacity_rows, 'spacing_percentages': spacings,
            'headway_percentages': headways, 'parameters': parameters}


def _mean_weights(degree, count):
    # Integrate the Bernstein basis on each normalized grid interval and take its mean.
    order = degree + 1
    choose = [math.comb(order, k) for k in range(order + 1)]
    denominator = order * count ** degree
    previous = [0] * order
    weights = []
    for edge in range(1, count + 1):
        current = [0] * order
        total = 0
        for k in range(order, 0, -1):
            total += choose[k] * edge ** k * (count - edge) ** (order - k)
            current[k - 1] = total
        weights.append([Fraction(b - a, denominator) for a, b in zip(previous, current)])
        previous = current
    return weights


def _square(values):
    degree = len(values) - 1
    choose = [math.comb(degree, k) for k in range(degree + 1)]
    product = [Fraction(0)] * (2 * degree + 1)
    for i, a in enumerate(values):
        for j, b in enumerate(values):
            weight = Fraction(choose[i] * choose[j], math.comb(2 * degree, i + j))
            product[i + j] += a * b * weight
    return product


def _mass_and_distance(net, length, width):
    rows, cols = len(net), len(net[0])
    weight = length * width / (rows * cols)
    mass = weight * sum(map(sum, net))
    distance = weight * sum(q * (length * (i + 1) / (rows + 1) + width * (j + 1) / (cols + 1))
                            for i, row in enumerate(net) for j, q in enumerate(row))
    return mass, distance


def _catalogue(instance, c, floors, limits, anchor):
    spacings = [anchor * Fraction(q, 100) for q in instance['spacing_percentages']]
    headways = []
    for floor, limit, percentages in zip(floors, limits, instance['headway_percentages']):
        grid = {floor + (c['hi'] - floor) * Fraction(q, 100) for q in percentages}
        if limit is not None:
            grid.update(min(c['hi'], limit / spacing) for spacing in spacings[-2:])
        headways.append(sorted(grid))
    return spacings, headways


def _frontier(instance, c, geometry, means, squares, cruise, bus, stop):
    _, floors, limits, anchor, active = geometry
    spacings, headways = _catalogue(instance, c, floors, limits, anchor)
    walk = sum(means) / (4 * c['vw']) + c['tb'] * c['ht'] * squares[1] / 2
    delays = ((c['ta'] + c['tb']) * squares[0] / 2, c['ta'] * squares[1] / 2)
    candidates = []
    for si, spacing in enumerate(spacings):
        directional = []
        for grid, limited, limit, mean, delay in zip(headways, active, limits, means, delays):
            options = []
            for hi, h in enumerate(grid):
                product = spacing * h
                if limited and product > limit:
                    continue
                cost = cruise / product + h * mean / 2 + delay * product
                options.append((bus * c['t0'] / product, cost, hi))
            directional.append(options)
        stop_cost = stop / spacing
        walk_cost = spacing * walk
        for p_agency, p_cost, pi in directional[0]:
            for d_agency, d_cost, di in directional[1]:
                candidates.append((stop_cost + p_agency + d_agency,
                                   walk_cost + p_cost + d_cost, (si, pi, di)))
    frontier = []
    best_cost = None
    for candidate in sorted(candidates):
        _, cost, _ = candidate
        if best_cost is None or cost < best_cost:
            frontier.append(candidate)
            best_cost = cost
    return frontier


def _positive(values):
    if not np.all(np.isfinite(values) & (values >= MIN_NORMAL)):
        raise FloatingPointError('Binary64 intermediate outside the positive normal range')
    return values


def _float_nonnegative(q):
    return _positive(float(q)) if q else 0.0


def _float_means(weights, coefficients):
    columns = [j for j, q in enumerate(coefficients) if q]
    if not columns:
        return np.zeros(len(weights), dtype=np.float64)
    values = _positive(np.array([float(coefficients[j]) for j in columns]))
    return _positive(np.sum(_positive(weights[:, columns] * values), axis=1))


def _fast_scores(candidates, access_coeff, tail_coeff, prepared, radius):
    wy, wt, weight = prepared
    with np.errstate(over='raise', under='raise', invalid='raise', divide='raise'):
        access = _positive(_float_means(wy, access_coeff))
        tail = _float_means(wt, tail_coeff)
        scores = []
        for candidate in candidates:
            agency, cost, _ = candidate
            reciprocal = _positive(tail + _float_nonnegative(agency))
            product = _positive(access * reciprocal)
            roots = _positive(np.sqrt(product))
            stops = _positive(weight * _positive(np.sum(roots)))
            score = Fraction(float(_positive(stops + _float_nonnegative(cost))))
            error = score * radius
            scores.append((score - error, score + error, candidate))
    return scores


def _exact_scores(candidates, access_coeff, tail_coeff, wy, wt, weight):
    access = [_dot(row, access_coeff) for row in wy]
    tail = [_dot(row, tail_coeff) for row in wt]
    scores = []
    for candidate in candidates:
        agency, cost, _ = candidate
        ticks = 0
        for a, t in zip(access, tail):
            product = a * (t + agency)
            if product <= 0:
                raise ValueError('Cell cost requires positive coefficients')
            ticks += math.isqrt((product.numerator * ROOT_SCALE ** 2) // product.denominator)
        low = cost + weight * Fraction(ticks, ROOT_SCALE)
        high = cost + weight * Fraction(ticks + len(access), ROOT_SCALE)
        scores.append((low, high, candidate))
    return scores


def _outward(q, upward):
    value = float(q)
    while True:
        binary, decimal = Fraction(value), _decimal(value)
        if upward and min(binary, decimal) >= q:
            return value
        if not upward and max(binary, decimal) <= q:
            return value
        value = math.nextafter(value, math.inf if upward else -math.inf)


def advance(instance, history):
    if history != []:
        raise ValueError('Expected empty history')
    if instance.get('scope') == 'continuous_spatial_design_fixed_capacity':
        from continuous528 import solve
        return {'operation': 'finish', 'result': solve(instance)}
    raw = instance['parameters']
    c, nets, lines = _line_data(raw)
    if min(c[key] for key in ('vw', 'vi', 'theta')) <= 0:
        raise ValueError('Invalid speed or value of time')
    if min(c[key] for key in ('ht', 'ta', 'tb', 't0', 'tp', 'td', 'ps')) < 0:
        raise ValueError('Negative time or stop rate')
    rates = {key: _decimal(q) for key, q in raw['capacity_rate_coefficients'].items()}
    bus = (rates['a_m'] + rates['b_m'] * c['K'] + rates['c_m'] * c['theta']) / c['theta']
    km = (rates['a_v'] + rates['b_v'] * c['K']) / c['theta']
    stop = c['ps'] / c['theta']
    if min(bus, km) < 0 or (c['t0'] == 0 and stop == 0) or not any(map(max, lines)):
        raise ValueError('Invalid agency rates or missing positive cell cost coefficients')
    nx, ny = instance['nx'], instance['ny']
    length, width = c['L'], c['W']
    dx, dy = length / nx, width / ny
    rows, cols = len(nets[0]), len(nets[0][0])
    (mp, dp), (md, dd) = [_mass_and_distance(net, length, width) for net in nets]
    fixed = ((dp + dd) / c['vi'] + (c['tp'] + c['ht'] / 2) * mp + c['td'] * md
             + bus * (c['ta'] + c['tb']) * (mp + md))
    squared = [_square(line) for line in lines]
    density = [[p + d for p, d in zip(p_row, d_row)] for p_row, d_row in zip(*nets)]
    tails = [[width * sum(row[j:]) / cols for j in range(cols + 1)] for row in density]
    density_columns, tail_columns = list(zip(*density)), list(zip(*tails))
    wx = _mean_weights(rows - 1, nx)
    wxx = _mean_weights(2 * rows - 2, nx)
    wy = _mean_weights(cols - 1, ny)
    wt = _mean_weights(cols, ny)
    weight = 2 * dy
    # m overcounts the two positive paths entering each product and every reduction.
    m = 2 * ny + 4 * (rows + cols) + 64
    radius = Fraction(8 * m, 1 << 52)
    prepared = None
    if radius < Fraction(1, 4):
        try:
            prepared = (_positive(np.asarray(wy, dtype=np.float64)),
                        _positive(np.asarray(wt, dtype=np.float64)), _positive(float(weight)))
        except (FloatingPointError, OverflowError):
            pass
    choices, undecided = [], []
    minimum_low = attained_low = math.floor(COST_SCALE * fixed)
    attained_high = math.ceil(COST_SCALE * fixed)
    tick_weight = COST_SCALE * dx
    for i, (geometry, x, xx) in enumerate(zip(_strip_geometry(c, lines, nx), wx, wxx)):
        midpoint = geometry[0]
        means = [_dot(line, x) for line in lines]
        squares = [_dot(line, xx) for line in squared]
        cruise = (km + bus / c['vi']) * (width + length * midpoint)
        access_coeff = [_dot(x, column) / (4 * c['vw']) for column in density_columns]
        tail_coeff = [c['t0'] * _dot(x, column) for column in tail_columns]
        candidates = _frontier(instance, c, geometry, means, squares, cruise, bus, stop)
        intervals = None
        if prepared is not None:
            try:
                intervals = _fast_scores(candidates, access_coeff, tail_coeff, prepared, radius)
            except (FloatingPointError, OverflowError):
                pass
        if intervals is None:
            intervals = _exact_scores(candidates, access_coeff, tail_coeff, wy, wt, weight)
        else:
            cutoff = min(high for _, high, _ in intervals)
            contenders = [entry for entry in intervals if entry[0] <= cutoff]
            if len(contenders) == 1:
                intervals = contenders
            else:
                intervals = _exact_scores([entry[2] for entry in contenders], access_coeff,
                                          tail_coeff, wy, wt, weight)
        low, high, candidate = min(intervals, key=lambda entry: (entry[1], entry[2][2]))
        if any(other != candidate and left < high for left, _, other in intervals):
            undecided.append(i)
        minimum_low += math.floor(tick_weight * min(left for left, _, _ in intervals))
        attained_low += math.floor(tick_weight * low)
        attained_high += math.ceil(tick_weight * high)
        choices.append(list(candidate[2]))
    witness = {
        'representation': 'strip_catalogue_with_analytic_stop_spacing',
        'strip_choices': choices,
        'choice_order': ['line_spacing', 'collection_headway', 'distribution_headway'],
        'index_base': 0,
        'boundary': 'Use the right or upper cell at an internal edge and the last cell at the outer edge.',
        'cell_rule': 'Form exact cell coefficients a and A, then set B=sqrt(A/a) and Z=2*sqrt(a*A).',
        'cost_tick_scale': COST_SCALE,
        'finite_lower_ticks': minimum_low,
        'attained_cost_ticks': [attained_low, attained_high],
        'undecided_strips': undecided,
    }
    proof = (
        'The exact Bernstein line midpoint plus a derivative envelope bounds demand on the closed strip. '
        'The maximum line control also bounds demand. Their minimum defines the capacity ceiling. '
        'Both headway floors at the largest catalogue spacing satisfy capacity. Each counted row '
        'rules out the largest spacing with its own maximum headway and the other direction at its floor. '
        'Exact Bernstein moments give the objective of the piecewise constant policy. AM-GM attains '
        'each cell minimum at the witness spacing. The minimized cell cost increases with the agency '
        'coefficient, so a candidate weakly worse in that coefficient and in strip cost G can be removed. '
        'After this dominance check the strips are independent. For normal binary64 scoring, each '
        'conversion or operation is covered by a relative factor 1 plus or minus u with u=2^-52. '
        'Positive sums introduce no cancellation, products combine both input error paths, and square '
        'roots reduce the inherited error. The count m in the code bounds the factors including the '
        'longest reduction. The inverse enclosure of the computed score is covered by relative radius '
        '8*m*u. A range failure or overlapping contenders use rational coefficients and integer square '
        'root enclosures. A candidate discarded by the interval cutoff has a lower endpoint above an '
        'available upper endpoint. Rational strip weights and outward integer cost ticks give a finite '
        'model lower bound and enclose the attained witness cost.'
    )
    if undecided:
        proof += ' The listed strip comparisons overlap, so the selected design is certified feasible.'
    else:
        proof += ' Every selected strip upper endpoint is at or below the lower endpoints of its remaining competitors.'
    return {'operation': 'finish', 'result': {
        'value': float(Fraction(attained_low + attained_high, 2 * COST_SCALE)),
        'sense': 'min', 'claim': 'feasible' if undecided else 'finite_optimal',
        'lower_bound': _outward(Fraction(minimum_low, COST_SCALE), False),
        'upper_bound': _outward(Fraction(attained_high, COST_SCALE), True),
        'witness': witness, 'proof': proof,
    }}
