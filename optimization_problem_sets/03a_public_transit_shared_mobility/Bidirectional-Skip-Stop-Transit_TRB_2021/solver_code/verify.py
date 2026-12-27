from fractions import Fraction
from itertools import product
import math


_KEYS = ('L', 'K', 'H_min', 'tau', 'walking_speed', 'cruise_speed',
         'transfer_penalty', 'vehicle_distance_cost', 'vehicle_time_cost',
         'line_infrastructure_cost', 'stop_infrastructure_cost', 'value_of_time')
_TIERS = {f'{tier}_{i:02d}': target
          for tier, size, target in (('small', 3, 100), ('medium', 4, 10000),
                                     ('large', 3, 1000000))
          for i in range(1, size + 1)}
_CATALOG = [[s, t] for s in (40, 55, 70, 90) for t in (1, 3, 6, 10)]


def _require(condition, issue):
    if not condition:
        raise ValueError(issue)


def _number(x):
    return type(x) is int or (type(x) is float and math.isfinite(x))


def _menus(p, anchors, quantum):
    menus = []
    for direction in range(2):
        peak = max(row[2 + direction] for row in anchors)
        _require(peak > 0, 'nonpositive baseline peak')
        upper = math.floor(3600 * p['K'] * quantum / peak)
        choices = []
        for m in range(1, 5):
            threshold = p['H_min'] + (p['tau'] if m > 1 else 0)
            lower = math.ceil(3600 * threshold)
            if lower > upper:
                choices.append([])
            else:
                gap = upper - lower
                choices.append(sorted({lower, lower + gap // 3,
                                       lower + (2 * gap) // 3, upper}))
        menus.append(choices)
    return menus


def _coefficients(p, m, seconds, catalog):
    h = [Fraction(x, 3600) for x in seconds]
    shares = [Fraction(k - 1, k) for k in m]
    value_of_time = p['value_of_time']
    rows = []
    for cm, t in catalog:
        s = Fraction(cm, 100)
        span = t * s
        dwell_stops = [1 + Fraction(t - 1, k) for k in m]
        inverse_speed = [1 / p['cruise_speed'] + p['tau'] * k / span
                         for k in dwell_stops]
        backtrack = [r * Fraction((t - 1) ** 2, t ** 3) / s for r in shares]
        endpoints = []
        for d in range(2):
            access = s / (4 * p['walking_speed'])
            wait = (2 * m[d] - 1) * h[d] / 4 - (m[d] - 1) * h[d] / (2 * t)
            transfer = p['transfer_penalty'] * shares[d] * (Fraction(1, 2) - Fraction(2 * t - 1, 2 * t * t))
            endpoints.append(access + wait + transfer)
        bay_wait = (m[1] * h[1] - m[0] * h[0]) * (backtrack[0] - backtrack[1]) / 2
        extra_ride = span / (3 * p['cruise_speed']) + p['tau'] * sum(dwell_stops) / 6
        bay_cost = bay_wait + extra_ride * sum(backtrack)
        agency = (p['vehicle_distance_cost'] * sum(1 / x for x in h)
                  + p['vehicle_time_cost'] * sum(q / x for q, x in zip(inverse_speed, h))
                  + 2 * p['line_infrastructure_cost'] + p['stop_infrastructure_cost'] / s) / value_of_time
        rows.append((span * sum(backtrack) / 2,
                     (*endpoints, inverse_speed[0], inverse_speed[0], bay_cost, agency)))
    denominator = math.lcm(*(q.denominator for _, weights in rows for q in weights))
    weights = [(a.numerator, a.denominator, tuple(int(q * denominator) for q in row))
               for a, row in rows]
    return denominator, weights


def _windows(geometry, modes, seconds, capacity, size, scale):
    start, step = geometry
    windows = {}
    for mode, (add_num, add_den, weights) in enumerate(modes):
        bay0, bay1 = start[4 + mode], step[4 + mode]
        first, last = 0, size - 1
        for d, h in enumerate(seconds):
            factor = h * capacity.denominator
            room = 3600 * capacity.numerator * add_den * scale - factor * (add_den * start[2 + d] + add_num * bay0)
            change = factor * (add_den * step[2 + d] + add_num * bay1)
            if change > 0:
                last = min(last, room // change)
            elif change < 0:
                first = max(first, -(room // (-change)))
            elif room < 0:
                last = -1
        if first <= last:
            intercept = sum(q * x for q, x in zip(weights, start[:4] + (bay0, scale)))
            slope = sum(q * x for q, x in zip(weights, step[:4] + (bay1,)))
            windows[mode] = first, last, intercept, slope
    return windows


def _sum_line(a, b, first, last):
    count = last - first + 1
    return count * a + b * (count * (first + last) // 2)


def _minimum_on_span(windows, size):
    cuts = {0, size}
    for first, last, _, _ in windows.values():
        cuts.update((first, last + 1))
    cuts = sorted(cuts)
    total = 0
    for first, end in zip(cuts, cuts[1:]):
        by_slope = {}
        for low, high, a, b in windows.values():
            if low <= first <= high:
                by_slope[b] = min(a, by_slope.get(b, a))
        if not by_slope:
            return None
        hull = []
        for b in sorted(by_slope, reverse=True):
            a = by_slope[b]
            while hull:
                old_a, old_b, old_start = hull[-1]
                crossing = -((old_a - a) // (old_b - b))
                if crossing > old_start:
                    break
                hull.pop()
            if not hull:
                crossing = first
            if crossing < end:
                hull.append((a, b, crossing))
        for i, (a, b, left) in enumerate(hull):
            right = hull[i + 1][2] if i + 1 < len(hull) else end
            total += _sum_line(a, b, left, right - 1)
    return total


def _global_minimum(p, menus, catalog, geometry, size, scale, strips):
    best = None
    for m0, m1 in product(range(1, 5), repeat=2):
        for seconds in product(menus[0][m0 - 1], menus[1][m1 - 1]):
            den, modes = _coefficients(p, (m0, m1), seconds, catalog)
            total = 0
            for block in geometry:
                windows = _windows(block, modes, seconds, p['K'], size, scale)
                subtotal = _minimum_on_span(windows, size)
                if subtotal is None:
                    break
                total += subtotal
            else:
                objective = Fraction(total, den * scale * strips) * p['L']
                if best is None or objective < best:
                    best = objective
    return best


def verify(instance, proposal, history):
    variables = constraints = 0
    value = None
    primal_checked = objective_checked = False
    optimum = None
    try:
        _require(history == [], 'expected empty history')
        anchors = instance['periodic_anchors']
        catalog = instance['catalog_cm_and_stops']
        menus = instance['headway_seconds_by_direction_and_count']
        size = instance['strips_per_anchor_span']
        quantum = instance['field_quantum_denominator']
        _require(type(size) is int and size > 0, 'invalid strip dimension')
        _require(isinstance(anchors, list) and len(anchors) == 32, 'invalid anchor dimension')
        _require(isinstance(menus, list) and len(menus) == 2, 'invalid direction dimension')
        _require(catalog == _CATALOG and all(type(x) is int for row in catalog for x in row),
                 'incorrect local design catalog')
        directions = len(menus)
        strips = len(anchors) * size
        variables = 2 * directions + 3 * strips
        constraints = 2 * strips
        target = _TIERS[instance['id']]
        _require(type(instance['target']) is int and instance['target'] == target,
                 'incorrect tier target')
        _require(size == (target + len(anchors) - 1) // len(anchors), 'incorrect strip refinement')
        for key, actual in (('strips', strips), ('variables', variables), ('constraints', constraints)):
            _require(type(instance[key]) is int and instance[key] == actual, f'incorrect {key} count')
        _require(min(variables, constraints) >= target, 'tier threshold is not met')
        _require(type(quantum) is int and quantum == 1000000, 'incorrect anchor quantum')
        _require(all(isinstance(row, list) and len(row) == 2 * directions + len(catalog)
                     and all(type(x) is int and x >= 0 for x in row) for row in anchors),
                 'invalid quantized anchor fields')
        raw = instance['parameters']
        _require(all(_number(raw[k]) for k in _KEYS), 'invalid physical parameter')
        p = {k: Fraction(str(raw[k])) for k in _KEYS}
        positive = ('L', 'K', 'H_min', 'walking_speed', 'cruise_speed', 'value_of_time')
        _require(all(p[k] >= 0 for k in _KEYS) and all(p[k] > 0 for k in positive),
                 'physical parameter outside its domain')
        expected = _menus(p, anchors, quantum)
        _require(menus == expected, 'incorrect dispatch menus')
        _require(all(type(h) is int for direction in menus for menu in direction for h in menu),
                 'invalid dispatch menu entry')
        _require(all(any(direction) for direction in menus), 'a direction has no dispatch choice')
        scale = 2 * size * quantum
        geometry = []
        for i, left in enumerate(anchors):
            right = anchors[(i + 1) % len(anchors)]
            start = tuple((2 * size - 1) * a + b for a, b in zip(left, right))
            step = tuple(2 * (b - a) for a, b in zip(left, right))
            geometry.append((start, step))
        if 'operation' in proposal:
            _require(proposal['operation'] == 'finish', 'expected a finished proposal')
            result = proposal['result']
        else:
            result = proposal
        claim = result['claim']
        _require(result['sense'] == 'min' and claim in ('finite_optimal', 'feasible'),
                 'incorrect sense or unsupported claim')
        description = result['proof']
        if isinstance(description, dict):
            description = description.get('method')
        _require(isinstance(description, str) and bool(description.strip()), 'missing proof description')
        witness = result['witness']
        m, seconds = witness['m'], witness['H_seconds']
        _require(witness['direction_order'] == ['cw', 'ccw'], 'incorrect direction order')
        _require(isinstance(m, list) and len(m) == directions
                 and all(type(x) is int and 1 <= x <= 4 for x in m), 'invalid line counts')
        _require(isinstance(seconds, list) and len(seconds) == directions
                 and all(type(h) is int and h in menus[d][m[d] - 1] for d, h in enumerate(seconds)),
                 'infeasible headways')
        den, modes = _coefficients(p, m, seconds, catalog)
        windows = [_windows(block, modes, seconds, p['K'], size, scale) for block in geometry]
        runs = witness['runs_exclusive_end_and_catalog_index']
        _require(isinstance(runs, list) and 0 < len(runs) <= strips, 'invalid witness runs')
        total, current = 0, 0
        for run in runs:
            _require(isinstance(run, list) and len(run) == 2, 'invalid witness run')
            end, mode = run
            _require(type(end) is int and current < end <= strips and type(mode) is int
                     and 0 <= mode < len(catalog), 'invalid witness run endpoints or catalog index')
            while current < end:
                block, local = divmod(current, size)
                stop = min(end, (block + 1) * size)
                last = stop - block * size - 1
                window = windows[block].get(mode)
                _require(window is not None and window[0] <= local <= last <= window[1],
                         f'capacity violation in run at strip {current}')
                total += _sum_line(window[2], window[3], local, last)
                current = stop
        _require(current == strips, 'witness does not cover the corridor')
        exact = Fraction(total, den * scale * strips) * p['L']
        value = float(exact)
        primal_checked = True
        # Check the selected design independently of any reported cost.
        # An incorrect rational certificate must not hide a valid design.
        if claim == 'finite_optimal' or result.get('lower_bound') is not None:
            optimum = _global_minimum(p, menus, catalog, geometry, size, scale, strips)
        if claim == 'finite_optimal' or 'exact_objective' in witness:
            fraction = witness.get('exact_objective')
            if isinstance(fraction, str):
                fraction = fraction.split('/')
            # A common numerator/denominator factor does not change the witness.
            # Never compare exact certificates via their float projections.
            _require(isinstance(fraction, list) and len(fraction) == 2
                     and all(type(t) is int or (type(t) is str and t.isascii()
                             and t.lstrip('-').isdigit() and t.count('-') <= 1)
                             for t in fraction)
                     and int(fraction[1]) > 0
                     and Fraction(int(fraction[0]), int(fraction[1])) == exact,
                     'incorrect exact witness objective')
        _require(_number(result['value']) and result['value'] == value and math.isfinite(value),
                 'incorrect reported objective')
        objective_checked = True
        lower, upper = result['lower_bound'], result['upper_bound']
        _require(lower is None or _number(lower), 'invalid lower bound')
        _require(upper is None or _number(upper), 'invalid upper bound')
        if upper is not None:
            _require(Fraction(upper) >= exact, 'upper bound excludes the attained objective')
        if claim == 'finite_optimal':
            _require(lower is not None and upper is not None, 'missing optimality bounds')
        if claim == 'finite_optimal' or lower is not None:
            _require(optimum is not None, 'no feasible finite-model design')
            if claim == 'finite_optimal':
                _require(exact == optimum, 'witness is not a finite-model optimum')
            if lower is not None:
                _require(Fraction(lower) <= optimum, 'invalid lower bound on the finite optimum')
    except (ValueError, KeyError, TypeError, IndexError, OverflowError, ZeroDivisionError) as exc:
        # Preserve the independent primal finding after all strip capacities,
        # dispatch menus and corridor coverage have passed. No objective or
        # certificate claim is inferred from that finding.
        return {'passed': False, 'issues': [str(exc)], 'value': value,
                'feasibility_passed': True if primal_checked else None,
                'objective_verified': objective_checked if primal_checked else None,
                'recomputed_objective_exact': str(exact) if primal_checked else None,
                'finite_optimum_exact': str(optimum) if optimum is not None else None,
                'decision_attains_finite_optimum': (exact == optimum) if optimum is not None else None,
                'variables': variables, 'constraints': constraints}
    return {'passed': True, 'issues': [], 'value': value,
            'variables': variables, 'constraints': constraints}
