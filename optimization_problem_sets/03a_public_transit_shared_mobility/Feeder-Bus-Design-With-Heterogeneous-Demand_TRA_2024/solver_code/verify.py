import hashlib
import math
from fractions import Fraction

import numpy as np


_SCALE = 10 ** 15
_UNIT = Fraction(1, 1 << 52)
_NORMAL = np.finfo(np.float64).tiny
_TIERS = {'small': (3, 100), 'medium': (4, 10000), 'large': (3, 1000000)}


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _q(value):
    return Fraction(str(value))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _integers(values):
    return isinstance(values, list) and all(type(value) is int for value in values)


def _mean_basis(degree, bins):
    order = degree + 1
    choose = [math.comb(order, k) for k in range(1, order + 1)]
    divisor = order * bins ** degree
    last = [0] * order
    for edge in range(1, bins + 1):
        terms = [coefficient * edge ** k * (bins - edge) ** (order - k)
                 for k, coefficient in enumerate(choose, 1)]
        current = [0] * order
        running = 0
        for k in range(order - 1, -1, -1):
            running += terms[k]
            current[k] = running
        yield [Fraction(b - a, divisor) for a, b in zip(last, current)]
        last = current


def _square(net):
    degree = len(net) - 1
    controls = [coefficient * math.comb(degree, k) for k, coefficient in enumerate(net)]
    return [sum(controls[i] * controls[k - i]
                for i in range(max(0, k - degree), min(k, degree) + 1))
            / math.comb(2 * degree, k) for k in range(2 * degree + 1)]


def _geometry(lines, nx, length, capacity, floors, ceiling):
    degree = len(lines[0]) - 1
    envelopes = [Fraction(degree, 2 * nx) * max((abs(b - a) for a, b in zip(line, line[1:])), default=0)
                 for line in lines]
    peaks = [max(line) for line in lines]
    choose = [math.comb(degree, k) for k in range(degree + 1)]
    for i in range(nx):
        t = Fraction(2 * i + 1, 2 * nx)
        basis = [coefficient * t ** k * (1 - t) ** (degree - k)
                 for k, coefficient in enumerate(choose)]
        upper = [min(peak, _dot(line, basis) + pad)
                 for peak, line, pad in zip(peaks, lines, envelopes)]
        limit = [capacity / q if q else None for q in upper]
        anchor = min([length] + [q / h for q, h in zip(limit, floors) if q is not None])
        active = sum(q is not None and anchor * ceiling > q for q in limit)
        yield t, limit, anchor, active


def _catalogue(anchor, limits, floors, ceiling, spacing_percent, headway_percent):
    spacing = [anchor * Fraction(k, 100) for k in spacing_percent]
    headways = []
    for limit, floor, percent in zip(limits, floors, headway_percent):
        grid = {floor + (ceiling - floor) * Fraction(k, 100) for k in percent}
        if limit is not None:
            grid.update(min(ceiling, limit / s) for s in spacing[-2:])
        headways.append(sorted(grid))
    return spacing, headways


def _strip_designs(spacing, headways, limits, line_mean, line_square,
                   cruise, vw, ht, ta, tb, dwell, stop, selected):
    p, d = line_mean
    pp, dd = line_square
    walk = (p + d) / (4 * vw) + tb * ht * dd / 2
    delays = ((ta + tb) * pp / 2, ta * dd / 2)
    chosen = None
    pairs = set()
    for i, s in enumerate(spacing):
        terms = []
        for grid, limit, mean, delay in zip(headways, limits, line_mean, delays):
            terms.append([(j, 1 / (s * h), mean * h / 2 + delay * s * h)
                          for j, h in enumerate(grid) if limit is None or s * h <= limit])
        for j, ip, gp in terms[0]:
            for k, id_, gd in terms[1]:
                inverse = ip + id_
                pair = (stop / s + dwell * inverse, s * walk + cruise * inverse + gp + gd)
                pairs.add(pair)
                if selected == [i, j, k]:
                    chosen = pair
    _require(chosen is not None, 'Strip choice is outside the feasible catalogue')
    frontier = []
    for pair in sorted(pairs):
        if not frontier or pair[1] < frontier[-1][1]:
            frontier.append(pair)
    return frontier, chosen


def _positive(values):
    if not np.all(np.isfinite(values) & (values >= _NORMAL)):
        raise FloatingPointError('Outside normal binary64 range')
    return values


def _positive_or_zero(value):
    return _positive(float(value)) if value else 0.0


def _float_means(basis, controls):
    nz = [i for i, value in enumerate(controls) if value]
    if not nz:
        return np.zeros(basis.shape[0], dtype=np.float64)
    coefficients = _positive(np.array([float(controls[i]) for i in nz]))
    return _positive(np.sum(_positive(basis[:, nz] * coefficients), axis=1))


def _exact_cells(pairs, access, tail, ybasis, tbasis, weight, bits):
    a = [_dot(weights, access) for weights in ybasis]
    t = [_dot(weights, tail) for weights in tbasis]
    unit = 1 << bits
    unit_square = unit * unit
    intervals = {}
    for pair in pairs:
        agency, linear = pair
        ticks = 0
        for aj, tj in zip(a, t):
            q = aj * (tj + agency)
            _require(q > 0, 'No attained analytic spacing for a cell')
            ticks += math.isqrt(q.numerator * unit_square // q.denominator)
        intervals[pair] = (linear + weight * Fraction(ticks, unit),
                           linear + weight * Fraction(ticks + len(a), unit))
    return intervals


def _intervals(frontier, chosen, access, tail, ybasis, tbasis, prepared, weight, radius, refine):
    pairs = set(frontier) | {chosen}
    intervals = None
    if prepared is not None:
        try:
            wy, wt, w = prepared
            with np.errstate(over='raise', under='raise', invalid='raise', divide='raise'):
                aq = _float_means(wy, access)
                tq = _float_means(wt, tail)
                intervals = {}
                for pair in pairs:
                    agency, linear = pair
                    total = _positive(tq + _positive_or_zero(agency))
                    roots = np.sqrt(_positive(aq * total))
                    stops = _positive(w * _positive(np.sum(roots)))
                    score = Fraction(float(_positive(stops + _positive_or_zero(linear))))
                    intervals[pair] = (score * (1 - radius), score * (1 + radius))
        except (FloatingPointError, OverflowError):
            intervals = None
    bits = 192 if refine else 96
    if intervals is None:
        return _exact_cells(pairs, access, tail, ybasis, tbasis, weight, bits)
    # The expanded screening intervals also cover the submitted scorer's wider intervals.
    expansion = 12 * radius
    ceiling = min(intervals[pair][1] * (1 + expansion) for pair in frontier)
    shortlist = [pair for pair in frontier if intervals[pair][0] * (1 - expansion) <= ceiling]
    if refine or len(shortlist) > 1:
        exact = _exact_cells(set(shortlist) | {chosen}, access, tail, ybasis, tbasis, weight, bits)
        for pair, (lo, hi) in exact.items():
            old_lo, old_hi = intervals[pair]
            bounds = (max(lo, old_lo), min(hi, old_hi))
            _require(bounds[0] <= bounds[1], 'Numerical enclosures disagree')
            intervals[pair] = bounds
    return intervals


def _recompute(nx, geometry, lines, totals, tails, ybasis, tbasis, prepared, radius,
               length, width, vi, vw, ht, ta, tb, t0, bus, km, stop, floor, ceiling,
               spacing_percent, headway_percent, choices, fixed, refine):
    degree = len(lines[0]) - 1
    squares = [_square(line) for line in lines]
    tick_dx = Fraction(_SCALE, nx) * length
    weight = 2 * width / len(ybasis)
    finite_low = attained_low = math.floor(fixed * _SCALE)
    attained_high = math.ceil(fixed * _SCALE)
    optimal = True
    for (t, limits, anchor, _), wx, wx2, indices in zip(
            geometry, _mean_basis(degree, nx), _mean_basis(2 * degree, nx), choices):
        line_mean = [_dot(line, wx) for line in lines]
        line_square = [_dot(square, wx2) for square in squares]
        cruise = (km + bus / vi) * (width + length * t)
        spacing, headways = _catalogue(anchor, limits, floor, ceiling, spacing_percent, headway_percent)
        frontier, chosen = _strip_designs(spacing, headways, limits, line_mean, line_square,
                                          cruise, vw, ht, ta, tb, bus * t0, stop, indices)
        access = [_dot(wx, column) / (4 * vw) for column in zip(*totals)]
        tail = [t0 * _dot(wx, column) for column in zip(*tails)]
        scores = _intervals(frontier, chosen, access, tail, ybasis, tbasis, prepared, weight, radius, refine)
        lo, hi = scores[chosen]
        finite_low += math.floor(tick_dx * min(scores[pair][0] for pair in frontier))
        attained_low += math.floor(tick_dx * lo)
        attained_high += math.ceil(tick_dx * hi)
        if optimal and any(pair != chosen and scores[pair][0] < hi for pair in frontier):
            optimal = False
    return finite_low, attained_low, attained_high, optimal


def _cubic_controls(points):
    """Exact Bézier controls of the two uniform not-a-knot spline halves."""
    n = len(points)
    _require(n >= 8 and n % 2 == 0, 'Expected even nodal dimension >= 8')
    for p in (points[:n//2], points[n//2-1:]):
        # Not-a-knot eliminates the two outer second derivatives. At the first
        # and last inner knots this leaves M_i = p[i-1]-2*p[i]+p[i+1].
        count = len(p)
        diff = [p[i-1]-2*p[i]+p[i+1] for i in range(1, count-1)]
        m = [None, diff[0]] + [None]*(count-4) + [diff[-1], None]
        slopes = [None, Fraction(0)]
        for i in range(2, count-2):
            den = 4 - slopes[-1]
            m[i] = (6*diff[i-1]-m[i-1])/den
            slopes.append(1/den)
        for i in range(count-3, 1, -1):
            m[i] -= slopes[i]*m[i+1]
        m[0], m[-1] = 2*m[1]-m[2], 2*m[-2]-m[-3]
        for i, (a, b) in enumerate(zip(p, p[1:])):
            yield from (a, (2*a+b)/3-(2*m[i]+m[i+1])/18,
                        (a+2*b)/3-(m[i]+2*m[i+1])/18, b)


def _continuous_design(w, nx, ny, lines, floors, ceiling, capacity, nets, dwell, stop, bus):
    """Check (15c)-(15f) on the original continuous domain, independently of the finite objective."""
    def number(x):
        _require(type(x) in (int, float) and math.isfinite(x), 'Expected finite physical control')
        return _q(x)

    def outcome(ok, message):
        return dict(passed=False, feasibility_passed=ok, objective_verified=False, optimality_passed=None,
                    scope='continuous design, Bernstein demand, equations (15c)-(15f)',
                    issues=[message], reason=message, value=None)

    rep = w['representation']
    rows = w['strip_choices']
    order = w['choice_order']
    _require(type(rows) is list and rows and w['undecided_strips'] == []
             and type(w['index_base']) is int and w['index_base'] == 0, 'Missing continuous controls')
    if rep == 'nodal_interpolation':
        _require(w['boundary'] == 'closed rectangle including endpoint nodes'
                 and w['cell_rule'] == 'Not-a-knot cubic splines in x and tensor product splines in xy. '
                 'Fit each axis separately on each half, sharing the midpoint node. Each axis has n/2-1 '
                 'equal intervals before its midpoint and n/2 after it, n=nx or ny'
                 and order == ['S_I', 'H_Ip', 'H_Id', 'B_by_y'] and len(rows) == nx
                 and all(type(r) is list and len(r) == 4 and type(r[3]) is list and len(r[3]) == ny
                         for r in rows), 'Unsupported nodal interpolation rule or dimensions')
        columns = [list(_cubic_controls([number(r[j]) for r in rows])) for j in range(3)]
        stops = [list(_cubic_controls(list(map(number, r[3])))) for r in rows]
        _require(all(min(_cubic_controls(col)) > 0 for col in zip(*stops)),
                 'The tensor spline enclosure does not prove positive stop spacing')
    elif rep == 'uniform_piecewise_quadratic':
        _require(w['boundary'] == 'Continuous quadratic interpolation through each triple of nodes '
                 '2j,2j+1,2j+2 at x_i=i*L/(nx-1), including endpoints.'
                 and w['cell_rule'] == 'Pointwise B=sqrt(D/A), where A is total density/(4*v_W), and D is '
                 'tau_0 times total onboard flow plus (pi_s+pi_m*tau_0*(1/Hp+1/Hd))/(theta*S).'
                 and order == ['spacing', 'collection_headway', 'distribution_headway']
                 and len(rows) == nx and nx >= 3 and nx % 2 == 1
                 and all(type(r) is list and len(r) == 3 for r in rows),
                 'Unsupported quadratic interpolation rule or dimensions')
        _require(all(min(row) > 0 for net in nets for row in net) and stop + dwell*bus > 0,
                 'Could not bound the stop rule away from zero')
        columns = []
        for column in zip(*rows):
            c = list(map(number, column))
            columns.append(c + [2*c[i]-(c[i-1]+c[i+1])/2 for i in range(1, nx-1, 2)])
    elif rep == (f'{len(rows)} equal x strips in increasing x; interpolate reciprocal spacing linearly '
                 'between endpoints, constant headways; bilinear uniform demand nodes'):
        _require(w['boundary'] == 'left closed, right open except final closed interval on each axis'
                 and order == ['S_I_left', 'S_I_right', 'H_Ip', 'H_Id']
                 and all(type(r) is list and len(r) == 4 for r in rows),
                 'Missing reciprocal spacing endpoints or headways')
        # Left endpoints belong to their strips. A single exact overload suffices
        # even when the submitted stop rule would need a separate positivity proof.
        for i, row in enumerate(rows):
            left, right, hp, hd = map(number, row)
            t = Fraction(i, len(rows))
            for name, line, h in zip(('collection', 'distribution'), lines, (hp, hd)):
                d = len(line)-1
                flow = sum(a*math.comb(d,j)*t**j*(1-t)**(d-j) for j,a in enumerate(line))
                if flow*left*h > capacity:
                    return outcome(False, f'{name} load {float(flow*left*h):.12g} exceeds capacity '
                                   f'{capacity} at x/L={t} (zero-based strip {i}, left endpoint)')
        raise ValueError('No endpoint violation found. Interior reciprocal spacing not certified.')
    else:
        raise ValueError('Unsupported continuous representation. No controls rounded to catalogue indices.')
    # Convex-hull bounds are sufficient only. An inconclusive bound is not a counterexample.
    _require(min(columns[0]) > 0, 'Could not prove positive spacing')
    for heads, line, floor in zip(columns[1:], lines, floors):
        _require(min(heads) >= floor and max(heads) <= ceiling and
                 max(columns[0])*max(heads)*max(line) <= capacity,
                 'Continuous headway or load enclosure inconclusive')
    return outcome(True, 'Continuous design constraints verified. The finite catalogue cost '
                   'and objective certificate do not apply to interpolated controls.')


def verify(instance, proposal, history):
    nvars = nrows = 0
    try:
        _require(history == [], 'Expected empty history')
        if instance.get('scope')=='continuous_spatial_design_fixed_capacity':
            from certify528 import check_continuous
            return check_continuous(instance, proposal)
        ident = instance['id']
        tier, _, suffix = ident.partition('_')
        count, target = _TIERS[tier]
        _require(suffix in {f'{i:02d}' for i in range(1, count + 1)}, 'Unexpected instance ID')
        nx, ny = instance['nx'], instance['ny']
        _require(type(nx) is int and type(ny) is int and min(nx, ny) > 0, 'Invalid grid dimensions')
        nvars = nx * (3 + 2 * ny)
        nrows = nx * ny
        _require(type(instance['target']) is int and instance['target'] == target and nrows >= target,
                 'Incorrect tier threshold or insufficient cells')
        seed = instance['seed']
        _require(type(seed) is int and 0 <= seed < 1 << 64, 'Invalid normalized seed')
        digest = hashlib.sha256(f'{ident}:{seed}'.encode('ascii')).digest()
        spacing_percent = [32, 46 + digest[0] % 7, 61 + digest[1] % 7,
                           76 + digest[2] % 7, 89 + digest[3] % 6, 100]
        headway_percent = [[0, 6 + digest[i] % 6, 19 + digest[i + 1] % 9,
                            43 + digest[i + 2] % 13, 100] for i in (4, 7)]
        _require(instance['spacing_percentages'] == spacing_percent
                 and instance['headway_percentages'] == headway_percent, 'Catalogue differs from ID and seed')
        p = instance['parameters']
        names = ('region_length', 'region_width', 'bus_capacity', 'walking_speed',
                 'bus_cruise_speed', 'trunk_headway', 'minimum_feeder_headway', 'maximum_feeder_headway',
                 'fixed_stop_time', 'alighting_time', 'boarding_time', 'feeder_to_trunk_transfer_delay',
                 'trunk_to_feeder_transfer_delay', 'value_of_time', 'stop_cost_rate')
        length, width, cap, vw, vi, ht, hlo, hhi, t0, ta, tb, tp, td, theta, ps = (_q(p[key]) for key in names)
        floors = (hlo, max(hlo, ht))
        _require(min(length, width, cap, vw, vi, theta) > 0 and 0 < floors[0] <= floors[1] <= hhi,
                 'Invalid service geometry or headway range')
        _require(min(ht, ta, tb, tp, td, t0, ps) >= 0, 'Negative time or stop fare input')
        coeff = p['capacity_rate_coefficients']
        am, bm, cm, av, bv = (_q(coeff[key]) for key in ('a_m', 'b_m', 'c_m', 'a_v', 'b_v'))
        bus, km, stop = (am + bm * cap + cm * theta) / theta, (av + bv * cap) / theta, ps / theta
        _require(min(bus, km) >= 0 and (stop > 0 or t0 > 0), 'Invalid agency costs or unattained stop minimum')
        nets = [[[_q(q) for q in row] for row in p[key]]
                for key in ('collection_demand', 'distribution_demand')]
        nr = len(nets[0])
        nc = len(nets[0][0]) if nr else 0
        _require(min(nr, nc) > 0 and all(len(net) == nr for net in nets)
                 and all(len(row) == nc and min(row) >= 0 for net in nets for row in net),
                 'Invalid Bernstein control net')
        lines = [[width * sum(row) / nc for row in net] for net in nets]
        _require(any(map(max, lines)), 'All demand is zero')
        geometry = list(_geometry(lines, nx, length, cap, floors, hhi))
        capacity_rows = sum(item[3] for item in geometry)
        nrows += capacity_rows
        for field, expected in (('variables', nvars), ('constraints', nrows), ('capacity_rows', capacity_rows)):
            _require(type(instance[field]) is int and instance[field] == expected, 'Wrong count for ' + field)
        if 'operation' in proposal or 'result' in proposal:
            _require(proposal['operation'] == 'finish', 'Expected a finished proposal')
            result = proposal['result']
        else:
            result = proposal
        claim = result['claim']
        _require(result['sense'] == 'min' and claim in ('finite_optimal', 'feasible'), 'Invalid sense or claim scope')
        _require(isinstance(result['proof'], str) and bool(result['proof'].strip()), 'Missing proof')
        witness = result['witness']
        if witness['representation'] != 'strip_catalogue_with_analytic_stop_spacing':
            return _continuous_design(witness, nx, ny, lines, floors, hhi, cap, nets, t0, stop, bus)
        columns = ['line_spacing', 'collection_headway', 'distribution_headway']
        order = witness['choice_order']
        base = witness['index_base']
        _require(isinstance(order, list) and len(order) == 3 and all(c in order for c in columns),
                 'Expected a permutation of line_spacing, collection_headway, distribution_headway')
        _require(type(base) is int and base in (0, 1), 'Expected explicit zero- or one-based indices')
        _require(witness['boundary'] == 'Use the right or upper cell at an internal edge and the last cell at the outer edge.'
                 and witness['cell_rule'] == 'Form exact cell coefficients a and A, then set B=sqrt(A/a) and Z=2*sqrt(a*A).',
                 'Invalid boundary or cell rule')
        choices = witness['strip_choices']
        _require(isinstance(choices, list) and len(choices) == nx
                 and all(_integers(row) and len(row) == 3 for row in choices), 'Wrong strip choice dimensions')
        # Reindex only declared catalogue indices, never physical decisions.
        indices = [order.index(c) for c in columns]
        choices = [[row[j] - base for j in indices] for row in choices]
        undecided = witness['undecided_strips']
        _require(_integers(undecided) and undecided == sorted(set(undecided))
                 and all(base <= i < nx + base for i in undecided)
                 and (claim == 'feasible' or not undecided), 'Invalid unresolved strip list')
        at_ticks = witness['attained_cost_ticks']
        min_ticks = witness['finite_lower_ticks']
        _require(type(witness['cost_tick_scale']) is int and witness['cost_tick_scale'] == _SCALE
                 and _integers(at_ticks) and len(at_ticks) == 2 and type(min_ticks) is int
                 and 0 <= min_ticks <= at_ticks[0] <= at_ticks[1], 'Invalid objective tick certificate')
        for field, tick, upper in (('lower_bound', min_ticks, False), ('upper_bound', at_ticks[1], True)):
            bound = result[field]
            if bound is not None:
                _require(type(bound) in (int, float) and math.isfinite(bound), 'Invalid ' + field)
                exact = Fraction(tick, _SCALE)
                outward = min(Fraction(bound), _q(bound)) >= exact if upper else max(Fraction(bound), _q(bound)) <= exact
                _require(outward, 'Nonconservative ' + field)
        value = result['value']
        _require(type(value) in (int, float) and math.isfinite(value)
                 and value == float(Fraction(sum(at_ticks), 2 * _SCALE)), 'Incorrect reported objective midpoint')
        fixed = Fraction(0)
        area_weight = length * width / (nr * nc)
        for net, transfer in zip(nets, (tp + ht / 2, td)):
            for i, row in enumerate(net):
                for j, demand in enumerate(row):
                    distance = length * Fraction(i + 1, nr + 1) + width * Fraction(j + 1, nc + 1)
                    fixed += area_weight * demand * (distance / vi + transfer + bus * (ta + tb))
        totals = [[a + b for a, b in zip(row_p, row_d)] for row_p, row_d in zip(*nets)]
        tails = []
        for row in totals:
            reverse_tail = [Fraction(0)]
            for density in reversed(row):
                reverse_tail.append(reverse_tail[-1] + width * density / nc)
            tails.append(reverse_tail[::-1])
        ybasis, tbasis = list(_mean_basis(nc - 1, ny)), list(_mean_basis(nc, ny))
        # Positive operation paths have at most ny + 2*(nr+nc) + 32 relative factors.
        # Four times that factor count covers the inverse error bound around each score.
        radius = 4 * (ny + 2 * (nr + nc) + 32) * _UNIT
        prepared = None
        if radius < Fraction(1, 64):
            try:
                prepared = (_positive(np.asarray(ybasis, dtype=np.float64)),
                            _positive(np.asarray(tbasis, dtype=np.float64)), _positive(float(2 * width / ny)))
            except (FloatingPointError, OverflowError):
                pass
        for refine in (False, True):
            low, att_low, att_high, optimal = _recompute(
                nx, geometry, lines, totals, tails, ybasis, tbasis, prepared, radius,
                length, width, vi, vw, ht, ta, tb, t0, bus, km, stop, floors, hhi,
                spacing_percent, headway_percent, choices, fixed, refine)
            issues = []
            if min_ticks > low:
                issues.append('Finite-model lower certificate is unsupported')
            if at_ticks[0] > att_low or at_ticks[1] < att_high:
                issues.append('Attained value is outside the verified witness enclosure')
            left, right = Fraction(att_low, _SCALE), Fraction(att_high, _SCALE)
            tolerance = (16 * radius + 4 * _UNIT) * max(Fraction(1), abs(right)) + Fraction(2 * (nx + 1), _SCALE)
            if not left - tolerance <= Fraction(value) <= right + tolerance:
                issues.append('Reported objective differs from reconstructed cost')
            if claim == 'finite_optimal' and not optimal:
                issues.append('A strip comparison does not certify the claimed finite optimum')
            if not issues:
                return {'passed': True, 'issues': [], 'value': float((left + right) / 2),
                        'variables': nvars, 'constraints': nrows}
        return {'passed': False, 'issues': issues, 'value': float((left + right) / 2),
                'variables': nvars, 'constraints': nrows}
    except (KeyError, TypeError, ValueError, ArithmeticError, IndexError, AttributeError) as exc:
        return {'passed': False, 'issues': [str(exc)], 'value': None,
                'variables': nvars, 'constraints': nrows}