#!/usr/bin/env python3
"""05_solver.py: complete ADP-2, equations (10)--(23).

Dependencies: gurobipy and mpmath. mpmath is used only for fixed numerical
preprocessing, never as an optimizer. No instance or solve is embedded.

The author-defined revenue/reach approximations are retained. This program does
not assert equivalence to ADP-0 or ADP-1. Supplied knots are checked against their
defining integral equations; all LP coefficients are recomputed.
"""
import argparse
import heapq
import json
import math
import sys
import time
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache


DERIVED_ATOL = '1e-8'
DERIVED_RTOL = '1e-8'
KNOT_TOL = '2e-8'
QUAD_RTOL = '1e-13'
CROSS_PRECISION_RTOL = '1e-11'


class ValidationError(ValueError):
    pass


def required(data, path):
    current = data
    traversed = []
    for key in path.split('.'):
        traversed.append(key)
        if not isinstance(current, dict) or key not in current:
            raise ValidationError('Missing required nested field: ' + '.'.join(traversed))
        current = current[key]
    return current


def numeric(value, label):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        raise ValidationError(label + ' must be a finite JSON number')
    if isinstance(value, Decimal):
        finite = value.is_finite()
    elif isinstance(value, int):
        finite = True
    else:
        finite = math.isfinite(value)
    if not finite:
        raise ValidationError(label + ' must be finite')
    return value


def exact_keys(value, keys, label):
    if not isinstance(value, dict):
        raise ValidationError(label + ' must be an object')
    expected = set(keys)
    actual = set(value)
    if actual != expected:
        raise ValidationError('{} has incorrect keys; missing={}, extra={}'.format(
            label, sorted(expected - actual), sorted(actual - expected)))
    return value


def identifiers(value, label, nonempty=False):
    if not isinstance(value, list):
        raise ValidationError(label + ' must be an array')
    if any(not isinstance(x, str) or x == '' for x in value):
        raise ValidationError(label + ' must contain nonempty string identifiers')
    if len(set(value)) != len(value):
        raise ValidationError(label + ' contains duplicate identifiers')
    if nonempty and not value:
        raise ValidationError(label + ' must be nonempty')
    return value


def number_map(data, path, keys):
    obj = exact_keys(required(data, path), keys, path)
    return {k: numeric(obj[k], '{}[{}]'.format(path, repr(k))) for k in keys}


def array_map(data, path, keys, length):
    obj = exact_keys(required(data, path), keys, path)
    result = {}
    for key in keys:
        arr = obj[key]
        if not isinstance(arr, list) or len(arr) != length:
            raise ValidationError('{}[{}] must have length {}'.format(path, repr(key), length))
        result[key] = [numeric(x, '{}[{}][{}]'.format(path, repr(key), i))
                       for i, x in enumerate(arr)]
    return result


def load_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValidationError('Duplicate JSON object key: ' + repr(key))
        obj[key] = value
    return obj


def reject_constant(value):
    raise ValidationError('Nonfinite JSON constant is forbidden: ' + value)


def validate_structure(data):
    if not isinstance(data, dict):
        raise ValidationError('The instance root must be an object')
    md = required(data, 'metadata')
    if not isinstance(md, dict):
        raise ValidationError('metadata must be an object')
    for key in ('instance_id', 'size', 'generator'):
        if not isinstance(required(data, 'metadata.' + key), str):
            raise ValidationError('metadata.' + key + ' must be a string')
    if md['size'] not in ('small', 'medium', 'large'):
        raise ValidationError('metadata.size must be small, medium, or large')
    for key in ('scale', 'seed'):
        if type(required(data, 'metadata.' + key)) is not int:
            raise ValidationError('metadata.' + key + ' must be an integer')
    if md['scale'] < 1:
        raise ValidationError('metadata.scale must be positive')

    d = {}
    for key in ('V', 'J', 'W'):
        d[key] = identifiers(required(data, 'sets.' + key), 'sets.' + key, key == 'V')
    V, J, W = d['V'], d['J'], d['W']
    for label, campaigns, internal, nonempty in (
            ('targets.guaranteed', J, 'tj', True),
            ('targets.non_guaranteed', W, 'tw', False)):
        incidence = exact_keys(required(data, label), campaigns, label)
        d[internal] = {}
        for campaign in campaigns:
            target = identifiers(incidence[campaign], label + '[' + repr(campaign) + ']', nonempty)
            if not set(target).issubset(set(V)):
                raise ValidationError(label + '[' + repr(campaign) + '] references an unknown segment')
            d[internal][campaign] = target
    needed = {v for j in J for v in d['tj'][j]}
    d['U'] = [v for v in V if v in needed]
    d['jv'] = {v: [] for v in V}
    d['wv'] = {v: [] for v in V}
    for j in J:
        for v in d['tj'][j]:
            d['jv'][v].append(j)
    for w in W:
        for v in d['tw'][w]:
            d['wv'][v].append(w)

    for internal, path, keys in (
            ('D', 'campaigns.guaranteed.demand', J),
            ('R', 'campaigns.guaranteed.reach', J),
            ('B', 'campaigns.non_guaranteed.budget', W),
            ('N', 'segments.population', V),
            ('mu', 'segments.mean_supply', V),
            ('width', 'segments.supply_half_width', V),
            ('risk_d', 'risk.delivery', J),
            ('risk_r', 'risk.reach', J),
            ('serialized_Gd', 'derived.Gamma_delivery', J),
            ('serialized_Gr', 'derived.Gamma_reach', J)):
        d[internal] = number_map(data, path, keys)
    d['phi'] = numeric(required(data, 'slots_per_page'), 'slots_per_page')
    if d['phi'] < 1:
        raise ValidationError('slots_per_page must be at least 1; integrality is not required')
    d['risk'] = numeric(required(data, 'risk.revenue'), 'risk.revenue')
    d['serialized_G'] = numeric(required(data, 'derived.Gamma'), 'derived.Gamma')
    for label, values in (('risk.revenue', [d['risk']]),
                          ('risk.delivery', d['risk_d'].values()),
                          ('risk.reach', d['risk_r'].values())):
        if any(x < 0 or x > 1 for x in values):
            raise ValidationError(label + ' must have values in [0,1]')
    for v in V:
        if d['width'][v] < 0:
            raise ValidationError('Negative supply half-width for segment ' + repr(v))
    for v in d['U']:
        if d['width'][v] <= 0:
            raise ValidationError('Reach construction requires positive half-width for ' + repr(v))
        N = d['N'][v]
        if N == 0 or 0 < N < 1:
            raise ValidationError('The printed reach power is not defined throughout its domain for N=' + str(N))
        if N == 1 and Fraction(d['mu'][v]) - Fraction(d['width'][v]) <= 0:
            raise ValidationError('N=1 requires mu-half_width>0; no exceptional endpoint-power convention is supplied')

    rates = exact_keys(required(data, 'revenue.rate'), W, 'revenue.rate')
    d['rate'] = {}
    for w in W:
        inner = exact_keys(rates[w], d['tw'][w], 'revenue.rate[' + repr(w) + ']')
        d['rate'][w] = {v: numeric(inner[v], 'revenue.rate[{}][{}]'.format(repr(w), repr(v)))
                        for v in d['tw'][w]}
    L = required(data, 'reach.L')
    if type(L) is not int or L < 2:
        raise ValidationError('reach.L must be a JSON integer at least 2')
    d['L'] = L
    d['knots'] = array_map(data, 'derived.reach.breakpoints', d['U'], L)
    for v in d['U']:
        knots = d['knots'][v]
        if knots[0] != 0 or knots[-1] != 1 or any(a >= b for a, b in zip(knots, knots[1:])):
            raise ValidationError('Reach knots for {} must satisfy exactly 0=p[0]<...<p[-1]=1'.format(repr(v)))
    for name in ('alpha', 'beta', 'gamma', 'delta'):
        d[name] = array_map(data, 'derived.reach.' + name, d['U'], L - 1)
    A = sum(len(d['tj'][j]) for j in J)
    C = sum(len(d['tw'][w]) for w in W)
    d['expected_variables'] = 1 + len(W) + 2 * len(J) + 3 * A + 2 * C
    d['expected_rows'] = 2 * len(V) + 2 * len(W) + C + 2 * len(J) + A + 2 * A * (L - 1)
    if md['scale'] != d['expected_variables']:
        raise ValidationError('metadata.scale must equal the defined original variable count {}'.format(d['expected_variables']))
    return d


@lru_cache(maxsize=4096)
def calibrated_budget(n, epsilon):
    """Exact rational inversion of the displayed g; no floating tail probabilities."""
    if n < 1:
        raise ValidationError('Calibration dimension must be a positive integer')
    if n == 1 or epsilon >= Fraction(1, 2):
        return Fraction(1)
    denominator = 1 << n
    if epsilon <= Fraction(1, denominator):
        return Fraction(n)  # equality endpoint or the printed saturation branch
    tail = 1              # S_n = binom(n,n)
    choose = 1
    scaled_epsilon = epsilon * denominator
    for k in range(n - 1, -1, -1):
        choose = choose * (k + 1) // (n - k)
        tail += choose    # S_k
        if Fraction(tail) >= scaled_epsilon:
            answer = Fraction(2 * k - n) + 2 * (Fraction(tail) - scaled_epsilon) / choose
            if not 1 <= answer <= n:
                raise ArithmeticError('Calibration inversion left its stated domain')
            return answer
    raise ArithmeticError('Unable to invert the displayed calibration formula')


def mp_number(mp, value):
    if isinstance(value, Fraction):
        return mp.mpf(value.numerator) / value.denominator
    return mp.mpf(str(value))


def finite_double(value, label):
    try:
        out = float(value)
    except (ValueError, OverflowError) as exc:
        raise ValidationError(label + ' cannot be represented as a finite solver coefficient: ' + str(exc)) from exc
    if not math.isfinite(out):
        raise ValidationError(label + ' cannot be represented as a finite solver coefficient')
    if out == 0 and value != 0:
        raise ValidationError(label + ' underflows binary64; refusing to silently delete a nonzero coefficient')
    return out


def diagnostic_number(value):
    try:
        f = float(value)
        if math.isfinite(f):
            if f == 0 and value != 0:
                return str(value)
            return f
    except (ValueError, OverflowError, TypeError):
        pass
    return str(value)


def check_derived(mp, actual, expected, label):
    actual = mp_number(mp, actual)
    error = abs(actual - expected)
    allowed = mp.mpf(DERIVED_ATOL) + mp.mpf(DERIVED_RTOL) * abs(expected)
    if error > allowed:
        raise ValidationError('{} disagrees with its definition: supplied={}, recomputed={}, absolute_error={}, allowed={}'.format(
            label, actual, expected, error, allowed))
    return error, error / allowed


def bisect_sign_change(mp, fn, left, right):
    fl = fn(left)
    tolerance = mp.power(10, -(mp.dps - 12))
    for _ in range(4 * mp.dps + 128):
        middle = (left + right) / 2
        if middle == left or middle == right:
            return middle
        fm = fn(middle)
        if fm == 0:
            return middle
        if mp.sign(fl) == mp.sign(fm):
            left, fl = middle, fm
        else:
            right = middle
        if right - left <= tolerance * max(abs(left), abs(right)):
            return (left + right) / 2
    raise ArithmeticError('Curvature-root isolation did not converge at the selected precision')


def roots_on_monotone_intervals(mp, fn, points):
    points = sorted(set(points))
    values = [fn(x) for x in points]
    roots = [x for x, value in zip(points, values) if value == 0]
    for a, b, fa, fb in zip(points, points[1:], values, values[1:]):
        if fa != 0 and fb != 0 and mp.sign(fa) != mp.sign(fb):
            roots.append(bisect_sign_change(mp, fn, a, b))
    return sorted(set(roots))


def curvature_integrand(mp, N, mu, width, phi):
    """Exact changes of integration variable, including improper endpoint cases.

    For N!=1, u=(1-p)^(phi/2). For N=1, u=(1-p)^(r0/2),
    where r0 is the smallest nonzero-curvature power. No reach endpoint value
    or zero-denominator extension is introduced by these transformations.
    """
    lower, upper = mu - width, mu + width
    if N == 1:
        terms = [(phi * s, (phi * s) * (phi * s - 1)) for s in (lower, upper)]
        terms = [(r, c) for r, c in terms if c != 0]
        if not terms:
            raise ArithmeticError('Unexpected zero curvature in the N=1 positive-supply domain')
        r0 = min(r for r, _ in terms)
        powers = [(2 * (r - r0) / r0, c) for r, c in terms]
        def integrand(u):
            val = mp.fsum(c if exponent == 0 else c * mp.power(u, exponent)
                          for exponent, c in powers)
            return (2 / r0) * mp.sqrt(abs(-val / 2))
        splits = []
        if len(powers) == 2:
            (e0, c0), (e1, c1) = sorted(powers)
            if c0 * c1 < 0:
                root = mp.power(-c0 / c1, 1 / (e1 - e0))
                if 0 < root < 1:
                    splits.append(root)
        return integrand, r0 / 2, splits, False

    c = 1 - 1 / N
    if c <= 0 or c == 1:
        raise ArithmeticError('Insufficient working precision to distinguish the reach base endpoints')
    zero_curvature = phi == 1 and lower == 0 and upper == 1
    if zero_curvature:
        return lambda u: mp.mpf(0), phi / 2, [], True

    def integrand(u):
        z = u * u / N
        q = c + z
        terms = []
        for s in (lower, upper):
            if s == 0:
                continue
            bracket = (s * phi - 1) * z
            if phi != 1:
                bracket += (phi - 1) * c
            if bracket != 0:
                terms.append(s * mp.power(q, s - 2) * bracket)
        return (2 / phi) * mp.sqrt(abs(-phi * mp.fsum(terms) / 2))

    # Curvature sign changes are roots of P(q). P'' has at most one
    # positive root, so derivative-root isolation does not use a sample grid.
    a0, a1 = lower * (phi * lower - 1), upper * (phi * upper - 1)
    b0, b1 = phi * lower * (1 - lower) * c, phi * upper * (1 - upper) * c
    delta = 2 * width
    def polynomial(q):
        return a0 * q + b0 + mp.power(q, delta) * (a1 * q + b1)
    def derivative(q):
        return a0 + mp.power(q, delta - 1) * ((delta + 1) * a1 * q + delta * b1)
    left, right = min(c, mp.mpf(1)), max(c, mp.mpf(1))
    critical = [left, right]
    if a1 != 0:
        inflection = -b1 * (delta - 1) / (a1 * (delta + 1))
        if left < inflection < right:
            critical.append(inflection)
    derivative_roots = roots_on_monotone_intervals(mp, derivative, critical)
    polynomial_roots = roots_on_monotone_intervals(mp, polynomial, [left, right] + derivative_roots)
    splits = []
    for q in critical + derivative_roots + polynomial_roots:
        if left < q < right:
            square = N * (q - c)
            if 0 < square < 1:
                splits.append(mp.sqrt(square))
    return integrand, phi / 2, sorted(set(splits)), False


def integrate_panels(mp, fn, points, refine):
    points = sorted(set(points))
    if refine:
        points = sorted(set(points + [(a + b) / 2 for a, b in zip(points, points[1:])]))
    heap = []
    serial = 0
    total = mp.mpf(0)
    error = mp.mpf(0)
    calls = 0
    def panel(a, b):
        nonlocal calls
        calls += 1
        value, estimate = mp.quad(fn, [a, b], method='tanh-sinh',
                                  error=True, maxdegree=8 if refine else 7)
        if not mp.isfinite(value) or not mp.isfinite(estimate) or value < 0:
            raise ArithmeticError('Nonfinite or negative curvature-integral evaluation')
        return value, abs(estimate)
    for a, b in zip(points, points[1:]):
        if a == b:
            continue
        value, estimate = panel(a, b)
        total += value
        error += estimate
        heapq.heappush(heap, (-estimate, serial, a, b, value, estimate))
        serial += 1
    while error > mp.mpf(QUAD_RTOL) * abs(total):
        if not heap or calls >= 8192:
            raise ArithmeticError('Curvature quadrature failed its numerical error check; no knots or constraints were changed')
        _, _, a, b, old, old_error = heapq.heappop(heap)
        middle = (a + b) / 2
        if middle == a or middle == b:
            raise ArithmeticError('Curvature quadrature exhausted working precision')
        lv, le = panel(a, middle)
        rv, re = panel(middle, b)
        total += lv + rv - old
        error = max(mp.mpf(0), error + le + re - old_error)
        for aa, bb, vv, ee in ((a, middle, lv, le), (middle, b, rv, re)):
            heapq.heappush(heap, (-ee, serial, aa, bb, vv, ee))
            serial += 1
    return total, error, calls


def evaluate_segment(mp, d, v, precision, refine):
    with mp.workdps(precision):
        N, mu, width, phi = [mp_number(mp, x) for x in
                            (d['N'][v], d['mu'][v], d['width'][v], d['phi'])]
        knots = [mp_number(mp, x) for x in d['knots'][v]]
        if any(a >= b for a, b in zip(knots, knots[1:])):
            raise ArithmeticError('Working precision cannot distinguish adjacent knots for ' + repr(v))
        lower = mu - width
        slopes, intercepts = [], []
        for p in knots:
            if p == 0:
                f1, f2 = mp.mpf(0), mp.mpf(0)
            elif p == 1 and N == 1:
                f1, f2 = mp.mpf(0), mp.mpf(1)
            else:
                loss = -mp.mpf(1) if p == 1 else mp.expm1(phi * mp.log1p(-p))
                logq = mp.log1p(loss / N)
                if not mp.isfinite(logq):
                    raise ArithmeticError('Undefined real reach power for ' + repr(v))
                flo = -N * mp.expm1(lower * logq)
                f1 = -N * mp.exp(lower * logq) * mp.expm1(2 * width * logq) / (2 * width)
                f2 = flo - lower * f1
            if not mp.isfinite(f1) or not mp.isfinite(f2):
                raise ArithmeticError('Nonfinite reach secant for ' + repr(v))
            slopes.append(f1)
            intercepts.append(f2)
        coefficients = {k: [] for k in ('alpha', 'beta', 'gamma', 'delta')}
        for i, (a, b) in enumerate(zip(knots, knots[1:])):
            gap = b - a
            coefficients['alpha'].append((slopes[i + 1] - slopes[i]) / gap)
            coefficients['beta'].append((b * slopes[i] - a * slopes[i + 1]) / gap)
            coefficients['gamma'].append((intercepts[i + 1] - intercepts[i]) / gap)
            coefficients['delta'].append((b * intercepts[i] - a * intercepts[i + 1]) / gap)
        fn, exponent, roots, is_zero = curvature_integrand(mp, N, mu, width, phi)
        masses, errors = [], []
        calls = 0
        transformed = [mp.power(1 - p, exponent) for p in knots]
        for high, low in zip(transformed, transformed[1:]):
            if high <= low:
                raise ArithmeticError('Working precision cannot distinguish transformed knot endpoints')
            if is_zero:
                value, error, count = mp.mpf(0), mp.mpf(0), 0
            else:
                points = [low] + [r for r in roots if low < r < high] + [high]
                value, error, count = integrate_panels(mp, fn, points, refine)
            masses.append(value)
            errors.append(error)
            calls += count
        total = mp.fsum(masses)
        if not is_zero and (not mp.isfinite(total) or total <= 0):
            raise ArithmeticError('Expected a finite positive curvature mass for ' + repr(v))
        return {'coefficients': coefficients, 'masses': masses, 'errors': errors,
                'total': total, 'zero_curvature': is_zero, 'quadrature_calls': calls,
                'curvature_split_count': len(roots)}


def prepare_coefficients(d, mp):
    report = {
        'derived_absolute_tolerance': DERIVED_ATOL,
        'derived_relative_tolerance': DERIVED_RTOL,
        'normalized_knot_residual_tolerance': KNOT_TOL,
        'quadrature_relative_error_target': QUAD_RTOL,
        'cross_precision_relative_tolerance': CROSS_PRECISION_RTOL,
        'accuracy_scope': 'Implementation checks, not source-prescribed approximation guarantees; quadrature error estimates are numerical estimates.',
        'knot_validation': 'Recomputed defining curvature integrals at every supplied knot; no knots are replaced.',
        'zero_curvature_selection': 'Every supplied strictly ordered knot sequence is accepted when the equations are identically zero.',
        'budgets': {}, 'reach': {},
        'negative_targeted_population_segments': [v for v in d['U'] if d['N'][v] < 0],
        'population_domain_disclosure': 'Negative N has a defined positive-base algebra here; its population interpretation is not established by the source. No additional population inequality is imposed.'
    }
    p = {'Gd': {}, 'Gr': {}, 'D': {}, 'R': {}, 'B': {},
         'delivery_mean': {}, 'delivery_width': {}, 'revenue_low': {},
         'revenue_width': {}, 'reach_low_slope': {}, 'reach_low_intercept': {},
         'reach_mean_slope': {}, 'reach_mean_intercept': {}}
    with mp.workdps(90):
        rational = calibrated_budget(len(d['V']), Fraction(d['risk']))
        G = mp_number(mp, rational)
        error, normalized = check_derived(mp, d['serialized_G'], G, 'derived.Gamma')
        p['G'] = finite_double(G, 'Gamma')
        report['budgets']['Gamma'] = {'value': p['G'], 'absolute_residual': diagnostic_number(error),
                                      'rational': str(rational)}
        for key, risk_key, supplied_key in (('Gd', 'risk_d', 'serialized_Gd'), ('Gr', 'risk_r', 'serialized_Gr')):
            report['budgets'][key] = {}
            for j in d['J']:
                rational = calibrated_budget(len(d['tj'][j]), Fraction(d[risk_key][j]))
                value = mp_number(mp, rational)
                error, _ = check_derived(mp, d[supplied_key][j], value, key + '[' + repr(j) + ']')
                p[key][j] = finite_double(value, key)
                report['budgets'][key][j] = {'value': p[key][j], 'absolute_residual': diagnostic_number(error),
                                            'rational': str(rational)}
        for key, index in (('D', d['J']), ('R', d['J']), ('B', d['W'])):
            p[key] = {i: finite_double(d[key][i], key + '[' + repr(i) + ']') for i in index}
        phi = mp_number(mp, d['phi'])
        for v in d['V']:
            mu, width = mp_number(mp, d['mu'][v]), mp_number(mp, d['width'][v])
            p['delivery_mean'][v] = finite_double(phi * mu, 'phi*mu')
            p['delivery_width'][v] = finite_double(phi * width, 'phi*half_width')
        for w in d['W']:
            p['revenue_low'][w], p['revenue_width'][w] = {}, {}
            for v in d['tw'][w]:
                rate = mp_number(mp, d['rate'][w][v])
                mu, width = mp_number(mp, d['mu'][v]), mp_number(mp, d['width'][v])
                p['revenue_low'][w][v] = finite_double(phi * rate * (mu - width), 'revenue coefficient (12)')
                p['revenue_width'][w][v] = finite_double(phi * rate * width, 'revenue coefficient (13)')

    for v in d['U']:
        # Preserve small differences and widely separated primary magnitudes.
        primary = [Decimal(str(x)) for x in (d['N'][v], d['mu'][v], d['width'][v], d['phi'])]
        primary += [Decimal(str(x)) for x in d['knots'][v]]
        nonzero = [x for x in primary if x != 0]
        significant = max([len(x.as_tuple().digits) for x in primary] + [1])
        spread = max([x.adjusted() for x in nonzero] + [0]) - min([x.adjusted() for x in nonzero] + [0])
        low_precision = max(60, significant + 30, spread + 40)
        high_precision = low_precision + 30
        low = evaluate_segment(mp, d, v, low_precision, False)
        high = evaluate_segment(mp, d, v, high_precision, True)
        with mp.workdps(high_precision):
            max_difference = mp.mpf(0)
            family_residuals = {}
            for name in ('alpha', 'beta', 'gamma', 'delta'):
                residuals = []
                for i, (lo, hi) in enumerate(zip(low['coefficients'][name], high['coefficients'][name])):
                    difference = abs(lo - hi) / max(mp.mpf(1), abs(hi))
                    max_difference = max(max_difference, difference)
                    if difference > mp.mpf(CROSS_PRECISION_RTOL):
                        raise ArithmeticError('Reach coefficient precision comparison failed for {} {}[{}]'.format(v, name, i))
                    residual, normalized = check_derived(mp, d[name][v][i], hi,
                                                        'derived.reach.{}[{}][{}]'.format(name, repr(v), i))
                    residuals.append((residual, normalized))
                family_residuals[name] = {
                    'max_absolute_residual': diagnostic_number(max(x[0] for x in residuals)),
                    'max_tolerance_fraction': diagnostic_number(max(x[1] for x in residuals))}
            total = high['total']
            mass_difference = mp.mpf(0)
            normalized_residuals = []
            if not high['zero_curvature']:
                mass_difference = mp.fsum(abs(a - b) for a, b in zip(low['masses'], high['masses'])) / total
                if mass_difference > mp.mpf(CROSS_PRECISION_RTOL):
                    raise ArithmeticError('Curvature quadrature precision/refinement comparison failed for ' + repr(v))
                cumulative = mp.mpf(0)
                for i, mass in enumerate(high['masses'][:-1], start=1):
                    cumulative += mass
                    residual = cumulative / total - mp.mpf(i) / (d['L'] - 1)
                    normalized_residuals.append(diagnostic_number(residual))
                    if abs(residual) > mp.mpf(KNOT_TOL):
                        raise ValidationError('Knot {} for {} violates Remark 1: normalized residual {}'.format(i, repr(v), residual))
            else:
                normalized_residuals = [0.0] * (d['L'] - 2)
            mu, width = mp_number(mp, d['mu'][v]), mp_number(mp, d['width'][v])
            coeff = high['coefficients']
            for key in ('reach_low_slope', 'reach_low_intercept', 'reach_mean_slope', 'reach_mean_intercept'):
                p[key][v] = []
            for i in range(d['L'] - 1):
                alpha, beta, gamma, delta = [coeff[k][i] for k in ('alpha', 'beta', 'gamma', 'delta')]
                for key, value in (
                        ('reach_low_slope', (mu - width) * alpha + gamma),
                        ('reach_low_intercept', (mu - width) * beta + delta),
                        ('reach_mean_slope', mu * alpha + gamma),
                        ('reach_mean_intercept', mu * beta + delta)):
                    p[key][v].append(finite_double(value, key + '[' + repr(v) + ']'))
            report['reach'][v] = {
                'working_decimal_precisions': [low_precision, high_precision],
                'coefficient_residuals': family_residuals,
                'coefficient_cross_precision_scaled_difference': diagnostic_number(max_difference),
                'total_curvature_mass': diagnostic_number(total),
                'quadrature_error_estimate': diagnostic_number(mp.fsum(high['errors'])),
                'quadrature_cross_precision_relative_difference': diagnostic_number(mass_difference),
                'normalized_interior_knot_residuals': normalized_residuals,
                'zero_curvature': high['zero_curvature'],
                'quadrature_calls': low['quadrature_calls'] + high['quadrature_calls'],
                'curvature_split_count': high['curvature_split_count']}
    return p, report


def contract_quotient(gp,env,d,p):
    """Take an exact orbit average over equal guaranteed contracts.

    The row systems for each client agree within a class. The sole row that
    combines their variables is the segment-resource row, where one average
    allocation appears with its class multiplicity. The objective involves
    only the spot contracts and is invariant under each client permutation.
    """
    groups={}
    for j in d['J']:
        signature=(tuple(d['tj'][j]),p['D'][j],p['R'][j],p['Gd'][j],p['Gr'][j])
        groups.setdefault(signature,[]).append(j)
    if len(groups)==len(d['J']):return construct_original_model(gp,env,d,p)
    representative={j:members[0] for members in groups.values() for j in members}
    counts={members[0]:len(members) for members in groups.values()}
    short=dict(d,J=list(counts))
    short['jv']={v:[j for j in counts if v in d['tj'][j]] for v in d['V']}
    A=sum(len(d['tj'][j]) for j in counts);C=sum(map(len,d['tw'].values()))
    short['expected_variables']=1+len(d['W'])+2*len(counts)+3*A+2*C
    short['expected_rows']=2*len(d['V'])+2*len(d['W'])+C+2*len(counts)+A+2*A*(d['L']-1)
    model,var=construct_original_model(gp,env,short,p,counts)
    def expand():
        values=extract_variables(var)
        if len(d['J'])>=8000:return dict(encoding='contract_group_default_assignments',representatives=representative,values=values)
        for family in ('h_d_j','h_r_j','p_vj','m_d_vj','m_r_vj'):
            members=values[family]
            values[family]={j:members[representative[j]] for j in d['J']}
        return values
    return model,expand


def construct_model(gp,env,d,p):
    if len(d['J'])>=2600:return contract_quotient(gp,env,d,p)
    return construct_original_model(gp,env,d,p)

def construct_original_model(gp, env, d, p, multiplicity=None):
    G = gp.GRB
    model = gp.Model('ADP_2', env=env)
    V, J, W = d['V'], d['J'], d['W']
    vi = {v: i for i, v in enumerate(V)}
    def variable(name, lower=0.0, upper=G.INFINITY):
        return model.addVar(lb=lower, ub=upper, vtype=G.CONTINUOUS, name=name)
    var = {'x': variable('x', -G.INFINITY), 'h_w': {}, 'm_vw': {}, 'p_vw': {},
           'h_d_j': {}, 'h_r_j': {}, 'p_vj': {}, 'm_d_vj': {}, 'm_r_vj': {}}
    for wi, w in enumerate(W):
        var['h_w'][w] = variable('h_w[w={}]'.format(wi), -G.INFINITY)
        var['p_vw'][w], var['m_vw'][w] = {}, {}
        for v in d['tw'][w]:
            suffix = '[w={},v={}]'.format(wi, vi[v])
            var['p_vw'][w][v] = variable('p_vw' + suffix, 0, 1)
            var['m_vw'][w][v] = variable('m_vw' + suffix)
    for ji, j in enumerate(J):
        var['h_d_j'][j] = variable('h_d_j[j={}]'.format(ji))
        var['h_r_j'][j] = variable('h_r_j[j={}]'.format(ji))
        for name in ('p_vj', 'm_d_vj', 'm_r_vj'):
            var[name][j] = {}
        for v in d['tj'][j]:
            suffix = '[j={},v={}]'.format(ji, vi[v])
            var['p_vj'][j][v] = variable('p_vj' + suffix, 0, 1)
            var['m_d_vj'][j][v] = variable('m_d_vj' + suffix)
            var['m_r_vj'][j][v] = variable('m_r_vj' + suffix, -G.INFINITY)
    model.setObjective(-p['G'] * var['x'] + gp.quicksum(var['h_w'][w] for w in W), G.MAXIMIZE)
    for v in V:
        model.addConstr(var['x'] >= gp.quicksum(var['m_vw'][w][v] for w in d['wv'][v]),
                        name='revenue_segment_coupling_11[v={}]'.format(vi[v]))
    for wi, w in enumerate(W):
        model.addConstr(var['h_w'][w] - gp.quicksum(var['m_vw'][w][v] for v in d['tw'][w])
                        <= gp.quicksum(p['revenue_low'][w][v] * var['p_vw'][w][v] for v in d['tw'][w]),
                        name='campaign_revenue_bound_12[w={}]'.format(wi))
        for v in d['tw'][w]:
            model.addConstr(var['m_vw'][w][v] <= p['revenue_width'][w][v] * var['p_vw'][w][v],
                            name='revenue_auxiliary_upper_bound_13[w={},v={}]'.format(wi, vi[v]))
        model.addConstr(var['h_w'][w] <= p['B'][w], name='campaign_budget_14[w={}]'.format(wi))
    for ji, j in enumerate(J):
        model.addConstr(gp.quicksum(p['delivery_mean'][v] * var['p_vj'][j][v] - var['m_d_vj'][j][v]
                                   for v in d['tj'][j]) - p['Gd'][j] * var['h_d_j'][j] >= p['D'][j],
                        name='guaranteed_delivery_15[j={}]'.format(ji))
        model.addConstr(-p['Gr'][j] * var['h_r_j'][j] + gp.quicksum(var['m_r_vj'][j][v] for v in d['tj'][j])
                        >= p['R'][j], name='guaranteed_reach_17[j={}]'.format(ji))
        for v in d['tj'][j]:
            model.addConstr(var['h_d_j'][j] + var['m_d_vj'][j][v]
                            >= p['delivery_width'][v] * var['p_vj'][j][v],
                            name='delivery_auxiliary_coupling_16[j={},v={}]'.format(ji, vi[v]))
            for piece in range(d['L'] - 1):
                suffix = '[j={},v={},l={}]'.format(ji, vi[v], piece + 1)
                model.addConstr(-var['h_r_j'][j] + var['m_r_vj'][j][v]
                                <= p['reach_low_slope'][v][piece] * var['p_vj'][j][v] + p['reach_low_intercept'][v][piece],
                                name='reach_uncertainty_piece_18' + suffix)
                model.addConstr(var['m_r_vj'][j][v]
                                <= p['reach_mean_slope'][v][piece] * var['p_vj'][j][v] + p['reach_mean_intercept'][v][piece],
                                name='reach_mean_piece_19' + suffix)
    for v in V:
        model.addConstr(gp.quicksum((multiplicity[j] if multiplicity is not None else 1)*var['p_vj'][j][v] for j in d['jv'][v])
                        + gp.quicksum(var['p_vw'][w][v] for w in d['wv'][v]) <= 1,
                        name='segment_resource_capacity_20[v={}]'.format(vi[v]))
    model.update()
    if model.NumVars != d['expected_variables'] or model.NumConstrs != d['expected_rows']:
        raise RuntimeError('Constructed model size does not match the complete ADP-2 indexing formulas')
    return model, var


def available_attribute(model, name):
    try:
        value = model.getAttr(name)
        if isinstance(value, float) and not math.isfinite(value):
            return None
        return value
    except Exception:
        return None


def status_name(G, code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
             'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
             'WORK_LIMIT', 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if hasattr(G, name) and getattr(G, name) == code:
            return name
    return 'STATUS_' + str(code)


def extract_variables(var):
    def extract(value):
        if isinstance(value, dict):
            return {key: extract(item) for key, item in value.items()}
        number = float(value.X)
        if not math.isfinite(number):
            raise RuntimeError('Gurobi returned a nonfinite incumbent variable: ' + value.VarName)
        return number
    return extract(var)


def save_snapshot(result, model, var, G):
    meta = result['solver_metadata']
    raw = int(model.Status)
    result['status'] = status_name(G, raw)
    meta['raw_status'] = raw
    count = int(model.SolCount)
    meta['sol_count'] = count
    result['variables'] = {}
    result['objective_value'] = None
    result['mip_gap'] = None
    for key in ('constr_vio', 'bound_vio', 'int_vio'):
        meta.pop(key, None)
    if count > 0:
        objective = float(model.ObjVal)
        if not math.isfinite(objective):
            raise RuntimeError('Gurobi returned a nonfinite incumbent objective')
        result['objective_value'] = objective
        result['variables'] = var() if callable(var) else extract_variables(var)
        for key, attribute in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            value = available_attribute(model, attribute)
            if value is not None:
                meta[key] = value
        if model.IsMIP:
            result['mip_gap'] = available_attribute(model, 'MIPGap')
    for name in ('Kappa', 'KappaExact', 'IterCount', 'BarIterCount'):
        # KappaExact can be expensive; it is not requested here.
        if name == 'KappaExact':
            continue
        value = available_attribute(model, name)
        if value is not None:
            meta[name] = value


def run(args):
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': {'raw_status': None, 'requested_solver_time_seconds': args.time_limit,
                                  'consumed_solver_time_seconds': 0.0, 'status_rechecks': [],
                                  'gurobi_calls': [], 'numerical_warnings': []}, 'error': None}
    meta = result['solver_metadata']
    model = None
    env = None
    consumed = 0.0
    returned_status = False
    try:
        if not math.isfinite(args.time_limit) or args.time_limit < 0:
            raise ValidationError('--time-limit must be a finite nonnegative number of seconds')
        with open(args.instance, 'r', encoding='utf-8-sig') as handle:
            data = json.load(handle, parse_float=Decimal, object_pairs_hook=load_object,
                             parse_constant=reject_constant)
        result['instance_id'] = required(data, 'metadata.instance_id')
        if not isinstance(result['instance_id'], str):
            result['instance_id'] = None
            raise ValidationError('metadata.instance_id must be a string')
        d = validate_structure(data)
        from mpmath import mp
        import gurobipy as gp
        p, preprocessing = prepare_coefficients(d, mp)
        meta['preprocessing'] = preprocessing
        meta['formulation'] = 'ADP-2, equations (10)-(23), complete continuous LP'
        meta['source_disclosures'] = [
            'ADP-2 retains the authors\' revenue lower-bound and piecewise reach approximations; no equivalence to ADP-0 or ADP-1 is claimed.',
            'The displayed g formula gives g(n,1)=1/2 by binomial symmetry, consistently with the source endpoint assertion and corrected canonical commentary.',
            'The printed slot multipliers and reach exponent are preserved despite the source supply-terminology conflict.',
            'The official e-companion was not supplied. No predecessor problem, performance-gap condition, or distribution constraint is appended.',
            'Planning tiers and generation resource estimates are not extra model constraints.'
        ]
        meta['index_order'] = {key: d[key] for key in ('V', 'J', 'W')}
        meta['variable_indexing'] = 'Pair-variable objects are indexed by campaign then segment; guaranteed and non-guaranteed namespaces are separate.'
        meta['gurobi_version'] = list(gp.gurobi.version())
        env = gp.Env(empty=True)
        env.setParam('LogToConsole', 0)
        env.start()
        model, var = construct_model(gp, env, d, p)
        if callable(var):
            meta['complete_source_variables']=d['expected_variables']
            meta['complete_source_rows']=d['expected_rows']
            meta['symmetry_reduction']='Contract classes agree on both risk coefficients, demand, reach, and target sets. A within-class average preserves all rows and the objective; the segment-capacity rows use the exact class multiplicity.'
        model.Params.OutputFlag = 1
        model.Params.LogToConsole = 0
        model.Params.Threads = 2
        model.Params.MemLimit = gp.GRB.INFINITY
        model.Params.SoftMemLimit = gp.GRB.INFINITY
        model.Params.TimeLimit = args.time_limit
        meta['parameters'] = {'Threads': 2, 'TimeLimit': args.time_limit,
                              'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited'}
        try:
            model.Params.InfUnbdInfo = 1
            meta['parameters']['InfUnbdInfo'] = 1
        except gp.GurobiError as exc:
            meta['inf_unbd_info_unavailable'] = str(exc)
        if model.IsMIP:
            model.Params.NodefileStart = 0.5
            meta['parameters']['NodefileStart'] = 0.5
        statistics = {}
        for name in ('NumVars', 'NumConstrs', 'DNumNZs', 'NumNZs', 'NumIntVars', 'NumBinVars',
                     'NumQConstrs', 'NumGenConstrs', 'MaxCoeff', 'MinCoeff', 'MaxObjCoeff',
                     'MinObjCoeff', 'MaxBound', 'MinBound', 'MaxRHS', 'MinRHS', 'ObjCon', 'ModelSense'):
            value = available_attribute(model, name)
            if value is not None:
                statistics[name] = value
        meta['model_statistics'] = statistics
        meta['raw_status'] = int(model.Status)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
            result['error'] = None
            meta['optimization_performed'] = False
        else:
            seen_warnings = set()
            def callback(cb_model, where):
                if where != gp.GRB.Callback.MESSAGE:
                    return
                try:
                    message = cb_model.cbGet(gp.GRB.Callback.MSG_STRING).strip()
                    low = message.lower()
                    if any(token in low for token in ('warning', 'numerical', 'ill-condition', 'unscaled',
                                                       'large matrix', 'large rhs', 'large bound',
                                                       'large objective', 'quad precision')):
                        if message not in seen_warnings:
                            seen_warnings.add(message)
                            meta['numerical_warnings'].append(message)
                except Exception as exc:
                    meta['message_callback_error'] = str(exc)

            def gurobi_call(kind, action, budget):
                nonlocal consumed
                record = {'operation': kind, 'time_limit_seconds': budget}
                meta['gurobi_calls'].append(record)
                started = time.perf_counter()
                try:
                    action()
                except Exception as exc:
                    record['error'] = str(exc)
                    raise
                finally:
                    duration = time.perf_counter() - started
                    consumed += duration
                    record['elapsed_call_seconds'] = duration
                    meta['consumed_solver_time_seconds'] = consumed
                    result['runtime_seconds'] = consumed
                if kind == 'optimize':
                    record['gurobi_runtime_seconds'] = available_attribute(model, 'Runtime')
                    record['raw_status'] = int(model.Status)
                    record['status'] = status_name(gp.GRB, int(model.Status))
                    record['incumbent_found'] = int(model.SolCount) > 0

            meta['optimization_performed'] = True
            # First optimization gets the full requested solver budget. Preprocessing,
            # model construction, extraction, and output writing are not charged.
            gurobi_call('optimize', lambda: model.optimize(callback), args.time_limit)
            returned_status = True
            save_snapshot(result, model, var, gp.GRB)
            if model.Status == gp.GRB.INF_OR_UNBD:
                meta['initial_status'] = {'raw_status': int(model.Status), 'status': 'INF_OR_UNBD'}
                remaining = max(0.0, args.time_limit - consumed)
                if remaining > 0:
                    record = {'reason': 'Disambiguate INF_OR_UNBD without changing the model',
                              'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining}}
                    meta['status_rechecks'].append(record)
                    model.Params.DualReductions = 0
                    model.Params.TimeLimit = remaining
                    model.reset()
                    try:
                        gurobi_call('optimize', lambda: model.optimize(callback), remaining)
                    except Exception as exc:
                        record['error'] = str(exc)
                        raise
                    record['raw_status'] = int(model.Status)
                    record['status'] = status_name(gp.GRB, int(model.Status))
                    record['incumbent_found'] = int(model.SolCount) > 0
                    save_snapshot(result, model, var, gp.GRB)
                else:
                    meta['status_recheck_skipped'] = 'No remaining Gurobi computation budget'
            if result['status'] == 'INFEASIBLE':
                remaining = max(0.0, args.time_limit - consumed)
                if remaining > 0:
                    model.Params.TimeLimit = remaining
                    try:
                        gurobi_call('computeIIS', lambda: model.computeIIS(callback), remaining)
                    except Exception as exc:
                        meta['iis_error'] = str(exc)
                    try:
                        constraints = model.getConstrs()
                        flags = model.getAttr('IISConstr', constraints)
                        names = model.getAttr('ConstrName', constraints)
                        meta['iis_constraints'] = [name for name, flag in zip(names, flags) if flag]
                        variables = model.getVars()
                        lb = model.getAttr('IISLB', variables)
                        ub = model.getAttr('IISUB', variables)
                        names = model.getAttr('VarName', variables)
                        meta['iis_lower_bounds'] = [name for name, flag in zip(names, lb) if flag]
                        meta['iis_upper_bounds'] = [name for name, flag in zip(names, ub) if flag]
                        minimal = available_attribute(model, 'IISMinimal')
                        if minimal is not None:
                            meta['iis_minimal'] = bool(minimal)
                    except Exception as exc:
                        meta['iis_extraction_error'] = str(exc)
                else:
                    meta['iis_skipped'] = 'No remaining Gurobi computation budget'
            result['error'] = None
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = '{}: {}'.format(type(exc).__name__, str(exc))
        meta['consumed_solver_time_seconds'] = consumed
        if consumed > 0:
            result['runtime_seconds'] = consumed
        if model is not None and not returned_status:
            raw = available_attribute(model, 'Status')
            if raw is not None:
                meta['raw_status'] = int(raw)
    finally:
        if model is not None:
            try:
                model.dispose()
            except Exception as exc:
                meta['model_disposal_error'] = str(exc)
        if env is not None:
            try:
                env.dispose()
            except Exception as exc:
                meta['environment_disposal_error'] = str(exc)
    # Avoid nonstandard NaN/Infinity output even for invalid CLI arguments.
    if not math.isfinite(args.time_limit):
        meta['requested_solver_time_seconds'] = None
    with open(args.output, 'w', encoding='utf-8') as handle:
        json.dump(result, handle, ensure_ascii=False, allow_nan=False, indent=2)
        handle.write('\n')
    return 1 if result['status'] == 'ERROR' else 0


def main():
    parser = argparse.ArgumentParser(description='Validate and solve the complete ADP-2 continuous LP.')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    return run(args)


if __name__ == '__main__':
    sys.exit(main())
