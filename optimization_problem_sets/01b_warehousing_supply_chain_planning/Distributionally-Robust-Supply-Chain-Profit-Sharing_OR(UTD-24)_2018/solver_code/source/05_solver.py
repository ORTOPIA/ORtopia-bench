#!/usr/bin/env python3
"""05_solver.py -- exact lifted representation of Model M, equation (21).

Source formulas retained:
  m=E(P_s)/2, mu=E(D), H=E(D^2), k=E(P_s D), beta=E(P_s^2)/4,
  d=m-f, s=sqrt(H-mu^2), A=sqrt(4*beta*H-k^2),
  U=m+(k*mu-s*A)/(2*H).
  Q(alpha)=mu+s*alpha/sqrt(beta-alpha^2),
  Pi(alpha)=mu*alpha-s*sqrt(beta-alpha^2)+k/2.
  max [(d-alpha)*s*beta/(Q(alpha)*(beta-alpha^2)^(3/2))]*Pi(alpha)
  over [m-w0,d], with w0=argmax_{f<=w<=U}(w-f)*Q(m-w).
  Recover w=m-alpha, Q=q, gamma=1-r, as printed in equation (22).

The accepted R1--R3 construction is implemented with 18 continuous variables,
17 quadratic equalities and four linear interval inequalities. Numeric caches
are checked but never substituted for the algebraic endpoint dependencies.
On the certified regular family, strict concavity makes the R2 complementarity
graph exactly the global no-sharing response, not merely a stationarity test.
Positive denominators give a unique R3 lift of each original feasible alpha.

An explicit rational nonnegative moment law certifies realizability; it does
not restrict the distributional ambiguity set. Rational sign bisection checks
the cached global w0. Neither operation optimizes the outer objective.

Source qualifications remain: Theorem 4's separate endpoint assertions need
not agree with (22) at w0=U; no share bounds or endpoint overrides are added.
The unused Q=E(D) inverse remains undefined as printed. A separate global
supplier-response validation for recovered gamma is not performed, and no
Stackelberg-equilibrium claim is made. Unsupported/degenerate inputs fail
clearly instead of receiving an approximation or a shortened interval.

This source file makes no claim of prior execution or successful solving.
"""

import argparse
import json
import math
import sys
import time
import traceback
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


gp = None
GRB = None
CACHE_ATOL = Fraction(1, 10**9)
CACHE_RTOL = Fraction(1, 10**9)


class InputError(ValueError):
    pass


class CertificationError(InputError):
    pass


def require(condition, message):
    if not condition:
        raise InputError(message)


def field(data, path):
    value = data
    for part in path.split('.'):
        if not isinstance(value, dict) or part not in value:
            raise InputError('Missing required field: ' + path)
        value = value[part]
    return value


def number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        raise InputError(path + ' must be a finite real number')
    if isinstance(value, Decimal):
        require(value.is_finite(), path + ' must be finite')
    elif isinstance(value, float):
        require(math.isfinite(value), path + ' must be finite')
    return Fraction(str(value))


def numeric_field(data, path):
    return number(field(data, path), path)


def check_all_numbers(value, path='$'):
    if isinstance(value, dict):
        for key, item in value.items():
            check_all_numbers(item, path + '.' + key)
    elif isinstance(value, list):
        for index, item in enumerate(value):
            check_all_numbers(item, '{}[{}]'.format(path, index))
    elif isinstance(value, (int, float, Decimal)) and not isinstance(value, bool):
        number(value, path)


def reject_constant(token):
    raise InputError('Nonfinite JSON numeric token: ' + token)


def unique_object(pairs):
    answer = {}
    for key, value in pairs:
        if key in answer:
            raise InputError('Duplicate JSON object key: ' + key)
        answer[key] = value
    return answer


def rational_string(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return '{}/{}'.format(value.numerator, value.denominator)


def finite_float(value):
    try:
        result = float(value)
    except (OverflowError, ValueError, TypeError):
        return None
    return result if math.isfinite(result) else None


def coefficient(value, label='coefficient'):
    value = Fraction(value)
    result = finite_float(value)
    if result is None or (value != 0 and result == 0.0):
        raise InputError(label + ' cannot be represented as a finite nonzero binary64 coefficient')
    return result


def sign(value):
    return (value > 0) - (value < 0)


class Interval:
    """Closed rational enclosure; square roots use outward dyadic rounding."""

    def __init__(self, lo, hi=None):
        self.lo = Fraction(lo)
        self.hi = self.lo if hi is None else Fraction(hi)
        if self.lo > self.hi:
            raise CertificationError('Invalid rational interval')

    @staticmethod
    def of(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.of(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return self.of(other) - self

    def __mul__(self, other):
        other = self.of(other)
        values = [self.lo * other.lo, self.lo * other.hi,
                  self.hi * other.lo, self.hi * other.hi]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.of(other)
        if other.lo <= 0 <= other.hi:
            raise CertificationError('A rational interval denominator contains zero')
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return self.of(other) / self

    def square(self):
        if self.lo <= 0 <= self.hi:
            return Interval(0, max(self.lo * self.lo, self.hi * self.hi))
        return Interval(min(self.lo * self.lo, self.hi * self.hi),
                        max(self.lo * self.lo, self.hi * self.hi))

    def sqrt(self, bits):
        if self.lo < 0:
            raise CertificationError('Square-root enclosure has a negative lower endpoint')
        return Interval(sqrt_bounds(self.lo, bits)[0],
                        sqrt_bounds(self.hi, bits)[1])

    def report(self):
        return {'lower_exact': rational_string(self.lo),
                'upper_exact': rational_string(self.hi),
                'lower': finite_float(self.lo), 'upper': finite_float(self.hi)}


def sqrt_bounds(value, bits):
    value = Fraction(value)
    if value < 0:
        raise CertificationError('Negative square-root radicand')
    nroot = math.isqrt(value.numerator)
    droot = math.isqrt(value.denominator)
    if nroot * nroot == value.numerator and droot * droot == value.denominator:
        root = Fraction(nroot, droot)
        return root, root
    scale = 1 << bits
    root = math.isqrt((value.numerator * scale * scale) // value.denominator)
    return Fraction(root, scale), Fraction(root + 1, scale)


def cache_tolerance(value):
    return CACHE_ATOL + CACHE_RTOL * abs(value)


def check_cache(path, cached, expected):
    expected = Interval.of(expected)
    tolerance = cache_tolerance(cached)
    error_bound = max(abs(cached - expected.lo), abs(cached - expected.hi))
    if error_bound > tolerance:
        raise InputError('{} disagrees with its defining construction: cached={}, '
                         'certified enclosure=[{},{}], allowed cache error={}'.format(
                             path, rational_string(cached), rational_string(expected.lo),
                             rational_string(expected.hi), rational_string(tolerance)))


def validate_metadata(data):
    metadata = field(data, 'metadata')
    require(isinstance(metadata, dict), 'metadata must be an object')
    for key in ('instance_id', 'size', 'generator'):
        require(isinstance(field(data, 'metadata.' + key), str),
                'metadata.' + key + ' must be a string')
    require(metadata['size'] in ('small', 'medium', 'large'), 'Invalid metadata.size')
    for key in ('scale', 'seed'):
        value = field(data, 'metadata.' + key)
        require(isinstance(value, int) and not isinstance(value, bool),
                'metadata.' + key + ' must be an integer')
    require(metadata['scale'] >= 1, 'metadata.scale must be at least 1')


def validate_matrix(data):
    raw = field(data, 'moments_matrix')
    require(isinstance(raw, list) and len(raw) == 3, 'moments_matrix must have exactly 3 rows')
    matrix = []
    for i, row in enumerate(raw):
        require(isinstance(row, list) and len(row) == 3,
                'moments_matrix[{}] must contain exactly 3 numbers'.format(i))
        matrix.append([number(item, 'moments_matrix[{}][{}]'.format(i, j))
                       for j, item in enumerate(row)])
    for i in range(3):
        for j in range(3):
            require(matrix[i][j] >= 0, 'moments_matrix must be entrywise nonnegative')
            require(matrix[i][j] == matrix[j][i], 'moments_matrix must be symmetric')
    require(matrix[2][2] == 1, 'moments_matrix[2][2] must equal 1')
    for i in range(3):
        for j in range(i + 1, 3):
            require(matrix[i][i] * matrix[j][j] - matrix[i][j] ** 2 >= 0,
                    'moments_matrix has a negative 2-by-2 principal minor')
    a, b, c = matrix[0]
    _, d, e = matrix[1]
    determinant = a * (d - e * e) - b * (b - e * c) + c * (b * e - d * c)
    require(determinant >= 0, 'moments_matrix has a negative determinant and is not PSD')
    return matrix


def verify_law(atoms, matrix, label):
    require(len(atoms) > 0, label + ' must be nonempty')
    total = Fraction(0)
    reconstructed = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for probability, price, demand in atoms:
        require(probability > 0 and price >= 0 and demand >= 0,
                label + ' needs positive probabilities and nonnegative price and demand')
        total += probability
        vector = (price, demand, Fraction(1))
        for i in range(3):
            for j in range(3):
                reconstructed[i][j] += probability * vector[i] * vector[j]
    require(total == 1, label + ' probabilities must sum exactly to 1')
    require(reconstructed == matrix, label + ' does not reproduce moments_matrix exactly')


def realizability_certificate(data, matrix):
    """Construct and check an actual law, rather than assert a PSD characterization.

    With X taking 0 and A/a, its conditional Y means are fixed by b and K.
    PSD makes the remaining conditional variance nonnegative. Put all remaining
    variance in a branch with positive mean, realized by a two-point Y law.
    One orientation must work: failure of both K*a<=A*b and K*b<=B*a
    contradicts K^2<=A*B when a,b>0. Zero-variance price is handled separately.
    """
    supplied_checked = False
    if 'validation' in data:
        require(isinstance(data['validation'], dict), 'validation must be an object')
        if 'moment_support' in data['validation']:
            support = data['validation']['moment_support']
            require(isinstance(support, list) and len(support) > 0,
                    'validation.moment_support must be a nonempty array')
            supplied = []
            for index, atom in enumerate(support):
                require(isinstance(atom, dict), 'Each moment_support atom must be an object')
                values = []
                for key in ('probability', 'price', 'demand'):
                    require(key in atom, 'moment_support[{}] is missing {}'.format(index, key))
                    values.append(number(atom[key], 'validation.moment_support[{}].{}'.format(index, key)))
                supplied.append(tuple(values))
            verify_law(supplied, matrix, 'Supplied finite-support certificate')
            supplied_checked = True

    price_mean, demand_mean = matrix[0][2], matrix[1][2]
    price_second, demand_second, cross = matrix[0][0], matrix[1][1], matrix[0][1]
    require(price_mean > 0 and demand_mean > 0,
            'Regular realizable data with positive second moments require positive means')
    if price_second == price_mean ** 2:
        require(cross == price_mean * demand_mean,
                'Constant price requires cross moment equal to the product of means')
        probability = demand_mean ** 2 / demand_second
        atoms = []
        if probability < 1:
            atoms.append((1 - probability, price_mean, Fraction(0)))
        atoms.append((probability, price_mean, demand_second / demand_mean))
    else:
        # Prefer X=D, whose variance is strictly positive on the regular family.
        swap = cross * demand_mean <= demand_second * price_mean
        if swap:
            a, A, b, B = demand_mean, demand_second, price_mean, price_second
        else:
            a, A, b, B = price_mean, price_second, demand_mean, demand_second
        variance = A - a * a
        require(variance > 0 and cross * a <= A * b,
                'The explicit realizability construction could not certify these moments')
        probabilities = [variance / A, a * a / A]
        xs = [Fraction(0), A / a]
        means = [(A * b - a * cross) / variance, cross / a]
        residual = B - sum(probabilities[j] * means[j] ** 2 for j in range(2))
        require(residual >= 0 and all(y >= 0 for y in means),
                'Negative conditional moment in realizability construction')
        chosen = 0 if means[0] > 0 else 1
        require(means[chosen] > 0, 'No positive conditional mean for realizability construction')
        atoms = []
        for j in range(2):
            p, x, y = probabilities[j], xs[j], means[j]
            if j == chosen and residual > 0:
                second = y * y + residual / p
                conditional_probability = y * y / second
                branches = [(conditional_probability, second / y),
                            (1 - conditional_probability, Fraction(0))]
            else:
                branches = [(Fraction(1), y)]
            for conditional_probability, yvalue in branches:
                if conditional_probability == 0:
                    continue
                price, demand = (yvalue, x) if swap else (x, yvalue)
                atoms.append((p * conditional_probability, price, demand))
    verify_law(atoms, matrix, 'Automatically constructed rational certificate')
    return {
        'method': 'explicit_nonnegative_rational_law_with_exact_moment_identity',
        'atom_count': len(atoms),
        'supplied_support_checked_exactly': supplied_checked,
        'atoms_exact': [dict(zip(('probability', 'price', 'demand'),
                                 [rational_string(value) for value in atom])) for atom in atoms],
        'scope': 'Certifies one law in Phi; does not restrict the ambiguity set.'
    }


def compare_threshold_to_price(constants, price):
    # sign(U-price) = sign(C-sqrt(R)); all quantities below are rational.
    C = 2 * constants['H'] * (constants['m'] - price) + constants['k'] * constants['mu']
    R = constants['variance'] * constants['radical_squared']
    if C < 0:
        return -1
    return sign(C * C - R)


def derivative_sign(constants, price):
    # Exact sign of h'(price), valid on the certified supplier interval.
    alpha = constants['m'] - price
    beta, d = constants['beta'], constants['d']
    T = beta - alpha * alpha
    require(T > 0, 'Derivative sign requested outside its certified real domain')
    L = beta * d - 2 * beta * alpha + alpha ** 3
    if L <= 0:
        return 1  # mu>0 and T>0.
    return sign(constants['mu'] ** 2 * T ** 3 - constants['variance'] * L ** 2)


def enclose_w0(constants, threshold, cached):
    lower, upper = constants['f'], threshold.hi
    target_width = cache_tolerance(cached) / 128
    iterations = 0
    while upper - lower > target_width or lower <= constants['f']:
        midpoint = (lower + upper) / 2
        iterations += 1
        relative_to_U = compare_threshold_to_price(constants, midpoint)
        if relative_to_U <= 0:
            # midpoint >= U; never evaluate h outside [f,U].
            upper = midpoint
            continue
        derivative = derivative_sign(constants, midpoint)
        if derivative > 0:
            lower = midpoint
        elif derivative < 0:
            upper = midpoint
        else:
            lower = upper = midpoint
            break
    return Interval(lower, upper), iterations


def q_interval(constants, alpha, s, bits):
    alpha = Interval.of(alpha)
    t = (constants['beta'] - alpha.square()).sqrt(bits)
    return constants['mu'] + s * alpha / t


def certify_regular_domain(constants):
    require(compare_threshold_to_price(constants, constants['f']) > 0,
            'The source premise wholesale_price_threshold > supplier_unit_cost fails')
    for bits in (64, 128, 256, 512, 1024, 2048, 4096):
        s = Interval(constants['variance']).sqrt(bits)
        radical = Interval(constants['radical_squared']).sqrt(bits)
        threshold = constants['m'] + (constants['k'] * constants['mu'] - s * radical) / (2 * constants['H'])
        endpoint_alpha = constants['m'] - threshold
        delta = constants['beta'] - max(endpoint_alpha.lo ** 2,
                                        endpoint_alpha.hi ** 2, constants['d'] ** 2)
        if delta <= 0:
            continue
        q_lower = q_interval(constants, endpoint_alpha, s, bits)
        if q_lower.lo <= 0:
            continue
        return {'bits': bits, 's': s, 'A': radical, 'U': threshold,
                'supplier_delta_lower': delta, 'supplier_q_lower': q_lower.lo}
    raise CertificationError('Could not certify the strict full-supplier-interval regularity '
                             'conditions with outward rational enclosures. No endpoint was '
                             'removed and no denominator convention was introduced.')


def validate_instance(data):
    require(isinstance(data, dict), 'The instance JSON root must be an object')
    check_all_numbers(data)
    validate_metadata(data)
    matrix = validate_matrix(data)
    require(isinstance(field(data, 'derived'), dict), 'derived must be an object')
    # These three conditionally required fields are mandatory for a complete
    # numerical equation-(21) instance, including --validate-only.
    paths = ['derived.mean_price', 'derived.mean_demand',
             'derived.second_moment_price', 'derived.second_moment_demand',
             'derived.cross_moment', 'derived.demand_standard_deviation',
             'derived.beta', 'derived.wholesale_price_threshold',
             'derived.wholesale_price_no_sharing', 'unresolved.w_u', 'unresolved.w_l']
    caches = {path: numeric_field(data, path) for path in paths}
    f = numeric_field(data, 'supplier_unit_cost')
    require(f >= 0, 'supplier_unit_cost must be nonnegative')
    price_mean, mu = matrix[0][2], matrix[1][2]
    H, k, beta = matrix[1][1], matrix[0][1], matrix[0][0] / 4
    m = price_mean / 2
    variance, radical_squared = H - mu * mu, 4 * beta * H - k * k
    require(H > 0, 'E(D^2)>0 is required; no zero-denominator extension exists')
    require(variance > 0, 'Positive demand variance is required by the accepted regular construction')
    require(beta > 0, 'Positive beta is required by the accepted regular construction')
    require(radical_squared >= 0, 'The threshold square-root radicand is negative')
    constants = {'m': m, 'mu': mu, 'H': H, 'k': k, 'beta': beta,
                 'f': f, 'd': m - f, 'variance': variance,
                 'radical_squared': radical_squared}
    certificate = realizability_certificate(data, matrix)
    for path, value in [('derived.mean_price', price_mean), ('derived.mean_demand', mu),
                        ('derived.second_moment_price', matrix[0][0]),
                        ('derived.second_moment_demand', H), ('derived.cross_moment', k),
                        ('derived.beta', beta)]:
        require(caches[path] >= 0, path + ' must be nonnegative')
        check_cache(path, caches[path], value)
    require(caches['derived.demand_standard_deviation'] > 0,
            'The demand standard-deviation cache must be positive on this regular family')
    require(caches['derived.beta'] > 0, 'The beta cache must be positive on this regular family')
    regular = certify_regular_domain(constants)
    s, threshold, bits = regular['s'], regular['U'], regular['bits']
    check_cache('derived.demand_standard_deviation', caches['derived.demand_standard_deviation'], s)
    check_cache('derived.wholesale_price_threshold', caches['derived.wholesale_price_threshold'], threshold)
    w0, iterations = enclose_w0(constants, threshold, caches['derived.wholesale_price_no_sharing'])
    check_cache('derived.wholesale_price_no_sharing', caches['derived.wholesale_price_no_sharing'], w0)
    check_cache('unresolved.w_u', caches['unresolved.w_u'], w0)
    check_cache('unresolved.w_l', caches['unresolved.w_l'], f)

    lower_alpha = m - w0
    largest_abs_alpha = max(abs(lower_alpha.lo), abs(lower_alpha.hi), abs(constants['d']))
    outer_delta = beta - largest_abs_alpha ** 2
    require(outer_delta > 0, 'The entire closed outer interval has not passed the denominator check')
    q_min = q_interval(constants, lower_alpha, s, bits)
    require(q_min.lo > 0, 'Positive capacity on the entire outer interval could not be certified')
    delta_power_lower = outer_delta * Interval(outer_delta).sqrt(bits).lo
    require(delta_power_lower > 0, 'A positive finite-objective-bound denominator could not be certified')
    sqrt_beta_upper = Interval(beta).sqrt(bits).hi
    objective_bound = ((abs(constants['d']) + largest_abs_alpha) * s.hi * beta *
                       (largest_abs_alpha * mu + s.hi * sqrt_beta_upper + k / 2) /
                       (q_min.lo * delta_power_lower))

    # A rational point strictly within the true interval, using the certified
    # lower bound on w0. This is validation evidence, never an optimizer answer.
    witness_alpha = (m - w0.lo + constants['d']) / 2
    witness_t = Interval(beta - witness_alpha ** 2).sqrt(bits)
    witness_q = mu + s * witness_alpha / witness_t
    require(witness_q.lo > 0, 'Failed to certify the validation witness capacity')
    witness_profit = mu * witness_alpha - s * witness_t + k / 2
    witness_factor = ((constants['d'] - witness_alpha) * s * beta /
                      (witness_q * witness_t * witness_t * witness_t))
    witness_objective = witness_factor * witness_profit
    U_alpha = m - threshold
    U_profit = mu * U_alpha - s * (beta - U_alpha.square()).sqrt(bits) + k / 2
    require(U_profit.lo <= 0 <= U_profit.hi,
            'The threshold profit formula conflicts with the source zero-profit boundary')
    # Analytically, at U, t=(mu*A+k*s)/(2*H)>0 and Pi(U)=0.
    report = {
        'regular_family_certified': True,
        'arithmetic': 'Exact decimal-rational data, outward dyadic radical enclosures, exact derivative signs',
        'cache_tolerance': {'absolute': float(CACHE_ATOL), 'relative': float(CACHE_RTOL),
                            'scope': 'Numeric cache comparisons only; no model coefficients or domains are relaxed.'},
        'moment_realizability': certificate,
        'radical_enclosure_bits': bits,
        'threshold_enclosure': threshold.report(),
        'w0_enclosure': w0.report(),
        'w0_construction': 'Exact rational sign bisection justified by strict concavity on the full supplier interval',
        'w0_bisection_iterations': iterations,
        'alpha_lower_endpoint_enclosure': lower_alpha.report(),
        'alpha_upper_endpoint_exact': rational_string(constants['d']),
        'supplier_squared_denominator_lower_bound_exact': rational_string(regular['supplier_delta_lower']),
        'supplier_capacity_lower_bound_exact': rational_string(regular['supplier_q_lower']),
        'outer_squared_denominator_lower_bound_exact': rational_string(outer_delta),
        'outer_capacity_lower_bound_exact': rational_string(q_min.lo),
        'absolute_objective_bound_upper_exact': rational_string(objective_bound),
        'absolute_objective_bound_upper': finite_float(objective_bound),
        'validation_witness': {'alpha_exact': rational_string(witness_alpha),
                               'objective_enclosure': witness_objective.report(),
                               'scope': 'Feasible-domain validation only; not an optimized solution.'},
        'threshold_profit_enclosure': U_profit.report(),
        'threshold_zero_profit_identity': 't(U)=(mu*A+k*s)/(2*H); Pi(U)=0 on the certified branch',
        'input_primary_coefficients': 'Gurobi receives binary64 coefficients; exactness is mathematical, not exact-arithmetic solver output.'
    }
    return constants, report


def build_model(constants, requested_time):
    model = gp.Model('Model_M_equation_21_R1_R2_R3')
    try:
        model.Params.NonConvex = 2
        model.Params.FeasibilityTol = 1e-9
        model.Params.OptimalityTol = 1e-9
        model.Params.MIPGap = 1e-8
        model.Params.MIPGapAbs = 1e-10
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.TimeLimit = requested_time
        model.Params.LogToConsole = 0
        model.Params.OutputFlag = 1
        # Restore the documented unlimited defaults, including if a local
        # gurobi.env changed these parameters. No fixed memory cap is imposed.
        for name in ('MemLimit', 'SoftMemLimit'):
            info = model.getParamInfo(name)
            if info is None:
                raise RuntimeError('Required Gurobi memory parameter is unavailable: ' + name)
            model.setParam(name, info[5])
        availability = {}
        try:
            model.Params.InfUnbdInfo = 1
            availability['InfUnbdInfo'] = True
        except gp.GurobiError as exc:
            availability['InfUnbdInfo'] = False
            availability['InfUnbdInfo_error'] = str(exc)

        c = {key: coefficient(value, key) for key, value in constants.items()}
        nonnegative = {'s', 'A', 't0', 'z0', 'y0', 'g0', 't', 'z', 'y', 'u'}
        names = ['s', 'A', 'U', 'x', 'q0', 't0', 'z0', 'y0', 'g0',
                 'alpha', 'q', 'p', 'r', 'v', 't', 'z', 'y', 'u']
        variables = {name: model.addVar(lb=0.0 if name in nonnegative else -GRB.INFINITY,
                                         ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name=name)
                     for name in names}
        s, A, U = (variables[name] for name in ('s', 'A', 'U'))
        x, q0, t0, z0, y0, g0 = (variables[name] for name in ('x', 'q0', 't0', 'z0', 'y0', 'g0'))
        alpha, q, p, r, v, t, z, y, u = (variables[name] for name in ('alpha', 'q', 'p', 'r', 'v', 't', 'z', 'y', 'u'))
        m, mu, beta, d = c['m'], c['mu'], c['beta'], c['d']

        # R1: singleton algebraic data dependencies, using nonnegative roots.
        model.addQConstr(s * s == c['variance'], name='R1_sigma_squared')
        model.addQConstr(A * A == c['radical_squared'], name='R1_threshold_radical_squared')
        model.addQConstr(coefficient(2 * constants['H'], '2H') * U ==
                         coefficient(2 * constants['m'] * constants['H'] +
                                     constants['k'] * constants['mu'], 'threshold_constant') - s * A,
                         name='R1_threshold_eq17')

        # R2: full-domain global no-sharing response, globally sufficient here.
        model.addConstr(x >= m - U, name='R2_supplier_interval_lower_alpha')
        model.addConstr(x <= d, name='R2_supplier_interval_upper_alpha')
        model.addQConstr(t0 * t0 + x * x == beta, name='R2_response_radical')
        model.addQConstr(z0 == t0 * t0, name='R2_t0_squared')
        model.addQConstr(y0 == t0 * z0, name='R2_t0_cubed')
        model.addQConstr(q0 * t0 == mu * t0 + s * x, name='R2_capacity_eq18')
        model.addQConstr(g0 == q0 * y0 - beta * s * (d - x), name='R2_scaled_h_prime_eq50')
        model.addQConstr((x - m + U) * g0 == 0, name='R2_global_response_complementarity')

        # R3: complete closed alpha interval and pointwise equation-(21) lift.
        model.addConstr(alpha >= x, name='eq21_alpha_lower_wu_equals_w0')
        model.addConstr(alpha <= d, name='eq21_alpha_upper_wl_equals_f')
        model.addQConstr(t * t + alpha * alpha == beta, name='R3_response_radical')
        model.addQConstr(z == t * t, name='R3_t_squared')
        model.addQConstr(y == t * z, name='R3_t_cubed')
        model.addQConstr(q * t == mu * t + s * alpha, name='R3_capacity_eq18')
        model.addQConstr(p == mu * alpha - s * t + coefficient(constants['k'] / 2, 'k/2'),
                         name='R3_profit_eq16')
        model.addQConstr(u == q * y, name='R3_positive_fraction_denominator')
        model.addQConstr(r * u == beta * s * (d - alpha), name='R3_fraction_eq21_eq22')
        model.addQConstr(v == r * p, name='R3_retailer_profit_eq21')
        model.setObjective(v, GRB.MAXIMIZE)
        model.update()
        if (model.NumVars, model.NumConstrs, model.NumQConstrs) != (18, 4, 17):
            raise RuntimeError('Unexpected compiled R1--R3 structural counts')
        return model, variables, availability
    except Exception:
        model.dispose()
        raise


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
             'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if getattr(GRB, name, None) == code:
            return name
    return 'STATUS_{}'.format(code)


def available_attribute(model, name):
    try:
        return model.getAttr(name)
    except (AttributeError, gp.GurobiError):
        return None


def coefficient_statistics(model):
    buckets = {'linear_constraint': [], 'quadratic_constraint_linear': [],
               'quadratic_constraint_quadratic': [], 'rhs': [],
               'objective': [], 'finite_variable_bounds': []}
    for constraint in model.getConstrs():
        expression = model.getRow(constraint)
        for index in range(expression.size()):
            buckets['linear_constraint'].append(float(expression.getCoeff(index)))
        buckets['rhs'].append(float(constraint.RHS))
    for constraint in model.getQConstrs():
        expression = model.getQCRow(constraint)
        for index in range(expression.size()):
            buckets['quadratic_constraint_quadratic'].append(float(expression.getCoeff(index)))
        linear = expression.getLinExpr()
        for index in range(linear.size()):
            buckets['quadratic_constraint_linear'].append(float(linear.getCoeff(index)))
        buckets['rhs'].append(float(constraint.QCRHS))
    for variable in model.getVars():
        buckets['objective'].append(float(variable.Obj))
        for value in (float(variable.LB), float(variable.UB)):
            if math.isfinite(value) and abs(value) < GRB.INFINITY:
                buckets['finite_variable_bounds'].append(value)
    statistics = {}
    for name, values in buckets.items():
        absolute = [abs(value) for value in values if value != 0 and math.isfinite(value)]
        statistics[name] = {'coefficient_count': len(values), 'nonzero_count': len(absolute),
                            'min_abs_nonzero': min(absolute) if absolute else None,
                            'max_abs': max(absolute) if absolute else None}
    return statistics


def parameter_report(model):
    report = {}
    for name in ('NonConvex', 'Threads', 'NodefileStart', 'TimeLimit', 'FeasibilityTol', 'OptimalityTol', 'MIPGap', 'MIPGapAbs',
                 'MemLimit', 'SoftMemLimit', 'InfUnbdInfo', 'DualReductions'):
        try:
            value = model.getParamInfo(name)[2]
        except (TypeError, gp.GurobiError):
            continue
        if isinstance(value, float) and (not math.isfinite(value) or value >= GRB.INFINITY):
            value = 'unlimited'
        report[name] = value
    return report


class SolverBudget:
    def __init__(self, requested, metadata):
        self.requested = requested
        self.consumed = 0.0
        self.metadata = metadata
        metadata['solver_calls'] = []
        self.refresh()

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def refresh(self):
        self.metadata['requested_solver_time_seconds'] = self.requested
        self.metadata['consumed_solver_time_seconds'] = self.consumed
        self.metadata['remaining_solver_time_seconds'] = self.remaining()
        self.metadata['solver_time_accounting'] = 'Wall time inside optimize/computeIIS calls only'

    def call(self, kind, limit, function, model):
        record = {'operation': kind, 'time_limit_seconds': limit}
        self.metadata['solver_calls'].append(record)
        started = time.perf_counter()
        try:
            return function()
        except BaseException as exc:
            record['exception'] = '{}: {}'.format(type(exc).__name__, str(exc))
            raise
        finally:
            elapsed = time.perf_counter() - started
            self.consumed += elapsed
            record['elapsed_seconds'] = elapsed
            if kind.startswith('optimize'):
                record['gurobi_runtime_seconds'] = finite_float(available_attribute(model, 'Runtime'))
                raw = available_attribute(model, 'Status')
                if raw is not None:
                    record['raw_status'] = int(raw)
                    record['status'] = status_name(int(raw))
                count = available_attribute(model, 'SolCount')
                record['incumbent_found'] = bool(count is not None and count > 0)
            self.refresh()


def warning_callback(metadata):
    seen = set()
    metadata['numerical_warnings'] = []
    metadata['warning_collection_scope'] = 'Gurobi MESSAGE callbacks during optimization'

    def callback(model, where):
        if where != GRB.Callback.MESSAGE:
            return
        try:
            message = model.cbGet(GRB.Callback.MSG_STRING).strip()
            lower = message.lower()
            if any(word in lower for word in ('warning', 'numerical', 'ill-conditioned',
                                               'large coefficient', 'large matrix', 'large bounds')):
                if message not in seen:
                    seen.add(message)
                    metadata['numerical_warnings'].append(message)
        except Exception as exc:
            metadata.setdefault('callback_diagnostic_errors', []).append(str(exc))
    return callback


def snapshot(model, variables, constants, metadata):
    raw = int(model.Status)
    count = int(model.SolCount)
    metadata['raw_status'] = raw
    metadata['sol_count'] = count
    for attribute, key in [('ObjBound', 'objective_bound'), ('ObjBoundC', 'continuous_objective_bound')]:
        value = available_attribute(model, attribute)
        if value is not None:
            metadata[key] = finite_float(value)
    result = {'status': status_name(raw), 'objective_value': None,
              'variables': {}, 'mip_gap': None}
    if count <= 0:
        return result
    values = {name: float(variable.X) for name, variable in variables.items()}
    if not all(math.isfinite(value) for value in values.values()):
        raise RuntimeError('Gurobi incumbent contains a nonfinite variable value')
    result['objective_value'] = finite_float(model.ObjVal)
    result['mip_gap'] = finite_float(available_attribute(model, 'MIPGap'))
    m = coefficient(constants['m'])
    w = m - values['alpha']
    recovered = {'alpha': values['alpha'], 'w': w,
                 'Q': values['q'], 'gamma': 1.0 - values['r'],
                 'w_0': m - values['x'], 'w_u': m - values['x'],
                 'w_l': coefficient(constants['f']),
                 'wholesale_price_threshold': values['U'],
                 'Q_l': values['q0'], 'Pi': values['p']}
    qf_denominator = math.sqrt(coefficient(constants['beta'] - constants['d'] ** 2))
    if qf_denominator > 0:
        recovered['Q_u'] = coefficient(constants['mu']) + values['s'] * coefficient(constants['d']) / qf_denominator
    result['variables'] = {'model_variables': values, 'recovered': recovered}
    for attribute, key in [('ConstrVio', 'constr_vio'), ('BoundVio', 'bound_vio'), ('IntVio', 'int_vio')]:
        value = available_attribute(model, attribute)
        if value is not None:
            metadata[key] = finite_float(value)
    for attribute in ('MaxVio', 'ConstrResidual', 'DualVio', 'ComplVio'):
        value = available_attribute(model, attribute)
        if value is not None:
            metadata.setdefault('additional_solution_quality', {})[attribute] = finite_float(value)
    denominator = values['q0'] * values['y0']
    lower_share = None
    if denominator > 0:
        lower_share = 1.0 - ((coefficient(constants['d']) - values['x']) * values['s'] *
                             coefficient(constants['beta']) / denominator)
    metadata['endpoint_scope_comparison'] = {
        'equation_22_gamma_at_Q_l': finite_float(lower_share),
        'theorem_4_separate_gamma_at_Q_l': 0,
        'theorem_4_separate_gamma_at_Q_u': 1,
        'comparison_is_numerical': True,
        'equation_22_was_not_overridden': True,
        'qualification': 'At w0=U with positive h_prime(U), (22) can differ from Theorem 4 at Q_l.'
    }
    return result


def compute_iis_if_possible(model, budget, metadata):
    remaining = budget.remaining()
    if remaining <= 0:
        metadata['iis'] = {'attempted': False, 'reason': 'No Gurobi computation budget remains'}
        return
    report = {'attempted': True, 'time_limit_seconds': remaining}
    metadata['iis'] = report
    try:
        model.Params.TimeLimit = remaining
        budget.call('computeIIS', remaining, model.computeIIS, model)
        names = []
        for constraint in model.getConstrs():
            if constraint.IISConstr:
                names.append(constraint.ConstrName)
        for constraint in model.getQConstrs():
            if constraint.IISQConstr:
                names.append(constraint.QCName)
        report['constraint_names'] = names
        metadata['iis_constraint_names'] = names
        bounds = []
        for variable in model.getVars():
            if variable.IISLB:
                bounds.append({'variable': variable.VarName, 'bound': 'lower'})
            if variable.IISUB:
                bounds.append({'variable': variable.VarName, 'bound': 'upper'})
        report['variable_bounds'] = bounds
        minimal = available_attribute(model, 'IISMinimal')
        if minimal is not None:
            report['minimal'] = bool(minimal)
    except Exception as exc:
        report['error'] = '{}: {}'.format(type(exc).__name__, str(exc))


def optimize_with_diagnostics(model, variables, constants, budget, metadata):
    callback = warning_callback(metadata)
    model.Params.TimeLimit = budget.requested
    budget.call('optimize_initial', budget.requested, lambda: model.optimize(callback), model)
    answer = snapshot(model, variables, constants, metadata)
    if model.Status == GRB.INF_OR_UNBD:
        metadata['initial_status'] = {'raw_status': int(model.Status), 'status': 'INF_OR_UNBD'}
        remaining = budget.remaining()
        if remaining > 0:
            recheck = {'reason': 'Distinguish infeasibility from unboundedness',
                       'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                       'same_model_reset': True}
            metadata['status_rechecks'].append(recheck)
            model.Params.DualReductions = 0
            model.Params.TimeLimit = remaining
            model.reset()
            try:
                budget.call('optimize_inf_or_unbd_recheck', remaining,
                            lambda: model.optimize(callback), model)
            finally:
                raw = available_attribute(model, 'Status')
                recheck['raw_status'] = int(raw) if raw is not None else None
                recheck['status'] = status_name(int(raw)) if raw is not None else None
                count = available_attribute(model, 'SolCount')
                recheck['incumbent_found'] = bool(count is not None and count > 0)
            answer = snapshot(model, variables, constants, metadata)
        else:
            metadata['status_recheck_skipped'] = 'No remaining Gurobi computation budget'
    # Snapshot is taken before IIS so the final optimization status and solution
    # are preserved even when the optional IIS computation is interrupted.
    if answer['status'] == 'INFEASIBLE':
        compute_iis_if_possible(model, budget, metadata)
    return answer


def write_result(path, result):
    destination = Path(path)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open('w', encoding='utf-8') as stream:
        json.dump(result, stream, ensure_ascii=False, indent=2, allow_nan=False)
        stream.write('\n')


def main(argv=None):
    parser = argparse.ArgumentParser(description='Solve Model M using the exact accepted R1--R3 Gurobi representation.')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args(argv)
    metadata = {
        'raw_status': None,
        'status_rechecks': [],
        'formulation': 'Model M: equation (21), equation (22) recovery, accepted R1--R3 exact rewrite',
        'original_independent_decision_count': 1,
        'source_declared_decision_roles': ['alpha', 'w', 'Q', 'gamma'],
        'implementation_scope': 'Certified regular input family; exact lifted equations with floating-point Gurobi computation',
        'source_disclosures': [
            'w_u=w0 and w_l=f are derived from the page-22 affine interval mapping, not separately printed aliases.',
            'w0 is derived globally on [f,U]; it is not replaced by U or a numeric cache.',
            'The full closed alpha interval is retained, including both endpoints.',
            'No gamma bounds, endpoint-share overrides, or supplier-response constraints are added to the outer problem.',
            'The printed inverse at Q=E(D) remains undefined and is not evaluated.',
            'Source boundary branches outside the encoded intervals are not substituted into the equation-(21) objective.',
            'The supplied historical binding does not provide a scope field; applicability is checked against the current input family.'
        ],
        'global_response_validation': {
            'performed': False,
            'reason': 'Separate recovered-share supplier validation is not part of equation-(21) feasibility.',
            'stackelberg_outcome_claimed': False
        }
    }
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    model = None
    budget = None
    try:
        require(math.isfinite(args.time_limit) and args.time_limit > 0,
                '--time-limit must be a positive finite number of seconds')
        budget = SolverBudget(args.time_limit, metadata)
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            data = json.load(stream, parse_float=Decimal, parse_constant=reject_constant,
                             object_pairs_hook=unique_object)
        instance_id = field(data, 'metadata.instance_id')
        require(isinstance(instance_id, str), 'metadata.instance_id must be a string')
        result['instance_id'] = data['metadata']['instance_id']
        constants, validation_report = validate_instance(data)
        metadata['input_validation'] = validation_report

        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB

        metadata['gurobi_version'] = list(gp.gurobi.version())
        model, variables, parameter_availability = build_model(constants, args.time_limit)
        metadata['parameter_availability'] = parameter_availability
        metadata['compiled_model_size'] = {
            'variables': int(model.NumVars), 'linear_constraints': int(model.NumConstrs),
            'quadratic_constraints': int(model.NumQConstrs),
            'general_constraints': int(model.NumGenConstrs),
            'integer_variables': int(model.NumIntVars), 'binary_variables': int(model.NumBinVars),
            'auxiliary_variables': int(model.NumVars) - 1
        }
        metadata['coefficient_statistics'] = coefficient_statistics(model)
        metadata['parameters'] = parameter_report(model)
        metadata['raw_status'] = int(model.Status)
        if args.validate_only:
            result.update(status='VALIDATED', objective_value=None, variables={}, mip_gap=None, error=None)
            metadata['optimization_performed'] = False
            metadata['sol_count'] = int(model.SolCount)
            metadata['numerical_warnings'] = []
            metadata['warning_collection_scope'] = 'No optimization; no optimization MESSAGE callbacks occurred.'
        else:
            metadata['optimization_performed'] = True
            result.update(optimize_with_diagnostics(model, variables, constants, budget, metadata))
            result['error'] = None
    except (Exception, KeyboardInterrupt) as exc:
        result['status'] = 'ERROR'
        result['error'] = '{}: {}'.format(type(exc).__name__, str(exc))
        metadata['exception_traceback'] = traceback.format_exc()
        if model is not None:
            raw = available_attribute(model, 'Status')
            if raw is not None:
                metadata['raw_status'] = int(raw)
            # Preserve actual incumbent information when an optimize call raises.
            try:
                partial = snapshot(model, variables, constants, metadata)
                result['objective_value'] = partial['objective_value']
                result['variables'] = partial['variables']
                result['mip_gap'] = partial['mip_gap']
            except Exception as extraction_error:
                metadata['exception_solution_extraction_error'] = str(extraction_error)
    finally:
        if budget is not None:
            budget.refresh()
            result['runtime_seconds'] = budget.consumed
        if model is not None:
            try:
                metadata['final_parameters'] = parameter_report(model)
            except Exception as exc:
                metadata['parameter_reporting_error'] = str(exc)
        # Always persist the real status/available incumbent after Gurobi returns.
        try:
            write_result(args.output, result)
        finally:
            if model is not None:
                model.dispose()
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    from moment_market import moment_cli_if_selected
    selected=moment_cli_if_selected(Path(__file__).resolve())
    sys.exit(main() if selected is None else selected)
