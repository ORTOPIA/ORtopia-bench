import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


WIDTHS = {
    'small': ('0.20', '0.25', '0.30'),
    'medium': ('0.40', '0.45', '0.50', '0.60'),
    'large': ('0.70', '0.80', '1'),
}
CASES = {f'{tier}_{i:02d}': (tier, Fraction(width))
         for tier, widths in WIDTHS.items() for i, width in enumerate(widths, 1)}
COUNTS = {'governments': 1, 'suppliers': 1, 'periods': 1,
          'strategic_scalars': 3, 'scalar_shocks': 1,
          'discrete_scenario_records': 0, 'recourse_blocks': 0}
MODEL = '9df6d5e1abea1d353adb2aa06988ec7334204bbf530b1fd582e920067e02cb56'
RESPONSE_FIELDS = {'actions', 'expected_sales', 'supplier_profit', 'objective', 'supplier_certificate'}
LIMITS = [
    'The certificate uses nonnegative production, an affine demand function and one continuous uniform shock. Page 1256 following equation (35) states nonnegative quantity and demand. The verifier checks condition (9) at the optimum and checks every admissible boundary separately.',
    'The subsidy, price and quantity are chosen before the shock. The verifier checks scalar actions and integrates the full law. No realized history or sampled trajectory is part of this model.',
    'The verifier reconstructs the calculation from the supplied parameters. The parameter labels have no approved increasing structural scale.',
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'duplicate JSON key {key!r}')
        result[key] = value
    return result


def reject_constant(token):
    raise ValueError(f'nonfinite JSON number {token}')


def read_document(path):
    with path.open('rb') as stream:
        raw = stream.read()
    data = json.loads(raw.decode('utf-8-sig'), parse_float=Decimal,
                      parse_constant=reject_constant, object_pairs_hook=unique_object)
    return data, len(raw)


def exact_keys(value, names, path):
    require(type(value) is dict, f'{path} must be an object')
    expected = set(names)
    actual = set(value)
    require(actual == expected,
            f'{path} missing {sorted(expected - actual)}, unexpected {sorted(actual - expected)}')


def numeric_equal(value, expected, allow_ratio):
    if type(value) in (int, Decimal):
        return value == expected
    if not allow_ratio or type(value) is not str:
        return False
    numerator, slash, denominator = value.partition('/')
    digits = numerator[1:] if numerator.startswith('-') else numerator
    if not digits.isascii() or not digits.isdigit():
        return False
    if not slash:
        return int(numerator) == expected
    if not denominator.isascii() or not denominator.isdigit():
        return False
    divisor = int(denominator)
    return divisor > 0 and int(numerator) == expected * divisor


def compare(value, expected, path, allow_ratio=False):
    if type(expected) is dict:
        exact_keys(value, expected, path)
        for key, item in expected.items():
            compare(value[key], item, f'{path}.{key}', allow_ratio)
    elif type(expected) is list:
        require(type(value) is list and len(value) == len(expected), f'{path} has the wrong shape')
        for i, item in enumerate(expected):
            compare(value[i], item, f'{path}[{i}]', allow_ratio)
    elif type(expected) is str:
        require(type(value) is str and value == expected, f'{path} expected {expected!r}, got {value!r}')
    else:
        require(numeric_equal(value, expected, allow_ratio), f'{path} expected {expected}, got {value!r}')


def input_number(value, possibilities, path):
    # Match the finite parameter choices by exact numeric equality, using the actual file.
    for item in possibilities:
        if numeric_equal(value, item, False):
            return Fraction(item)
    raise ValueError(f'{path} is outside the frozen generator choices: {value!r}')


def parameters(data, identifier, byte_count, checks):
    exact_keys(data, {'instance_id', 'c', 'Gamma', 'v', 'u', 'y', 'epsilon', 'derived', 'metadata'}, 'instance')
    require(identifier in CASES, f'unknown frozen case {identifier!r}')
    tier, width = CASES[identifier]
    noise, demand = data['epsilon'], data['y']
    compare(noise, {'family': 'uniform', 'halfwidth': width}, 'epsilon')
    a = width
    exact_keys(demand, {'family', 'd_bar', 'elasticity'}, 'y')
    compare(demand['family'], 'linear', 'y.family')
    c = input_number(data['c'], range(3, 11), 'c')
    b = input_number(demand['elasticity'], range(1, 11), 'y.elasticity')
    d = input_number(demand['d_bar'], (b*c + a*j/4 for j in (5, 6, 7, 8)), 'y.d_bar')
    m = d - b*c
    g = input_number(data['Gamma'], (m + a*j/4 for j in (2, 3, 4)), 'Gamma')
    if identifier == 'large_03':
        require((c, b, d, a, g) == (3, 2, 8, 1, 3), 'large_03 fixed tuple mismatch')
    compare(data['v'], 0, 'v')
    compare(data['u'], 0, 'u')
    descriptors = {'y_prime': -b, 'y_double_prime': 0}
    for key, kind in [('F_epsilon', 'cdf'), ('f_epsilon', 'density'), ('F_epsilon_inverse', 'quantile_open')]:
        descriptors[key] = {'kind': 'symmetric_uniform_' + kind, 'halfwidth': a}
    compare(data['derived'], descriptors, 'derived')
    metadata = data['metadata']
    require(type(metadata) is dict, 'metadata must be an object')
    for key, expected in {'mathematical_model_sha256': MODEL, 'scale': 3, 'size_axis': 'parameter_stratum',
                          'size_label_role': 'parameter_id', 'structural_counts': COUNTS}.items():
        compare(metadata[key], expected, 'metadata.' + key)
    require(0 < 3*a < b*c and a < m <= 2*a and m < g <= 2*m, 'coupled parameter inequalities failed')
    density = 1/(2*a)
    mass = density * (a - (-a))
    mean = density * (a**2 - (-a)**2)/2
    variance = density * (a**3 - (-a)**3)/3 - mean**2
    require(mass == 1 and mean == 0 and variance == a**2/3, 'uniform law moments failed')
    checks.append(f'{identifier}, tier={tier}, full input bytes={byte_count}, c={c}, b={b}, d={d}, a={a}, Gamma={g}, m={m}, m/a={m/a}, (Gamma-m)/a={(g-m)/a}')
    checks.append(f'One subsidy and two scalar follower actions, one period and one shock. Scenario records=0, recourse blocks=0. Uniform density={density}, mass={mass}, mean={mean}, variance={variance}.')
    return c, b, d, a, g


def capped_mean(low, high, cap):
    # E[min(D,cap)] = E[D] - E[(D-cap)_+] for uniform D.
    tail = max(0, high-cap)**2 - max(0, low-cap)**2
    return (low+high)/2 - tail/(2*(high-low))


def split_integral(low, high, cap):
    # The minimum is linear on each side of the cut, so trapezoids integrate it exactly.
    cut = max(low, min(high, cap))
    left = (cut-low) * (min(low, cap) + min(cut, cap))
    right = (high-cut) * (min(cut, cap) + min(high, cap))
    return (left+right)/(2*(high-low))


def audit_response(record, target_sales, c, b, d, a, label, checks):
    exact_keys(record, RESPONSE_FIELDS, label)
    # At a joint interior optimum, the two original profit derivatives imply S=b(p-c).
    p = c + target_sales/b
    fractile = (p-c)/p
    offset = -a + 2*a*fractile
    capped_noise = capped_mean(-a, a, offset)
    required_mean = target_sales - capped_noise
    r = p - (d-required_mean)/b
    q = required_mean + offset
    actions = {'r': r, 'p': p, 'q': q}
    compare(record['actions'], actions, label + '.actions', True)
    x = d - b*(p-r)
    low, high = x-a, x+a
    boundary = r + (d-a)/b
    require(r >= 0 and c < p < boundary and 0 < low < q < high, f'{label} physical support or actions invalid')
    for cap in (low-a, low, x, q, high, high+a):
        require(capped_mean(low, high, cap) == split_integral(low, high, cap), f'{label} integration mismatch at cap {cap}')
    sales = split_integral(low, high, q)
    profit = p*sales - c*q
    cost = r*sales
    cdf = (q-low)/(high-low)
    dq = p*(1-cdf) - c
    dp = sales - b*p*cdf
    require(0 < cdf < 1 and cdf == fractile and -a < offset < a, f'{label} quantile mismatch')
    require(dq == 0 and dp == 0 and sales == target_sales, f'{label} original payoff gradients or sales failed')

    def profile(price):
        center = d - b*(price-r)
        left, right = center-a, center+a
        # For price>c, quantity slopes outside support are price-c and -c.
        # Inside, the strictly decreasing slope vanishes at this quantity.
        best_quantity = left + (right-left)*(price-c)/price
        units = capped_mean(left, right, best_quantity)
        return price*units - c*best_quantity, units - b*(price-c)

    value, slope = profile(p)
    mu = b - a/c
    curvature = -2*b + c*c/(p**3 * (1/(2*a)))
    curvature_bound = -2*mu
    require(mu > 0 and curvature < curvature_bound < 0, f'{label} global curvature bound failed')
    at_cost_low = d-b*(c-r)-a
    _, slope_at_boundary = profile(boundary)
    require(at_cost_low > 0 > slope_at_boundary and slope == dp, f'{label} profile root bracket failed')
    # V(t) <= V(p)+V'(p)(t-p)-mu*(t-p)^2. Maximizing this quadratic
    # gives an upper bound for EVERY t>c, even on the affine continuation.
    # Prices in [0,c] earn <=(p-c)q. At negative prices demand and q are nonnegative.
    supplier_upper = max(0, value + slope**2/(4*mu))
    require(profit > 0 and profit == supplier_upper, f'{label} follower bounds differ: {profit}, {supplier_upper}')
    for other in ((c+p)/2, (p+boundary)/2):
        other_value, _ = profile(other)
        gap = value-other_value
        require(gap == (other-p)**2*(b-a*c*c/(other*p*p)) and gap >= mu*(other-p)**2 > 0,
                f'{label} price payoff gap failed at {other}')
    # At cost the zero-profit interval ends at the bottom of the demand support.
    cost_high = at_cost_low + 2*a
    for qty in (0, at_cost_low, at_cost_low+a):
        payoff = c*(split_integral(at_cost_low, cost_high, qty)-qty)
        require((payoff == 0 if qty <= at_cost_low else payoff < 0), f'{label} cost-price boundary payoff failed')
    poly = [2*b, -(d+b*(r+c)), 0, a*c*c]
    require(((poly[0]*p+poly[1])*p+poly[2])*p+poly[3] == 0, f'{label} price polynomial residual')
    certificate = {
        'demand_support': [low, high], 'quantity_service_fractile': cdf,
        'noise_quantile': q-x, 'expected_capped_noise': sales-x,
        'price_root_bracket': [c, boundary], 'price_polynomial_descending': poly,
        'profile_derivative_at_bracket': [at_cost_low, slope_at_boundary],
        'profile_derivative_at_response': slope, 'condition_9_at_response': curvature,
        'condition_9_upper_bound_for_p_above_cost': curvature_bound,
        'price_loss_coefficient_lower_bound': mu,
        'quantity_square_loss_coefficient_inside_support': p/(2*(high-low)),
        'best_quantities_at_price_equal_to_cost': [0, at_cost_low],
        'profit_lower_bound': profit, 'profit_upper_bound': supplier_upper,
    }
    for key, expected in {'expected_sales': sales, 'supplier_profit': profit, 'objective': cost,
                          'supplier_certificate': certificate}.items():
        compare(record[key], expected, label + '.' + key, True)
    checks.append(f'{label} r={r}, p={p}, q={q}, z={p-r}, support=[{low},{high}], integrated sales={sales}, expenditure={cost}. Original profit derivatives dq={dq}, dp={dp}.')
    checks.append(f'{label} price bracket=[{c},{boundary}], endpoint slopes=[{at_cost_low},{slope_at_boundary}], condition (9)={curvature}, uniform curvature upper bound={curvature_bound}, supplier profit bounds=[{profit},{supplier_upper}].')
    return r, p, q, sales, cost


def verify(data, solution, identifier, byte_count, checks):
    c, b, d, a, g = parameters(data, identifier, byte_count, checks)
    extras = {'instance_id', 'status', 'lower_bound', 'upper_bound', 'government_certificate', 'slack_feasible_response'}
    exact_keys(solution, RESPONSE_FIELDS | extras, 'solution')
    compare(solution['instance_id'], identifier, 'solution.instance_id')
    m = d-b*c
    # For all r>=0, V'(c+)>=m-a and B-c=(m+br-a)/b>0.
    # V'(B)=-(B-c)[b-a(B+c)/B^2] <= -(B-c)(b-2a/c) < 0.
    # The unique root therefore has positive minimum demand at every finite subsidy.
    require(m-a > 0 and b-2*a/c > 0 and d-a > 0, 'all-subsidy boundary proof failed')
    binding = {key: solution[key] for key in RESPONSE_FIELDS}
    r, p, q, sales, cost = audit_response(binding, g, c, b, d, a, 'binding', checks)
    slack_r, _, _, slack_sales, slack_cost = audit_response(solution['slack_feasible_response'], g+a, c, b, d, a, 'slack', checks)

    # On the complete response graph S=b(p-c) and br=b(p-c)-d+bp+a(c/p)^2.
    # The derivative of r has this uniform lower bound and r(p)>=2p-c-d/b -> infinity.
    slope_floor = 2*(b-a/c)/b
    rebate_at_cost_limit = (a-m)/b
    require(slope_floor > 0 and rebate_at_cost_limit < 0, 'inverse response does not cover all nonnegative rebates')
    first_price = c + g/b
    first_rebate = (b*(first_price-c)-d+b*first_price+a*(c/first_price)**2)/b
    lower = first_rebate*g
    # From S>=g, monotonicity gives r>=first_rebate. Both terms in
    # rS-lower = r(S-g)+g(r-first_rebate) are then nonnegative.
    require(first_rebate > 0 and sales >= g and (p,r) == (first_price,first_rebate) and cost == lower,
            'binding expenditure does not attain the independent lower bound')
    slack_gap = slack_r*(slack_sales-g) + g*(slack_r-first_rebate)
    require(slack_sales-g == a and slack_r > first_rebate and slack_cost-lower == slack_gap > 0,
            'slack policy or expenditure decomposition failed')
    headroom = b*c-(2*g-m+a)
    require(headroom > 0 and first_rebate < c and p-r > 0, 'claimed effective-price boundary margin failed')
    gov = {'target': g, 'adoption_slack': sales-g, 'least_feasible_price': first_price,
           'least_feasible_subsidy': first_rebate, 'dr_dp_lower_bound': slope_floor,
           'cost_minus_optimal_subsidy': c-first_rebate}
    compare(solution['government_certificate'], gov, 'government_certificate', True)
    compare(solution['lower_bound'], lower, 'lower_bound', True)
    compare(solution['upper_bound'], cost, 'upper_bound', True)
    compare(solution['status'], 'optimal', 'status')
    checks.append(f'All-subsidy bracket margins m-a={m-a}, b-2a/c={b-2*a/c}. Inverse response limit at c={rebate_at_cost_limit}, derivative lower bound={slope_floor}.')
    checks.append(f'Government expenditure bounds=[{lower},{cost}], gap={cost-lower}. Binding slack={sales-g}, second-policy slack={slack_sales-g}, excess expenditure={slack_gap}. c-R={c-r}, bc-(2Gamma-m+a)={headroom}.')
    return cost


def verify_documents(instance, solution_doc):
    report = {'instance_id': instance.stem, 'passed': False, 'checks': [], 'limitations': list(LIMITS)}
    try:
        data, byte_count = read_document(instance)
        require(type(data) is dict and type(data.get('instance_id')) is str, 'instance must carry a string instance_id')
        report['instance_id'] = data['instance_id']
        solution, _ = read_document(solution_doc)
        report['objective_exact'] = str(verify(data, solution, data['instance_id'], byte_count, report['checks']))
        report['passed'] = True
    except (ValueError, TypeError, KeyError, ArithmeticError, OSError, RecursionError) as error:
        report['checks'].append(f'Verification failed: {type(error).__name__}: {error}')
    return report
