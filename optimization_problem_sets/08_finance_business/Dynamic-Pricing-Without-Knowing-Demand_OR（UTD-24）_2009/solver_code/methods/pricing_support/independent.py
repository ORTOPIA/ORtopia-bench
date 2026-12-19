from fractions import Fraction
from math import isqrt, nextafter, inf


def _need(condition, label):
    if not condition:
        raise ValueError(label)


def _keys(obj, names, path):
    _need(type(obj) is dict and len(obj) == len(names), path + ' fields')
    _need(all(name in obj for name in names), path + ' fields')


def _same(actual, expected, path):
    kind = type(expected)
    if kind is dict:
        _keys(actual, expected, path)
        for key, value in expected.items():
            _same(actual[key], value, path + '.' + key)
    elif kind is list:
        _need(type(actual) is list and len(actual) == len(expected), path + ' length or type')
        for i, value in enumerate(expected):
            _same(actual[i], value, path + '[' + str(i) + ']')
    elif kind is float:
        _need(type(actual) in (int, float) and actual == expected, path + ' number')
    else:
        _need(type(actual) is kind and actual == expected, path + ' value or type')


def _edge(value, upper):
    exact = Fraction(value)
    nearest = float(exact)
    error = Fraction(nearest) - exact
    if upper and error < 0:
        return nextafter(nearest, inf)
    if not upper and error > 0:
        return nextafter(nearest, -inf)
    return nearest


def _ordinal(label):
    names = ('small', 'medium', 'large')
    if type(label) is int:
        number = label
    else:
        _need(type(label) is str and 0 < len(label) <= 128, 'instance ID type or length')
        text = label.strip().lower()
        _need(text and text.isascii(), 'instance ID characters')
        if not text.isdigit():
            for tier, name in enumerate(names):
                prefix = name if text.startswith(name) else name[0]
                if not text.startswith(prefix):
                    continue
                suffix = text[len(prefix):]
                if not suffix:
                    return tier, 0
                digits = suffix.lstrip(' -_')
                _need(digits.isdigit(), 'tier ID syntax')
                ordinal = int(digits)
                _need(1 <= ordinal <= 65536, 'tier ordinal range')
                return tier, ordinal - 1
            raise ValueError('unknown ID tier')
        number = int(text)
    _need(1 <= number <= 196608, 'interleaved ID range')
    index, tier = divmod(number - 1, 3)
    return tier, index


def _family(instance):
    _keys(instance, ('instance_id', 'size', 'scale', 'parameters', 'construction'), 'instance')
    tier, index = _ordinal(instance['instance_id'])
    n = (100, 1000, 10000)[tier]
    _same(instance['scale'], n, 'economic scale')
    _same(instance['size'], ('small', 'medium', 'large')[tier], 'size')
    p = instance['parameters']
    _need(type(p) is dict, 'parameters type')
    peak = p['minimum_peak_revenue_rate']
    _need(type(peak) in (int, float) and 32*n <= peak < 33*n, 'actual peak threshold range')
    threshold = Fraction(peak) / n
    encoded = (threshold - 32) * 16777216
    _need(encoded.denominator == 1, 'peak threshold lattice')
    variant = int(encoded)
    decoded_index, salt = divmod(variant, 256)
    _need(decoded_index == index, 'ID and mathematical variant disagree')
    normalized_stock = (5, 10, 6, 9, 7, 8)[(index + salt) % 6]
    x = n * normalized_stock
    off = {'kind': 'positive_infinity'} if (index + salt) % 2 else {'kind': 'finite', 'value': 20.0}
    expected_p = {
        'initial_inventory': x, 'selling_horizon': 1.0, 'price_lower': 5.0,
        'price_upper': 10.0, 'shutoff_price': off, 'demand_rate_bound': float(19*n),
        'demand_slope_lower': float(Fraction(n, 4)), 'demand_slope_upper': float(Fraction(9*n, 8)),
        'minimum_peak_revenue_rate': float(n*threshold), 'poisson_process': {'family': 'poisson', 'rate': 1.0}
    }
    _same(p, expected_p, 'parameters')
    base = {'n': n, 'normalized_stock': normalized_stock, 'variant': variant,
            'normalized_rate_bound': 19.0, 'normalized_slope_bounds': [0.25, 1.125],
            'normalized_peak_floor': float(threshold)}
    _need(x % 10 == 0, 'hard slope integrality')
    construction = {
        'base_data': base,
        'provenance': 'Section 6.3 price interval, horizon, market sizes and positive-part linear form. The specific class thresholds, stock variants and pair of curves are deterministic experimental data.',
        'curve_formula': 'lambda(p)=max(0,A-B*p) for all p>=0. The positive-rate inverse is (A-l)/B. Revenue is l*(A-l)/B with r(0)=0.',
        'hard_curve': {'A': 2*x, 'B': x//10}, 'second_curve': {'A': 12*n, 'B': n},
        'nondegeneracy': 'Hard peak price 10 versus alternative peak price 6. Both have positive ordinary rates. In normalized units (2*sqrt(v)-p)_+ has peak v for 32<=v<=33, so changing the peak threshold can change membership.',
        'terminal_salvage': 0.0
    }
    _same(instance['construction'], construction, 'construction')
    return n, index, salt, base, p, construction


def _scalars(p):
    names = ('price_lower', 'price_upper', 'selling_horizon', 'initial_inventory', 'demand_rate_bound', 'demand_slope_lower', 'demand_slope_upper', 'minimum_peak_revenue_rate')
    return tuple(Fraction(p[key]) for key in names)


def _curve(p, curve):
    a, b, T, x, M, low, high, m = _scalars(p)
    A, B = Fraction(curve['A']), Fraction(curve['B'])
    _need(0 < a < b and T > 0 and x > 0 and 0 < low <= B <= high, 'curve domains')
    def rate(q):
        return max(Fraction(0), A - B*q)
    first, last = rate(a), rate(b)
    _need(0 < last < first <= M, 'entire ordinary rate range')
    _need((A-first)/B == a and (A-last)/B == b and 1/B <= 1/low, 'inverse interval and coefficient')
    choke = A/B
    _need(choke > b and rate(choke) == 0, 'positive-part extension')
    if p['shutoff_price']['kind'] == 'finite':
        _need(rate(Fraction(p['shutoff_price']['value'])) == 0, 'finite shutoff rate')
    # Beyond the choke both demand and p times demand vanish identically.
    # q min(x,T lambda(q)) is linear on the stock-limited part and a
    # concave quadratic on the time-limited part. Include all breakpoints.
    points = [a, b]
    for q in (A/(2*B), (A-x/T)/B):
        if a < q < b:
            points.append(q)
    pu = max(points, key=lambda q: q*rate(q))
    pc = min(points, key=lambda q: abs(rate(q)-x/T))
    pd = max(points, key=lambda q: q*min(x, T*rate(q)))
    peak = pu*rate(pu)
    _need(0 < m <= peak and pd == max(pu, pc), 'peak and benchmark decisions')
    duration = min(T, x/rate(pd))
    consumed = duration*rate(pd)
    jd = max(q*min(x, T*rate(q)) for q in points)
    _need(0 < consumed <= x and pd*consumed == jd and 0 < duration <= T, 'benchmark path and resource')
    record = {'ordinary_rate_interval': [float(last), float(first)], 'choke': float(choke),
              'rate_quadratic_coefficient': float(-1/B), 'inverse_slope_magnitude': float(1/B),
              'inverse_lipschitz_limit': float(1/low), 'peak_revenue_rate': float(peak),
              'pu': float(pu), 'pc': float(pc), 'pD': float(pd), 'ordinary_duration': float(duration),
              'off_duration': float(T-duration), 'consumption': float(consumed), 'benchmark_revenue': float(jd)}
    return record, jd, last


def _ceil_ratio(num, den):
    return (num + den - 1) // den


def _mass_payload(k):
    # Audit the integer metadata as well as the two normalized endpoints.
    unit = 1 << 44
    r = min(k, 8*(isqrt(k)+1))
    left_lo = left_hi = right_lo = right_hi = unit
    retained = full = unit
    for j in range(1, r+1):
        left_lo = left_lo*(k+1-j)//k
        left_hi = _ceil_ratio(left_hi*(k+1-j), k)
        right_lo = right_lo*k//(k+j)
        right_hi = _ceil_ratio(right_hi*k, k+j)
        retained += left_lo + right_lo
        full += left_hi + right_hi
    tails = [_ceil_ratio(left_hi*(k-r), r), _ceil_ratio(right_hi*k, r+1)]
    full += sum(tails)
    ends = [_edge(Fraction(unit, full), False), _edge(Fraction(unit, retained), True)]
    return {'mean': k, 'index': k, 'radius': r, 'unit': unit, 'retained_lower': retained,
            'full_upper': full, 'tail_upper': tails, 'interval': ends}


def _independent_mass(k):
    # Backward Horner sums. S_j denotes the sum on a side from distance
    # j outward, divided by its mass at j. The omitted side at radius r
    # lies between zero and its geometric majorant. Both S_0 include 1.
    unit = 1 << 96
    r = min(k, 12*(isqrt(k)+1))
    left_lo = right_lo = unit
    left_hi = _ceil_ratio(unit*k, r)
    right_hi = unit + _ceil_ratio(unit*k, r+1)
    for j in range(r, 0, -1):
        left_lo = unit + (k-j+1)*left_lo//k
        left_hi = unit + _ceil_ratio((k-j+1)*left_hi, k)
        right_lo = unit + k*right_lo//(k+j)
        right_hi = unit + _ceil_ratio(k*right_hi, k+j)
    return Fraction(unit, left_hi+right_hi-unit), Fraction(unit, left_lo+right_lo-unit), r


def shutoff_action(parameters, time, past_prices, past_sales):
    return dict(parameters['shutoff_price'])


def _ratio(q):
    return [q.numerator, q.denominator]


def _offer(grid, T, stock, off, time, completed, sold):
    # Offer for the next transaction. An arriving customer pays the
    # outstanding offer, after which the inventory update takes effect.
    count = len(grid)
    delta = T/(count*count)
    _need(0 <= time <= T and type(sold) is int and 0 <= sold <= stock, 'policy time or inventory')
    if sold == stock or time == T:
        return dict(off)
    _need(type(completed) is list and len(completed) == min(count, time//delta), 'completed test windows')
    _need(all(type(v) is int and 0 <= v <= sold for v in completed) and sum(completed) <= sold, 'past unit sales')
    if len(completed) < count:
        i = len(completed)
    else:
        rates = [v/delta for v in completed]
        revenues = [q*d for q, d in zip(grid, rates)]
        errors = [abs(d-stock/T) for d in rates]
        i = max(revenues.index(max(revenues)), errors.index(min(errors)))
    return {'kind': 'ordinary', 'index': i, 'price_fraction': _ratio(grid[i])}


def _paper(p, n, modal_upper):
    a, b, T, x, M, low, high, m = _scalars(p)
    count = next(i for i in range(1, 11) if i**4 >= n)
    width = b-a
    grid = [((count-i)*a+i*b)/count for i in range(count)]
    tau, delta = T/count, T/(count*count)
    _need(grid[0] == a and grid[-1] < b and count*delta == tau < T, 'exploration schedule')
    off = p['shutoff_price']
    for i, q in enumerate(grid):
        action = _offer(grid, T, int(x), off, i*delta, [0]*i, 0)
        _need(action['price_fraction'] == _ratio(q), 'scheduled test action')
    examples = []
    for z in ([0]*count, [0]*(count-1)+[1]):
        offer = _offer(grid, T, int(x), off, tau, z, sum(z))
        examples.append({'counts': z, 'next_offer': offer})
    depleted = _offer(grid, T, int(x), off, delta/2, [], int(x))
    # Here a=b/2, so q(b-q)=b^2/4-(q-b/2)^2 has maximum b^2/4.
    _need(2*a == b, 'endpoint-floor domain')
    end_rate = max(Fraction(0), (m-high*b*b/4)/b)
    # The mean price gap during testing is width*(count+1)/(2*count).
    # Any exploitation choice has price gap at least width/count.
    gap_integral = width*(tau*(count+1)/(2*count) + (T-tau)/count)
    mu = T*end_rate + low*gap_integral
    floors = [end_rate+low*(b-q) for q in grid]
    _need(mu == delta*sum(floors)+(T-tau)*min(floors) and 0 < mu <= M*T, 'full-horizon rate floor')
    second_moment = mu*mu + mu
    sales = x*mu*mu/(x*mu+second_moment)
    rev = a*sales
    ceiling = min(b*x, b*M*T)
    _need(0 < sales < x and 0 < rev < ceiling, 'policy moment bounds')
    hard_regret = 1-a*(1-Fraction(modal_upper))/b
    record = {'scope': 'Algorithm 1 with pre-sale payment and post-sale shutoff', 'kappa': count,
              'tau': float(tau), 'delta': float(delta), 'test_window': '[i*T/kappa^2,(i+1)*T/kappa^2) for zero-based i',
              'grid': [_ratio(q) for q in grid], 'tie_break': 'lowest index for each extremum',
              'examples': examples, 'on_depletion': depleted, 'rate_floor_at_b': _edge(end_rate, False),
              'clock_floor_if_no_stockout': _edge(mu, False), 'uniform_revenue_lower': _edge(rev, False),
              'uniform_benchmark_upper': _edge(ceiling, True),
              'uniform_regret_upper_transaction_convention': _edge(1-rev/ceiling, True),
              'hard_curve_regret_upper_transaction_convention': _edge(hard_regret, True), 'replications': 0}
    return record


def _verify(instance, proposal, history):
    _need(type(history) is list and len(history) == 0, 'analytic method has no oracle batches')
    n, index, salt, base, p, c = _family(instance)
    a, b, T, x, M, low, high, m = _scalars(p)
    k = int(x)
    hard, hard_jd, h = _curve(p, c['hard_curve'])
    alternative, alt_jd, alt_end_rate = _curve(p, c['second_curve'])
    A, B = c['hard_curve']['A'], c['hard_curve']['B']
    drift_factor_min = A-2*B*b
    _need(h*T == x and drift_factor_min >= 0 and hard_jd == b*x, 'all-policy hard-curve comparison')
    _need(hard['pD'] != alternative['pD'] and hard['pu'] != alternative['pu'], 'distinct benchmark choices')
    threshold = m/n
    # For normalized lambda=(2 sqrt(v)-p)_+, v in [32,33], the peak
    # is interior, demand is positive at 10, and the choke is below 12.
    _need(a*a < 32 <= threshold < 33 < b*b and b*b < 4*32 and 4*33 < 12**2,
          'class-separating peak construction')
    _need(low <= n <= high and n*(12-a) <= M, 'class-separating slope and demand bound')
    mass = _mass_payload(k)
    lo, hi = mass['interval']
    inner_lo, inner_hi, radius = _independent_mass(k)
    _need(0 < Fraction(lo) <= inner_lo <= inner_hi <= Fraction(hi) < 1, 'independent probability enclosure')
    jd_floor = m*min(T, x/M)
    _need(0 < jd_floor <= min(hard_jd, alt_jd), 'uniform positive denominator')
    comparison = [_edge(b*x*(1-inner_hi), False), _edge(b*x*(1-inner_lo), True)]
    revenue_ceiling = _edge(b*x*(1-Fraction(lo)), True)
    _need(comparison[1] <= revenue_ceiling, 'hard-curve revenue cap direction')
    off = shutoff_action(p, 0, [], [])
    policy = {'rule': 'shutoff_policy at all times', 'action': off, 'sales': 0,
              'expected_revenue_all_curves': 0.0, 'worst_case_regret': 1.0}
    paper = _paper(p, n, hi)
    evidence = {'lower_bound_curve': c['hard_curve'], 'hard_benchmark': hard,
                'alternative_curve': c['second_curve'], 'alternative_benchmark': alternative,
                'benchmark_lower_all_curves': _edge(jd_floor, False),
                'hard_curve_all_policy_revenue_upper': revenue_ceiling, 'modal_mass': mass,
                'upper_bound_policy': policy, 'paper_algorithm_1': paper}
    expected = {'status': 'verified', 'claim': 'certified_bounds', 'objective_sense': 'minimize',
                'bound_scope': 'original_model', 'value': None, 'lower_bound': lo, 'upper_bound': 1.0,
                'evidence': evidence}
    _same(proposal, expected, 'proposal')
    tolerance = _edge(Fraction(hi)-Fraction(lo), True)
    proof = ('On the hard curve, hT=k and the deterministic feasible path at b earns bk. '
             'For d=b Pr(Pois(hu)>=j), the ordinary-action drift gap is (b-p)(A-B(b+p)+Bd)>=0. '
             'The off-action gap is h(b-d)>=0. The bounded comparison function has zero value at time expiry and zero stock. '
             'Compensation up to depletion therefore bounds all admissible policy revenues by b E[min(k,Pois(k))]. '
             'For modal-relative weights w_j at k-j, j w_j=k(w_j-w_(j+1)), w_1=1 and w_(k+1)=0. '
             'The expected missing inventory is exactly k times the modal probability. This one class member bounds the infimum from below. '
             'Constant shutoff gives a constant price path, zero clock and zero payment on every curve. '
             'A peak price operated for min(T,x/M) proves the denominator positive. Hence 1 is the regret of this admissible policy and bounds the infimum from above.')
    measurements = {
        'scale': {'economic_market_size': n, 'size': instance['size'], 'ordinal': index+1, 'unit_inventory': k,
                  'products': 1, 'operational_clocks': 1, 'test_prices': paper['kappa'],
                  'certificate_steps': 2*mass['radius'], 'independent_side_steps': 2*radius,
                  'structural_dimension': 'Continuous time, continuum of ordinary actions, function-valued demand and history-dependent policies at every tier.'},
        'base_data': {'normalized_inputs': base, 'seed_residue_mod_256': salt, 'actual_M': float(M),
                      'actual_slope_bounds': [float(low), float(high)], 'actual_peak_floor': float(m),
                      'inverse_lipschitz_multiplier': float(1/low), 'poisson_process': p['poisson_process'],
                      'source_data': 'Section 6.3 supplies T=1, [5,10], the market sizes, M=19 in normalized units and a positive-part linear example. Equation (11) scales stock and rates together.',
                      'experimental_data': 'The selected witnesses, modified class constants and stock variants define this deterministic family. The exact external seed is absent.'},
        'witness': {'hard_curve': c['hard_curve'], 'hard_benchmark': hard, 'second_curve': c['second_curve'],
                    'second_benchmark': alternative, 'shutoff_action': off, 'shutoff_clock_at_T': 0,
                    'maximum_sales_of_shutoff_policy': 0, 'terminal_salvage': 0,
                    'tail_check': 'Both positive-part demands and revenues vanish at every price at or above the recorded choke.'},
        'nondegeneracy': {'benchmark_price_gap': abs(hard['pD']-alternative['pD']),
                          'ordinary_upper_price_rates': [float(h), float(alt_end_rate)],
                          'normalized_peak_threshold_step': 1/16777216, 'normalized_threshold': float(threshold),
                          'separating_curves': 'At any v between distinct normalized floors in [32,33), (2 sqrt(v)-p)_+ has peak v, admissible unit slope on [5,10] and choke below 12. It separates the two peak conditions.',
                          'count_dependent_offers': [item['next_offer']['index'] for item in paper['examples']]},
        'model_scope': {'primary': 'Equation (8), all admissible policies and the entire nonparametric class. The two witness curves only certify membership and conditional calculations.',
                        'feasibility': 'Constant shutoff uses no observations and is right-continuous with left limits. Its zero demand is class-wide.',
                        'supplementary': 'Algorithm 1 charges the outstanding quote and then updates. At the final sale the strict-past quote and the right-continuous post-sale quote can differ. Its smaller upper bounds are conditional on this transaction convention.',
                        'remaining_open': 'The two minimax endpoints do not match. Neither an optimal seller nor a worst demand curve for Algorithm 1 is identified.',
                        'native_calls': 0, 'statistical_replications': 0},
        'numeric_check': {'independent_modal_interval': [_edge(inner_lo, False), _edge(inner_hi, True)],
                          'submitted_modal_interval': [lo, hi], 'modal_endpoint_error_at_most': tolerance,
                          'comparison_revenue_interval': comparison, 'hard_revenue_upper': revenue_ceiling,
                          'hard_drift_factor_minimum': float(drift_factor_min), 'hard_clearing_residual': float(h*T-x),
                          'benchmark_floor': _edge(jd_floor, False), 'supplementary_clock_floor': paper['clock_floor_if_no_stockout'],
                          'supplementary_revenue_floor': paper['uniform_revenue_lower'],
                          'supplementary_uniform_regret_upper': paper['uniform_regret_upper_transaction_convention'],
                          'moment_argument': 'On survival the full clock is at least mu. On depletion k units sold. Thus sales dominate min(k,N(mu)). Cauchy-Schwarz with E[Y^2]=mu^2+mu gives expected sales at least k mu/(k+mu+1).'},
        'proof': proof}
    return dict(expected, passed=True, issues=[], feasible=True, lower_proved=True, upper_proved=True,
                objective_tolerance=tolerance, measurements=measurements, proof=proof)


def verify(instance, proposal, history):
    try:
        return _verify(instance, proposal, history)
    except (KeyError, IndexError, TypeError, ValueError, ArithmeticError, StopIteration) as exc:
        return {'passed': False, 'issues': [str(exc) or 'invalid certificate representation']}


def _changed(obj, path, value):
    if not path:
        return value
    first = path[0]
    copy = list(obj) if type(obj) is list else dict(obj)
    copy[first] = _changed(obj[first], path[1:], value)
    return copy


def _direct_import_faults(source):
    # This narrow comparison handles direct one-line imports in the two
    # supplied programs. The host remains responsible for its source gate.
    _need(type(source) is str and 0 < len(source) <= 250000, 'source-text format')
    faults = []
    for raw in source.splitlines():
        line = raw.strip()
        words = line.split()
        if not words or words[0] not in ('import', 'from'):
            continue
        if line in ('from fractions import Fraction', 'from math import isqrt', 'from math import isqrt, nextafter, inf'):
            continue
        faults.append('dependency re' if line == 'import re' else 'other direct dependency')
    return faults


def dependency_regression(corrected_source, rejected_source):
    try:
        corrected = _direct_import_faults(corrected_source)
        rejected = _direct_import_faults(rejected_source)
        for source in (corrected_source, rejected_source):
            _need('def make_instance(' in source and 'def advance(' in source, 'expected full algorithm source text')
        injected = _direct_import_faults('import re\n'+corrected_source)
        checks = {'corrected_direct_imports': corrected == [], 'rejected_import_identified': rejected == ['dependency re'],
                  'injected_import_identified': injected == ['dependency re']}
        return {'passed': all(checks.values()), 'checks': checks}
    except (ValueError, TypeError) as exc:
        return {'passed': False, 'issues': [str(exc)]}


def negative_checks(instance, proposal, history):
    baseline = verify(instance, proposal, history)
    if not baseline['passed']:
        return {'passed': False, 'issues': ['negative tests require a valid baseline']+baseline['issues']}
    e = proposal['evidence']
    mass = e['modal_mass']
    paper = e['paper_algorithm_1']
    c = instance['construction']
    tier, index = _ordinal(instance['instance_id'])
    wrong_id = ('small', 'medium', 'large')[tier] + '_' + str((index+1) % 65536 + 1)
    checks = {}
    instance_cases = [
        ('ID syntax', ('instance_id',), 'small_garbage_1'), ('ID overflow', ('instance_id',), 'small_65537'),
        ('negative ID', ('instance_id',), -1), ('ordinal relabel', ('instance_id',), wrong_id),
        ('scale mismatch', ('scale',), (1000, 10000, 100)[tier]), ('tier mismatch', ('size',), ('medium', 'large', 'small')[tier]),
        ('base variant', ('construction', 'base_data', 'variant'), c['base_data']['variant'] ^ 1),
        ('normalized floor', ('construction', 'base_data', 'normalized_peak_floor'), 31),
        ('changed horizon', ('parameters', 'selling_horizon'), 2), ('changed price', ('parameters', 'price_lower'), 4),
        ('operational clock', ('parameters', 'poisson_process', 'rate'), 2),
        ('Boolean clock', ('parameters', 'poisson_process', 'rate'), True),
        ('premature shutoff', ('parameters', 'shutoff_price'), {'kind': 'finite', 'value': 11}),
        ('tagged infinity', ('parameters', 'shutoff_price'), {'kind': 'positive_infinity', 'value': 20}),
        ('slope magnitude', ('parameters', 'demand_slope_upper'), instance['parameters']['demand_slope_upper']+1),
        ('hard curve clearing', ('construction', 'hard_curve', 'A'), c['hard_curve']['A']-1),
        ('second curve slope', ('construction', 'second_curve', 'B'), c['second_curve']['B']+1),
        ('terminal salvage', ('construction', 'terminal_salvage'), 1)]
    proposal_cases = [
        ('attained objective', ('value',), proposal['lower_bound']), ('global optimum claim', ('claim',), 'global_optimum'),
        ('wrong sense', ('objective_sense',), 'maximize'), ('grid claim', ('bound_scope',), 'other_search_grid'),
        ('inflated lower bound', ('lower_bound',), 0.5),
        ('transaction bound promoted', ('upper_bound',), paper['uniform_regret_upper_transaction_convention']),
        ('conditional objective perturbation', ('evidence', 'alternative_benchmark', 'benchmark_revenue'), e['alternative_benchmark']['benchmark_revenue']+1),
        ('conditional path', ('evidence', 'hard_benchmark', 'pD'), 5),
        ('conditional duration', ('evidence', 'hard_benchmark', 'ordinary_duration'), 0.5),
        ('inverse multiplier', ('evidence', 'alternative_benchmark', 'inverse_lipschitz_limit'), 0),
        ('wrong mass index', ('evidence', 'modal_mass', 'index'), mass['index']-1),
        ('tail certificate', ('evidence', 'modal_mass', 'tail_upper', 1), mass['tail_upper'][1]+1),
        ('normalization certificate', ('evidence', 'modal_mass', 'full_upper'), mass['full_upper']+1),
        ('incorrect modal endpoints', ('evidence', 'modal_mass', 'interval'), [0.5, 0.6]),
        ('hard comparison value', ('evidence', 'hard_curve_all_policy_revenue_upper'), e['hard_curve_all_policy_revenue_upper']-1),
        ('shutoff payment', ('evidence', 'upper_bound_policy', 'expected_revenue_all_curves'), 1),
        ('missing test grid', ('evidence', 'paper_algorithm_1', 'grid'), []),
        ('wrong observation action', ('evidence', 'paper_algorithm_1', 'examples', 1, 'next_offer', 'index'), 0),
        ('depletion action', ('evidence', 'paper_algorithm_1', 'on_depletion'), {'kind': 'ordinary'}),
        ('supplementary revenue perturbation', ('evidence', 'paper_algorithm_1', 'uniform_revenue_lower'), paper['uniform_revenue_lower']+1),
        ('supplementary regret perturbation', ('evidence', 'paper_algorithm_1', 'uniform_regret_upper_transaction_convention'), 0),
        ('invented replications', ('evidence', 'paper_algorithm_1', 'replications'), 1000)]
    for label, path, value in instance_cases:
        checks[label] = not verify(_changed(instance, path, value), proposal, history)['passed']
    for label, path, value in proposal_cases:
        checks[label] = not verify(instance, _changed(proposal, path, value), history)['passed']
    checks['spurious oracle batch'] = not verify(instance, proposal, [{}])['passed']
    checks['documented aliases'] = (_ordinal('S-00002') == _ordinal('small_00002') == (0, 1)
                                    and _ordinal(3) == (2, 0) and _ordinal('M_65536') == (1, 65535))
    checks['historical dependency diagnostic'] = _direct_import_faults('from fractions import Fraction\nfrom math import isqrt\nimport re') == ['dependency re']
    return {'passed': all(checks.values()), 'checks': checks}
