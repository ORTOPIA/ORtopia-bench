import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb
from pathlib import Path


TIERS = {'small': (1, 2, 3), 'medium': (2, 3, 4), 'large': (3, 4, 3)}
CASES = {f'{tier}_{i:02d}': (tier, i) for tier, (_, _, count) in TIERS.items() for i in range(1, count + 1)}
MODEL = 'fc5564a5548fa3c1990cdb7f5b1b50b2d3b9319afa6c9c29443075394ab89802'
COORD = 's = alpha * b_current[first_active_index_zero_based]'
INTERP = 'Uniform cubic Hermite. Rows are indexed by sale count n, columns by increasing knot. Each entry divided by integer_scale gives [P_n, dP_n/ds]. The depletion polynomial is identically zero.'
RULE = "For 1 <= x <= initial_inventory and s_start <= s < s_end, put n=initial_inventory-x and use the certificate value_polynomials. Charge r*max(0,1-P_(n+1)(s)+P_n(s)-s*P_n'(s)/(initial_active_shape+n)). Use the default positive-inventory price elsewhere."
UNITS = 'Bound strings are outward-rounded decimals. Fractions are [numerator, denominator]. Polynomial values and residuals use revenue units of r and time units of 1/alpha.'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def keys(obj, names):
    need(type(obj) is dict and set(obj) == set(names.split()), 'expected fields ' + names)


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON field ' + key)
        result[key] = value
    return result


def reject(token):
    raise ValueError('invalid numeric token ' + token)


def read(path):
    with path.open('r', encoding='utf-8') as stream:
        return json.load(stream, parse_float=Q, parse_constant=reject, object_pairs_hook=unique)


def number(value):
    need(type(value) in (int, Q), 'expected a finite JSON number')
    return Q(value)


def integer(value):
    need(type(value) is int, 'expected a JSON integer')
    return value


def vector(doc, key, size):
    v = doc[key]
    need(type(v) is list and len(v) == size, 'wrong vector dimension for ' + key)
    return [number(x) for x in v]


def ratio(v):
    need(type(v) is list and len(v) == 2, 'expected a fraction pair')
    n, d = map(integer, v)
    need(d > 0, 'fraction denominator must be positive')
    return Q(n, d)


def bound(v):
    need(type(v) is str and v and all(c in '-.0123456789' for c in v), 'expected a finite decimal bound string')
    return Q(Decimal(v))


def show(v, upper=False):
    scale = 10**18
    n = -((-v * scale) // 1) if upper else (v * scale) // 1
    whole, part = divmod(abs(n), scale)
    return ('-' if n < 0 else '') + f'{whole}.{part:018d}'


def le(left, right, claim):
    need(left <= right, claim + ' failed the exact rational comparison')


def box(x, op):
    x = Q(x)
    if op == 'exp' and x == 0:
        return Q(1), Q(1)
    if op == 'exp' and x <= -128:
        return Q(0), Q(1, 2**128)
    if op == 'ln':
        need(x > 0, 'logarithm needs a positive argument')
        if x == 1:
            return Q(0), Q(0)
    with localcontext() as ctx:
        ctx.prec = 76
        rounded = Decimal(x.numerator) / Decimal(x.denominator)
        low, high = rounded.next_minus(), rounded.next_plus()
        if op == 'exp':
            low, high = low.exp(), high.exp()
        else:
            low, high = low.ln(), high.ln()
        return Q(low.next_minus()), Q(high.next_plus())


def check_generated(doc, case_id, x, k, alpha, r, a, b, w, first, checks):
    if case_id not in CASES:
        return
    tier, index = CASES[case_id]
    inv, order, count = TIERS[tier]
    meta = doc['metadata']
    metric = (x + 1) * (1 + 3*k)
    stock=meta.get('policy_coordinates')=='independent quote for each remaining physical stock'
    if stock:
        if tier == 'medium':
            need(meta.get('pricing_subproblem') == 'two_price_discounted_occupancy_v1' and 10000 <= x < 1000000,
                 'invalid medium stock family dimensions or encoding')
            inv, order = x, TIERS['large'][1]
        else:
            need(tier=='large','unexpected stock family tier')
            inv=1000000+101*(index-1)
    need((x, k) == (inv, order) and meta['tier'] == tier, 'generated tier dimensions or label mismatch')
    need(integer(meta['input_bookkeeping_metric']) == metric, 'incorrect input bookkeeping metric')
    need(meta['mathematical_model_sha256'] == MODEL, 'incorrect model reference')
    generated_discount=alpha/(2**18) if stock else alpha
    need(generated_discount in (Q(1, 4), Q(1, 2), 1, 2) and r in (Q(1, 2), 1, 2, 4), 'generated discount or reservation mean outside its domain')
    if index == 1:
        shapes, starts = (3, 4, 6), (Q(1, 2), 1)
    elif index == 2:
        shapes, starts = (Q(1, 2), Q(3, 4), 1), (2, 4)
    else:
        shapes, starts = (Q(3, 4), Q(3, 2), 2, 3), (Q(1, 2), 1, 2, 4)
    if stock:
        shapes,starts=(2**76,),(2**(56-index),)
    need(a[first] in shapes and alpha*b[first] in starts, 'active shape or normalized rate outside case domain')
    pos = [v for v in w if v > 0]
    need(len(pos) == k - int(index % 2 == 0), 'wrong number of active components for case')
    need(all(v.numerator == 1 and (v.denominator & (v.denominator - 1)) == 0 for v in pos), 'weights inconsistent with dyadic splitting')
    for ai, bi, wi in zip(a, b, w):
        expected = (a[first], b[first]) if wi else (a[first] + 1, 2*b[first])
        need((ai, bi) == expected, 'component parameters inconsistent with generator')
    checks.append({'check': 'generated tier and parameter domains', 'tier': tier, 'index': index, 'declared_cases_in_tier': count, 'inventory_layers': x + 1, 'displayed_coordinates_per_layer': 1 + 3*k, 'metric': metric, 'active_components': len(pos), 'alpha_times_active_rate': str(alpha*b[first])})


def check_derived(doc, generated, k, a, b, w, mean, variance, r):
    d = doc.get('derived', {})
    need(type(d) is dict, 'invalid derived descriptor')
    required = {'arrival_rate_law', 'mu_0', 'lambda_variance', 'reservation_functions'}
    if generated:
        need(required <= d.keys(), 'generated instance is missing derived data')
    if 'arrival_rate_law' in d:
        law = d['arrival_rate_law']
        keys(law, 'family a_0 b_0 w_0')
        need(law['family'] == 'gamma_mixture_rate', 'incorrect latent-rate law')
        for key, original in [('a_0', a), ('b_0', b), ('w_0', w)]:
            need(vector(law, key, k) == original, 'derived Gamma array differs from ' + key)
    if 'reservation_functions' in d:
        f = d['reservation_functions']
        keys(f, 'family r')
        need(f['family'] == 'exponential' and number(f['r']) == r, 'derived reservation law mismatch')
    for field, exact in [('mu_0', mean), ('lambda_variance', variance)]:
        if field in d:
            tolerance = Q(0) if generated else max(Q(1), abs(exact)) / 10**12
            le(abs(number(d[field]) - exact), tolerance, field)


def posterior_first_event(a, b, w, exposure):
    """Update on silence and then on one observed sale, in rate units."""
    import math
    active = [j for j, weight in enumerate(w) if weight]
    logp = {j: math.log(float(w[j])) - float(a[j])*math.log1p(float(exposure/b[j]))
            for j in active}
    offset = max(logp.values())
    masses = [math.exp(logp[j]-offset) if j in logp else 0.0 for j in range(len(w))]
    total = math.fsum(masses)
    silent = [t/total for t in masses]
    jump = [t*float(ai/(bi+exposure)) for t, ai, bi in zip(silent, a, b)]
    mean = math.fsum(jump)
    return silent, [t/mean for t in jump]


def stock_value(blocks, a, b, w, alpha, r):
    """Integrate over ONE latent rate for the entire sales process."""
    import math
    controls = [(n, p, math.exp(-max(p, 0.0)/r)) for n, p in blocks]
    cap = math.fsum(n*abs(p) for n,p in blocks)
    need(math.isfinite(cap), 'nonfinite revenue scale')

    def conditional(rate):
        # For n sales at p, E[exp(-alpha T_j)|lambda] = q**j.
        # q/(1-q) = intensity/alpha. expm1 avoids subtracting near-equal values.
        discount = 1.0
        terms = []
        for n, p, accept in controls:
            ratio = (rate/alpha)*accept
            if ratio == 0.0:
                break
            exponent = -n*math.log1p(1.0/ratio)
            terms.append(discount*p*(ratio*(-math.expm1(exponent))))
            discount *= math.exp(exponent)
        return math.fsum(terms)

    def component(shape, rate):
        if shape >= 2**74:
            # For log intensity y the derivative of each cumulative discount
            # factor has magnitude <= s exp(-s) <= 1, s=sum_j (1-q_j).
            # On |lambda/E(lambda)-1|<=1/2 the log displacement is at most
            # 2*|lambda/E(lambda)-1|. Else Chebyshev bounds mass by 4/shape.
            # Hence the absolute integration error <= cap*(2/sqrt(shape)+4/shape).
            return conditional(shape/rate), cap*(2/math.sqrt(shape)+4/shape)
        if not 2 <= shape <= 17:
            raise NotImplementedError('Numerical policy value outside supported Gamma shapes')
        # y=log(b*lambda), density exp(a*y-exp(y)-lgamma(a)).
        # Both omitted tails have combined probability < 1e-23 for 2<=a<=17.
        norm = math.lgamma(shape)
        def quadrature(steps):
            def term(i):
                y = i/steps
                u = math.exp(y)
                return math.exp(shape*y-u-norm)*conditional(u/rate)
            return math.fsum(term(i) for i in range(-30*steps, 6*steps+1))/steps
        coarse = quadrature(32)
        for steps in (64, 128, 256):
            fine = quadrature(steps)
            error = abs(fine-coarse)
            if error <= 1e-10*max(1.0, abs(fine)):
                return fine, error + cap*1e-23
            coarse = fine
        raise ArithmeticError('Gamma quadrature did not converge')

    components = {}
    for ai,bi,wi in zip(a,b,w):
        if wi:
            components[ai,bi] = components.get((ai,bi), Q(0))+wi
    values = []
    errors = []
    for (ai,bi), weight in components.items():
        value, error = component(float(ai), float(bi))
        values.append(float(weight)*value)
        errors.append(float(weight)*error)
    return math.fsum(values), math.fsum(errors)


def verify_blocks(doc, solution, x, alpha, r, a, b, w, checks, limits):
    """A finite inventory partition specifies a policy on the whole posterior state space."""
    import math
    keys(solution, 'instance_id status actions certificates')
    need(solution['status'] in ('feasible', 'candidate'), 'Expected a policy without an optimality claim')
    need(solution['certificates'] == {}, 'The stock policy takes no certificate or claimed score')
    actions = solution['actions']
    keys(actions, 'type blocks at_zero_inventory')
    need(actions['at_zero_inventory'] == '+infinity', 'The stockout quote must be +infinity')
    blocks = actions['blocks']
    need(type(blocks) is list and 0 < len(blocks) <= x, 'Missing stock blocks')
    prices = []
    for block in blocks:
        keys(block, 'units price')
        n, price = integer(block['units']), float(number(block['price']))
        need(n > 0 and math.isfinite(price), 'Expected positive unit count and a finite price')
        prices.append((n,price))
    need(sum(n for n,price in prices) == x, 'Stock blocks must cover exactly the initial inventory')
    checks.append(dict(check='measurable stock feedback, in sale order, with zero-stock stopping',
                       units=x, blocks=len(blocks), above_initial_inventory='r'))
    # The feedback has no dependence on calendar time, future demand or the
    # latent rate. The conditional expectation below integrates out the full
    # history. This first-event update is a diagnostic, not a sampled test.
    u = min(bi/ai for ai,bi,wi in zip(a,b,w) if wi)
    silent, sale = posterior_first_event(a,b,w,u)
    checks.append(dict(check='Bayes update after no sale and after one sale',
                       exposure=str(u), no_sale_weights=silent, sale_weights=sale))
    result = dict(feasibility_passed=True, optimality_passed=None,
                  objective_sense='max', policy_type=actions['type'])
    try:
        value, estimate = stock_value(prices, a,b,w,float(alpha),float(r))
        if not math.isfinite(value):
            raise ArithmeticError('Unrepresentable objective')
    except (NotImplementedError, ArithmeticError) as exc:
        limits.append('Feasibility verified; objective unavailable: '+str(exc))
        result['objective_verified'] = False
    else:
        result.update(value=value, objective_verified=True, integration_error_estimate=estimate,
                      objective_method='numerical expected discounted revenue under the full Gamma mixture')
        limits.append('Numerical policy value; no global optimality certificate.')
    return result


def multiply(p, q):
    result = [Q(0)] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        for j, u in enumerate(q):
            result[i+j] += v*u
    return result


def bernstein(power, degree):
    # t**j has degree-D Bernstein coefficient C(i,j)/C(D,j) at index i.
    return [sum(power[j] * Q(comb(i, j), comb(degree, j)) for j in range(min(i+1, len(power)))) for i in range(degree+1)]


def hermite(left_knot, right_knot, h):
    v, dv = left_knot
    w, dw = right_knot
    change = w - v
    return [v, h*dv, 3*change - h*(2*dv + dw), -2*change + h*(dv + dw)]


def advantage(p, after, left, h, shape):
    # In t=(s-left)/h, compute after-P + (left+h*t)*P_t/(h*shape).
    derivative = [i*p[i]/h for i in range(1, 4)]
    direction = multiply([left, h], derivative)
    return [v - u + d/shape for v, u, d in zip(after, p, direction)]


def cell_residual(p, d, left, h, shape):
    controls = bernstein(d, 3)
    low, high = min(controls), max(controls)
    if low >= 1 or high > 1:
        # g(d)=d above 1. Below 1, convexity and g''<=1 bound the tangent error.
        degree = 4
        factors = bernstein(d, degree)
        exp_lo = exp_hi = Q(1)
        err_lo = Q(0)
        err_hi = max(Q(0), 1-low)**2 / 2
    else:
        degree = 6
        center, radius = (low + high)/2, (high - low)/2
        delta = d.copy()
        delta[0] -= center
        quadratic = [v/2 for v in multiply(delta, delta)]
        quadratic[0] += 1
        for i, v in enumerate(delta):
            quadratic[i] += v
        factors = bernstein(quadratic, degree)
        exp_lo, exp_hi = box(center - 1, 'exp')
        err_lo, err_hi = -radius**3/6, radius**3/6
    cost = bernstein(multiply([left, h], p), degree)
    lowers, uppers = [], []
    for i, (f, c) in enumerate(zip(factors, cost)):
        lo, hi = sorted((f*exp_lo, f*exp_hi))
        s_control = left + h*Q(i, degree)
        # For positive denominator coefficients the quotient is a convex combination
        # of coefficient ratios, with weights proportional to s_control times the basis.
        lowers.append((shape*(lo + err_lo) - c) / s_control)
        uppers.append((shape*(hi + err_hi) - c) / s_control)
    return min(lowers), max(uppers), low, high


def certify_fit(fit, x, shape, start, inv_e_hi, checks):
    keys(fit, 'coordinate s_start_fraction s_end_fraction cells_per_unit_s integer_scale interpolation knot_data residual_lower residual_upper boundary_discount_upper discounted_boundary_loss_upper discounted_boundary_gain_upper greedy_return_lower_in_price_units global_value_upper_in_price_units')
    end = start + 20
    need(fit['coordinate'] == COORD and fit['interpolation'] == INTERP, 'unrecognized polynomial coordinates or interpolation')
    need(ratio(fit['s_start_fraction']) == start and ratio(fit['s_end_fraction']) == end, 'exposure endpoints do not cover the stated span')
    rate = integer(fit['cells_per_unit_s'])
    scale = integer(fit['integer_scale'])
    need(rate in (16, 32, 64, 128) and scale == 10**14, 'unrecognized frozen knot encoding')
    cells, h = 20*rate, Q(1, rate)
    raw = fit['knot_data']
    need(cells*x <= 16000 and type(raw) is list and len(raw) == x, 'wrong number of inventory rows or oversized frozen mesh')
    table = []
    for row in raw:
        need(type(row) is list and len(row) == cells+1, 'missing or excess knots on an inventory layer')
        normalized = []
        for entry in row:
            need(type(entry) is list and len(entry) == 2, 'invalid Hermite knot')
            normalized.append(tuple(Q(integer(v), scale) for v in entry))
        table.append(normalized)
    residual_lo = residual_hi = max_price_units = Q(0)
    initial_advantage = None
    for k in range(cells):
        left = start + k*h
        after = [Q(0)] * 4
        for n in reversed(range(x)):
            row = table[n]
            p = hermite(row[k], row[k+1], h)
            d = advantage(p, after, left, h, shape+n)
            lo, hi, d_min, _ = cell_residual(p, d, left, h, shape+n)
            residual_lo, residual_hi = min(residual_lo, lo), max(residual_hi, hi)
            max_price_units = max(max_price_units, 1-d_min)
            if k == 0 and n == 0:
                initial_advantage = d[0]
            after = p
    le(bound(fit['residual_lower']), residual_lo, 'whole-cell residual lower bound')
    le(residual_hi, bound(fit['residual_upper']), 'whole-cell residual upper bound')
    discount = box(Q(-20), 'exp')[1]
    loss = gain = Q(0)
    for n, row in enumerate(table):
        endpoint = row[-1][0]
        loss = max(loss, endpoint)
        gain = max(gain, (shape+n)*inv_e_hi/end - endpoint)
    le(discount, bound(fit['boundary_discount_upper']), 'earliest possible boundary discount')
    le(discount*loss, bound(fit['discounted_boundary_loss_upper']), 'discounted boundary loss')
    le(discount*gain, bound(fit['discounted_boundary_gain_upper']), 'discounted boundary gain')
    # Stopping at exposure end or depletion: depletion has zero value. Discounted
    # residual integrates for at most one normalized time unit in discounted mass.
    # Reaching end needs at least 20 normalized time units, since ds/dtheta <= 1.
    initial = table[0][0][0]
    greedy = initial + residual_lo - discount*loss
    upper = initial + residual_hi + discount*gain
    le(bound(fit['greedy_return_lower_in_price_units']), greedy, 'greedy policy continuation value')
    le(upper, bound(fit['global_value_upper_in_price_units']), 'Bellman global upper value')
    checks.append({'check': 'whole-cell Bellman inequalities and infinite-horizon continuation', 'inventory_rows': x, 'cells_per_row': cells, 'layer_cells_verified': x*cells, 'knots_per_row': cells+1, 'residual_lower': show(residual_lo), 'residual_upper': show(residual_hi, True), 'interior_selector_price_over_r_upper': show(max_price_units, True), 'boundary_discount_upper': show(discount, True), 'discounted_loss_upper': show(discount*loss, True), 'discounted_gain_upper': show(discount*gain, True), 'greedy_value_over_r_lower': show(greedy), 'optimal_value_over_r_upper': show(upper, True)})
    return greedy, upper, max(Q(0), 1-initial_advantage)


def check_stock(solution, x, alpha, r, shape, rate, checks, limits):
    from publication_check import POLICY_NAME, PRICE_SCALE, decode_stock, stock_bounds
    need(solution['status']=='certified_global_value_and_policy_gap','expected positive-inventory control')
    actions,cert = solution['actions'],solution['certificates']
    keys(actions,'type encoding price_ticks price_scale initial_inventory initial_price_fraction at_zero_inventory above_initial_inventory')
    keys(cert,'objective_lower_bound objective_upper_bound policy_absolute_optimality_gap_upper relative_gap_target reported_relative_gap_target_met optimal_initial_price_interval'+(' bound_profile' if 'bound_profile' in cert else ''))
    need(actions['type']==POLICY_NAME and actions['at_zero_inventory']=='+infinity' and actions['above_initial_inventory']=='r','stock rule incomplete')
    need(integer(actions['initial_inventory'])==x,'inventory mismatch')
    ticks=decode_stock(actions,x)
    initial=r*int(ticks[-1])/PRICE_SCALE
    need(ratio(actions['initial_price_fraction'])==initial,'initial quote differs from price table')
    calc_lo,calc_hi=stock_bounds(ticks,alpha,r,shape,rate,profile=cert.get('bound_profile'))
    lo,hi,gap=map(bound,(cert['objective_lower_bound'],cert['objective_upper_bound'],cert['policy_absolute_optimality_gap_upper']))
    need(0<lo<=calc_lo<=calc_hi<=hi and hi-lo==gap,'submitted Bayesian value or gap is unsupported')
    need(bound(cert['relative_gap_target'])==Q(1,100000) and cert['reported_relative_gap_target_met'] is (gap*100000<=lo),'inconsistent relative gap')
    need(cert['reported_relative_gap_target_met'],'stock feasible-policy certificate did not meet the public accuracy target')
    interval=cert['optimal_initial_price_interval']
    m=shape/(alpha*rate)
    need(len(interval)==2 and bound(interval[0])<=r*max(1,box(m*r/calc_hi,'ln')[0]) and
         bound(interval[1])>=r*box(m*r/calc_lo,'ln')[1], 'initial optimal-price interval is unsupported')
    checks.append(dict(check='inventory feedback and first-sale recursion, full-prior global Bellman bound',
                      price_controls_checked=x,first_stock_price_ticks=int(ticks[0]),last_stock_price_ticks=int(ticks[-1]),
                      distinct_submitted_prices=len(set(ticks.tolist())),policy_value_lower=str(lo),
                      unrestricted_Bayesian_upper=str(hi),relative_gap_upper=str(gap/lo)))
    limits.append('Each positive-stock quote may be selected independently. The feasible policy ignores posterior observations except for stock. The value upper bound permits every admissible posterior-dependent price and integrates over its Gamma prior.')


def compatible(solution, x, alpha, r, a, b, w, first, checks, limits):
    need(solution['status'] == 'certified_global_value_and_policy_gap', 'compatible positive-inventory input needs a policy and enclosure')
    shape, rate = a[first], b[first]
    start = alpha*rate
    m = shape/start
    inv_e_hi = box(Q(-1), 'exp')[1]
    e_lo, e_hi = box(Q(1), 'exp')
    # At constant price r, a no-sale exposure equal to the prior rate doubles the
    # active rate. Its survival probability is the Gamma Laplace transform at b.
    log2_lo, log2_hi = box(Q(2), 'ln')
    survival_lo = box(-shape*log2_hi, 'exp')[0]
    survival_hi = box(-shape*log2_lo, 'exp')[1]
    means = [ai/(bi+rate) for ai, bi in zip(a, b)]
    post = sum(wi*mi for wi, mi in zip(w, means))
    jump = [wi*mi/post for wi, mi in zip(w, means)]
    after_mean = sum(v*(ai+1)/(bi+rate) for v, ai, bi in zip(jump, a, b))
    need(post == shape/(2*rate) and jump == w and after_mean == (shape+1)/(2*rate), 'no-sale and sale posterior identities failed')
    checks.append({'check': 'analytic first-sale timing and observable posterior transition', 'no_sale_exposure': str(rate), 'elapsed_alpha_t_interval_at_price_r': [show(start*e_lo), show(start*e_hi, True)], 'no_sale_probability_interval': [show(survival_lo), show(survival_hi, True)], 'conditional_pre_sale_mean': str(post), 'post_sale_mean': str(after_mean), 'inventory_after_sale': x-1, 'normalized_rate_on_both_sides_of_sale': str(2*start)})
    # X=lambda/alpha. Given X, the discounted jth sale at constant r contributes
    # h**j in units of r, where h=X/(e+X). Cauchy-Schwarz gives a lower bound
    # on E[h], then Jensen supplies bounds on later sales without redrawing X.
    moment2 = sum(wi*ai*(ai+1)/(alpha*bi)**2 for ai, bi, wi in zip(a, b, w))
    first_payment = m*m/(e_hi*m + moment2)
    payments = min(3, x)
    constant = sum(first_payment**j for j in range(1, payments+1))
    static = m*inv_e_hi
    actions, cert = solution['actions'], solution['certificates']
    need(type(actions) is dict and type(cert) is dict, 'missing policy or certificates')
    greedy_type = actions['type'] == 'greedy_cubic_feedback'
    need(greedy_type or actions['type'] == 'constant_positive_inventory_price', 'unrecognized policy type')
    keys(actions, 'type at_zero_inventory initial_price_fraction r_fraction alpha_fraction initial_active_shape_fraction initial_inventory first_active_index_zero_based default_positive_inventory_price_fraction' + (' rule' if greedy_type else ''))
    has_fit = 'value_polynomials' in cert
    keys(cert, 'objective_lower_bound objective_upper_bound policy_absolute_optimality_gap_upper optimal_initial_price_interval relative_gap_target reported_relative_gap_target_met constant_r_policy_lower_bound static_global_upper_bound number_encoding' + (' value_polynomials' if has_fit else ''))
    need(cert['number_encoding'] == UNITS and actions['at_zero_inventory'] == '+infinity', 'incorrect units or stockout action')
    need(integer(actions['initial_inventory']) == x and integer(actions['first_active_index_zero_based']) == first, 'wrong policy state coordinates')
    for field, expected in [('r_fraction', r), ('alpha_fraction', alpha), ('default_positive_inventory_price_fraction', r), ('initial_active_shape_fraction', shape)]:
        need(ratio(actions[field]) == expected, 'incorrect ' + field)
    le(bound(cert['constant_r_policy_lower_bound']), r*constant, 'constant-price certificate')
    le(r*static, bound(cert['static_global_upper_bound']), 'static global certificate')
    checks.append({'check': 'constant-price sale-time bound and global revenue cap', 'discounted_sale_terms_used': payments, 'E_lambda_over_alpha': str(m), 'E_squared_normalized_rate': str(moment2), 'constant_policy_value_lower': show(r*constant), 'static_optimal_value_upper': show(r*static, True)})
    policy_lower, opt_lower, opt_upper, initial_price = constant, constant, static, r
    if greedy_type:
        need(has_fit and actions['rule'] == RULE, 'greedy policy lacks its specified feedback rule or knots')
    if has_fit:
        gl, gu, initial_selector = certify_fit(cert['value_polynomials'], x, shape, start, inv_e_hi, checks)
        opt_upper = min(opt_upper, gu)
        opt_lower = max(opt_lower, gl)
        if greedy_type:
            policy_lower, initial_price = max(Q(0), gl), r*initial_selector
    need(ratio(actions['initial_price_fraction']) == initial_price, 'exported initial action differs from the evaluated feedback')
    le(opt_lower, opt_upper, 'intersection of independent optimal-value bounds')
    lower = bound(cert['objective_lower_bound'])
    upper = bound(cert['objective_upper_bound'])
    gap = bound(cert['policy_absolute_optimality_gap_upper'])
    need(0 <= lower <= upper and gap == upper-lower, 'inconsistent reported endpoints or gap')
    le(lower, r*policy_lower, 'objective lower bound for the actual exported policy')
    le(r*opt_upper, upper, 'objective upper bound over all admissible policies')
    le(r*(opt_upper-policy_lower), gap, 'exported policy absolute optimality gap')
    # At a zero-price HJB maximizer, V >= m; V <= m/e rules this out. At an
    # interior maximizer the HJB and first-order condition give y=ln(m/V).
    price_lo = r*max(Q(1), box(m/opt_upper, 'ln')[0])
    price_hi = r*box(m/opt_lower, 'ln')[1]
    price_interval = cert['optimal_initial_price_interval']
    need(type(price_interval) is list and len(price_interval) == 2, 'invalid optimal price interval')
    le(bound(price_interval[0]), price_lo, 'HJB initial price lower endpoint')
    le(price_hi, bound(price_interval[1]), 'HJB initial price upper endpoint')
    target = bound(cert['relative_gap_target'])
    need(target == Q(1, 100000), 'different refinement target')
    met = lower > 0 and gap <= lower*target
    need(cert['reported_relative_gap_target_met'] is met, 'incorrect relative-gap target flag')
    checks.append({'check': 'actual feedback, optimal value, optimal initial HJB action and reported precision', 'exported_policy': actions['type'], 'initial_action_exact': str(initial_price), 'exported_policy_value_lower': show(r*policy_lower), 'optimal_value_lower': show(r*opt_lower), 'optimal_value_upper': show(r*opt_upper, True), 'policy_loss_upper': show(r*(opt_upper-policy_lower), True), 'hjb_price_interval': [show(price_lo), show(price_hi, True)], 'reported_gap': str(gap), 'relative_gap_target_met': met})
    limits.append('The result certifies a value enclosure and the exported policy gap for this effective single-Gamma law. The price interval refers to the pointwise HJB maximizer. The stochastic checks integrate over the latent rate and do not attest to a sampled trajectory.')


def check_residual(cert, alpha, r, shape, b0, end, slope, scale, polys, result):
    """R = W'/alpha - (shape+1)W/(alpha*b) - 1 - ln W, W=P(t)/scale."""
    keys(cert, 'objective policy_value_bounds optimal_value_bounds initial_optimal_price_bounds '
               'loss_upper_bound residual_upper_bound verification')
    need(shape.denominator == 1 and shape <= 10000, 'Unsupported shape for rational tail bound')
    tolerance = Q(Decimal(cert['residual_upper_bound']))
    def deriv(p):
        return [i*x for i,x in enumerate(p) if i] or [0]
    for i, p in enumerate(polys):
        if i:
            need(sum(p) == polys[i-1][0], 'Discontinuous residual value function')
        # D = slope*b = d-t. Bound dR/dt using the l1 norm of the
        # numerator after clearing the positive denominator alpha*S*D²*P.
        d = 1+slope*b0+i
        D, D2 = [d,-1], [d*d,-2*d,1]
        dp = deriv(p)
        num = [Q(0)]*(2*len(p)+3)
        for factor, terms in (
            (-slope, multiply(multiply(deriv(dp), D2), p)),
            (-(shape+1)*slope, multiply(multiply(dp, D), p)),
            (-(shape+1)*slope, multiply(p, p)),
            (-alpha*scale, multiply(dp, D2)),
        ):
            for j,v in enumerate(terms):
                num[j] += factor*v
        variation = sum(map(abs, num))/(alpha*scale*(d-1)**2*(p[0]-sum(map(abs, p[1:]))))
        at_zero = -slope*(dp[0]+(shape+1)*p[0]/d)/(alpha*scale)-1
        err = max(abs(at_zero-v) for v in box(Q(p[0], scale), 'ln')) + variation
        le(err, tolerance, 'polynomial HJB residual')
    # With V=r*shape*W/(alpha*b), the HJB expression for purchase probability q is
    # r*shape/b * [q*(1+ln(W/q)+R)-W]. The bracket is <= |R|, and equals W*R
    # for this policy. Integrate up to end; the terminal replacement is bounded
    # by the discounted Gamma survival probability times r*shape/(alpha*end).
    factor = r*shape/(alpha*b0)
    center = factor*Q(sum(polys[0]),scale)
    tail = box(-alpha*(end-b0), 'exp')[1]*Q(b0,end)**int(shape)*r*shape/(alpha*end)
    error = factor*tolerance+tail
    need(number(cert['objective']) == center and 0 < center-error <= center+error < factor,
         'Incorrect objective or inconclusive HJB range')
    def enclosed(label, low, high):
        span = cert[label]
        keys(span, 'lower upper')
        need(bound(span['lower']) <= low <= high <= bound(span['upper']), 'Unverified '+label)
    enclosed('policy_value_bounds', center-error, center+error)
    enclosed('optimal_value_bounds', center-error, center+error)
    le(2*error, Q(Decimal(cert['loss_upper_bound'])), 'policy loss upper bound')
    enclosed('initial_optimal_price_bounds', -r*box((center+error)/factor, 'ln')[1],
             -r*box((center-error)/factor, 'ln')[0])
    result.update(value=float(center), objective_verified=True, objective_sense='max',
                  policy_value_bounds=cert['policy_value_bounds'], loss_upper_bound=cert['loss_upper_bound'])


def check_polynomial(solution, alpha, r, shape, rate, checks, limits):
    """Certify a one-unit, exponential-demand feedback without assuming optimality."""
    import re

    a = solution['actions']
    keys(a, 'type state sold_out_price in_stock_price initial_price feedback coefficients')
    need(a['state'] == f'b = first posterior rate = {rate} + cumulative exposure while unsold'
         and a['in_stock_price'] == f'-{r}*ln(W(b))' and a['sold_out_price'] == '+Infinity',
         'Unknown belief coordinate or pricing rule')
    fmt = (r'For (\d+) <= b < (\d+) use i=floor\((\d+)\*\(b-(\d+)\)\), t=(\d+)\+i-(\d+)\*b\. '
           r'W=sum_j coefficients\[i\]\[j\]\*t\^j/10\^(\d+), j starts at 0\. Otherwise W=(\d+(?:\.\d+)?)\.')
    match = re.fullmatch(fmt, a['feedback'], re.ASCII)
    need(match, 'Unknown piecewise-polynomial feedback grammar')
    b0, end, slope, offset, intercept, width, places = map(int, match.groups()[:-1])
    rows = a['coefficients']
    need(b0 == offset == rate < end and slope == width > 0 and intercept == 1+slope*b0
         and 0 <= places <= 512 and 0 < Q(match[8]) <= 1 and type(rows) is list
         and len(rows) == (end-b0)*slope, 'Incomplete or inconsistent price intervals')
    scale = 10**places
    polys = []
    for row in rows:
        need(type(row) is list and 1 <= len(row) <= 128 and
             all(type(c) is str and re.fullmatch(r'-?[0-9]+', c) for c in row),
             'Expected signed integer coefficients')
        p = list(map(int, row))
        radius = sum(map(abs, p[1:]))
        need(p[0] > radius and p[0]+radius <= scale,
             'Polynomial enclosure does not prove probabilities in (0,1]')
        polys.append(p)
    w0 = Q(sum(polys[0]), scale)
    lo, hi = box(w0, 'ln')
    need(-r*hi <= number(a['initial_price']) <= -r*lo, 'Initial price disagrees with feedback')
    checks.append(dict(check='bounded nonanticipative feedback on every unsold belief and stockout',
                       polynomial_pieces=len(rows)))
    result = dict(feasibility_passed=True, objective_verified=False, optimality_passed=None)
    try:
        check_residual(solution['certificates'], alpha, r, shape, b0, end, slope, scale, polys, result)
    except (ValueError, TypeError, IndexError, KeyError, ArithmeticError) as exc:
        result.update(passed=False, reason=str(exc), category='certificate_error')
        limits.append('Admissibility verified separately from the submitted bounds.')
    return result


def verify_quotes(solution, stock, alpha, r, shape, rate, checks, limits):
    """Verify all submitted stock prices, enclosing Bayesian revenue by monotonicity."""
    from functools import lru_cache
    actions, cert = solution['actions'], solution['certificates']
    need(solution['status'] in ('feasible','candidate','optimal'), 'Unknown stock policy status')
    need(len(actions)==stock and stock>0, 'Expected one price per positive stock level')
    if type(actions[0]) is dict:
        by_stock = {}
        for row in actions:
            keys(row, 'x price')
            x = integer(row['x'])
            need(1<=x<=stock and x not in by_stock, 'Duplicate or invalid stock coordinate')
            by_stock[x] = number(row['price'])
        prices = [by_stock[x] for x in range(1,stock+1)]
    else:
        need(isinstance(cert,dict) and cert.get('policy') ==
             'actions[x-1] for x remaining units, independent of exposure; +infinity at x=0',
             'Specify positive-stock price order and the zero-stock convention')
        prices = actions
    need(all(type(p) in (int,Q) and 0<=p<=64*r for p in prices), 'Unsupported price for the exponential enclosure')
    checks.append(dict(check='measurable stationary price at every positive inventory, stopping at stockout',
                       prices_checked=stock, price_order='ascending remaining stock'))
    # Conditional on lambda, time to the next purchase has rate lambda*exp(-p/r).
    # For p>=0, W_x=(W_{x-1}+p)*a/(1+a), a=lambda*exp(-p/r)/alpha is
    # increasing in lambda, and total undiscounted receipts bound the tails.
    band = Q(1,2**24)
    tail = 1/(shape*band**2)
    need(tail<1, 'Prior too diffuse for this enclosure')
    norm = shape/(rate*alpha)
    low, high = norm*(1-band), norm*(1+band)
    S, grid = 10**36, 10000

    @lru_cache(maxsize=150000)
    def exp_grid(j):
        # j/grid is terminating. Round the correctly rounded decimal exponential
        # outwards once in each direction, then perform only integer arithmetic.
        with localcontext() as ctx:
            ctx.prec = 64
            e = (Decimal(-j)/grid).exp()
            x,y = Q(e.next_minus())*S,Q(e.next_plus())*S
        return x.numerator//x.denominator, -(-y.numerator//y.denominator)

    lo=hi=cap=0
    for p in prices:
        n,d = p.numerator,p.denominator
        # For t=p/r-j/grid in [0,1/grid), 1-t <= exp(-t) <= 1/(1+t).
        den=d*r.numerator
        j,rem=divmod(n*r.denominator*grid,den)
        denom=den*grid
        el,eh=exp_grid(j)
        el=el*(denom-rem)//denom
        eh=-(-eh*denom//(denom+rem))
        pl,ph=n*S//d,-(-n*S//d)
        a,b=low.numerator*el,high.numerator*eh
        lo=(lo+pl)*a//(low.denominator*S+a)
        hi=-(-(hi+ph)*b//(high.denominator*S+b))
        cap+=ph
    lower=(1-tail)*Q(lo,S)
    upper=Q(hi,S)+tail*Q(cap,S)
    checks.append(dict(check='fixed-policy discounted purchase recursion with Gamma variance tail bound',
                       excluded_mass_upper=str(tail), price_rounding='outward intervals only'))
    # A verified interval is not evidence for a tighter score, loss or price claim.
    has_claim = (solution['status']=='optimal' or set(cert)-{'policy'} or
                 any(k in solution for k in ('objective_value','best_bound','solved_status')))
    report = dict(passed=not has_claim, feasibility_passed=True, objective_sense='max',
                  verified_objective_interval=[str(lower),str(upper)], objective_verified=None,
                  optimality_passed=None, check_completed=True)
    if has_claim:
        report.update(claim_verified=False, reason='Stock prices verified; submitted certificate precision not established')
    limits.append('The enclosure certifies this policy only, not the submitted optimality or precision claims.')
    return report


def verify(doc, solution, case_id, checks, limits):
    receipt_fields = {'solver_metadata','input_sha256','algorithm','validation','objective_value',
                      'best_bound','solved_status','scope','configured_time_limit_seconds',
                      'elapsed_seconds_current_entry','optimization_search'}
    keys({k:v for k,v in solution.items() if k not in receipt_fields}, 'instance_id status actions certificates')
    need(solution['instance_id'] == case_id, 'solution and instance identifiers differ')
    x, k = integer(doc['x_0']), integer(doc['K'])
    alpha = number(doc['alpha'])
    need(x >= 0 and k >= 1 and alpha > 0, 'invalid inventory, order or discount')
    a, b, w = (vector(doc, field, k) for field in ('a_0', 'b_0', 'w_0'))
    need(min(a) > 0 and min(b) > 0 and min(w) >= 0 and sum(w) == 1, 'invalid shape, rate or probability simplex')
    mean = sum(wi*ai/bi for ai, bi, wi in zip(a, b, w))
    second = sum(wi*ai*(ai+1)/bi**2 for ai, bi, wi in zip(a, b, w))
    variance = second - mean**2
    need(mean > 0 and variance > 0, 'invalid prior moments')
    active = [i for i, wi in enumerate(w) if wi > 0]
    first = active[0]
    checks.append({'check': 'normalized Gamma rate mixture', 'inventory': x, 'K': k, 'active_count': len(active), 'weight_sum': str(sum(w)), 'mean': str(mean), 'variance': str(variance)})
    f = doc['F']
    need(type(f) is dict and type(f.get('family')) is str, 'invalid reservation distribution descriptor')
    if f['family'] != 'exponential':
        if x > 0:
            need(solution['status'] == 'unsupported_reservation_distribution_encoding' and solution['actions'] is None and solution['certificates'] == {}, 'unexpected solution for an unencoded reservation family')
        limits.append('The supplied material provides an executable reservation-law descriptor only for the exponential family.')
        raise ValueError('reservation-law admissibility cannot be checked for ' + f['family'])
    keys(f, 'family r')
    r = number(f['r'])
    need(r > 0, 'reservation mean must be positive')
    mixture = any((a[i], b[i]) != (a[first], b[first]) for i in active)
    check_derived(doc, case_id in CASES, k, a, b, w, mean, variance, r)
    checks.append({'check': 'exponential reservation law and recomputed derived data', 'reservation_mean': str(r), 'positive_price_hazard': str(1/r)})
    if not mixture:
        check_generated(doc, case_id, x, k, alpha, r, a, b, w, first, checks)
    elif case_id in CASES:
        metadata = doc['metadata']
        tier, index = CASES[case_id]
        need(metadata['tier'] == tier and metadata['input_bookkeeping_metric'] == (x+1)*(1+3*k),
             'Invalid generated case dimensions')
        need((x,k) == {'small':(1+index,3),'medium':(31+4*index,5),'large':(1000000+101*(index-1),8)}[tier],
             'Wrong inventory or mixture order')
        need(alpha in (Q(1,4), Q(1,2), 1, 2) and r in (Q(1,2),1,2,4), 'Invalid generated rate or price')
        need(all(t.denominator==1 and 2<=t<=17 for t in a) and len(set(a))==k, 'Unexpected generated shapes')
    if x > 0 and isinstance(solution.get('actions'), dict) and solution['actions'].get('type') == 'stock_price_blocks':
        return verify_blocks(doc, solution, x, alpha, r, a, b, w, checks, limits)
    need(not mixture, 'Submit stock_price_blocks for a mixture of distinct Gamma components')
    if x == 0:
        need(solution['status'] == 'exact_stockout', 'missing exact stockout status')
        keys(solution['actions'], 'at_zero_inventory')
        need(solution['actions']['at_zero_inventory'] == '+infinity', 'incorrect stockout price')
        c = solution['certificates']
        keys(c, 'objective_lower_bound objective_upper_bound reason')
        need(c['reason'] == 'The initial stockout time is zero.' and bound(c['objective_lower_bound']) == bound(c['objective_upper_bound']) == 0, 'incorrect empty-horizon certificate')
        checks.append({'check': 'initial depletion stops the objective integral', 'stockout_time': 0, 'value': 0, 'price': '+infinity'})
        return
    if isinstance(solution.get('actions'),list) and doc.get('metadata',{}).get('policy_coordinates') == 'independent quote for each remaining physical stock':
        return verify_quotes(solution,x,alpha,r,a[first],b[first],checks,limits)
    need(isinstance(solution.get('actions'),dict), 'Expected a structured price policy')
    if solution.get('actions',{}).get('type')=='stock_indexed_stationary_price':
        return check_stock(solution,x,alpha,r,a[first],b[first],checks,limits)
    if (x == 1 and first == 0 and solution['status'] == 'feasible' and
            solution['actions'].get('type') == 'piecewise_polynomial_purchase_probability'):
        return check_polynomial(solution, alpha, r, a[first], b[first], checks, limits)
    compatible(solution, x, alpha, r, a, b, w, first, checks, limits)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--solution', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    report = {'instance_id': None, 'passed': False, 'checks': [], 'limitations': []}
    try:
        doc = read(args.instance)
        need(type(doc) is dict, 'expected an instance object')
        case_id = doc.get('instance_id') or doc.get('metadata', {}).get('instance_id')
        need(type(case_id) is str and bool(case_id), 'missing string instance identifier')
        report['instance_id'] = case_id
        submitted = read(args.solution)
        if submitted.get('schema_version') == 'benchmark.template.v1':
            import hashlib
            need(set(submitted) <= {'schema_version','problem_id','instance_sha256','decisions','instructions'}
                 and submitted['problem_id'] == 'P0491'
                 and submitted['instance_sha256'] == hashlib.sha256(args.instance.read_bytes()).hexdigest(),
                 'Invalid benchmark wrapper')
            submitted = submitted['decisions']
        if 'input_sha256' in submitted:
            import hashlib
            need(submitted['input_sha256'] == hashlib.sha256(args.instance.read_bytes()).hexdigest(),
                 'solution does not bind to the supplied instance bytes')
        fields = verify(doc, submitted, case_id, report['checks'], report['limitations'])
        if fields:
            report.update(fields)
        report['passed'] = (fields or {}).get('passed', True)
    except Exception as exc:
        report['checks'].append({'check': 'verification failure', 'error_type': type(exc).__name__, 'error': str(exc)})
        report['reason'] = str(exc)
        if str(exc) in ('The stockout quote must be +infinity', 'Stock blocks must cover exactly the initial inventory'):
            report.update(category='constraint_violation', feasibility_passed=False)
        elif isinstance(exc, (ValueError, TypeError, KeyError)):
            report.update(category='format_error')
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(report, stream, ensure_ascii=False, allow_nan=False, indent=2)
        stream.write('\n')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
