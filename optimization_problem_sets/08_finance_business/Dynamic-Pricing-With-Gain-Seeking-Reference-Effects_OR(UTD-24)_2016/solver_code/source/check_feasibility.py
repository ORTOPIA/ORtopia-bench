import argparse
import json
from fractions import Fraction as F
from functools import total_ordering
from math import isqrt
from pathlib import Path


def need(condition, message):
    if not condition:
        raise ValueError(message)


def keys(obj, expected, label):
    need(isinstance(obj, dict) and set(obj) == set(expected), label + ' has unexpected or missing fields')


def fixed(obj, expected, label):
    for key, value in expected.items():
        need(obj[key] == value, label + ' disagrees at ' + key)


def vector(value, size, label):
    need(isinstance(value, list) and len(value) == size, label + ' has the wrong shape')
    return value


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        need(key not in obj, 'duplicate JSON member ' + key)
        obj[key] = value
    return obj


def reject_constant(token):
    raise ValueError('nonfinite JSON number ' + token)


def load_json(path):
    with open(path, encoding='utf-8-sig') as stream:
        return json.load(stream, parse_float=F, parse_int=F, parse_constant=reject_constant, object_pairs_hook=unique_object)


def number(value, label):
    need(type(value) is F, label + ' must be a finite JSON number')
    return value


def rational(value):
    need(isinstance(value, str), 'expected an integer or rational string')
    numerator, sep, denominator = value.partition('/')
    digits = numerator[1:] if numerator.startswith('-') else numerator
    need(digits.isascii() and digits.isdigit(), 'invalid rational numerator')
    if sep:
        need(denominator.isascii() and denominator.isdigit(), 'invalid rational denominator')
    return F(value)


def identity(data):
    need(isinstance(data, dict), 'instance must be an object')
    name = data.get('instance_id')
    if name is None and isinstance(data.get('metadata'), dict):
        name = data['metadata'].get('instance_id')
    need(isinstance(name, str) and bool(name), 'missing instance identity')
    return name


EPS = F(1, 1000000)
HALF = F(1, 2)
QUARTER = F(1, 4)
# Cap in 64ths of P (None means demand cap), memory, loss in millionths
# of a, discount, initial reference in eighths of U.
CASES = {
    'small_01': (32, 0, 0, HALF, 0),
    'small_02': (40, EPS, 1, QUARTER, 8),
    'small_03': (None, HALF, 250000, 0, 4),
    'medium_01': (33, EPS, 1, QUARTER, 1),
    'medium_02': (40, 0, 0, HALF, 0),
    'medium_03': (32, EPS, 1, QUARTER, 8),
    'medium_04': (32, F(7, 8), 1000000, 0, 8),
    'large_01': (40, EPS, 1, QUARTER, 0),
    'large_02': (33, 0, 1, QUARTER, 8),
    'large_03': (32, EPS, 0, QUARTER, 0),
}
TIER_TEXT = {
    'small': 'Blocked under the mandatory sizing contract: no source-supported finite small-tier structural count exists. A counting prefix is not an admissible finite instance.',
    'medium': 'Blocked under the mandatory sizing contract: scalar input variation preserves the same infinite structural cardinalities and cannot establish a larger mathematical size.',
    'large': 'Blocked under the mandatory sizing contract: no increasing structural tier or applicable approved parameter-stratum exception is supplied. Assigning a finite horizon, grid, or restricted policy family would change the selected formulation.',
}
BRANCHES = ('loss', 'gain')


def validate_input(data, name, checks):
    demand_fields = ('b', 'a', 'eta_plus', 'eta_minus', 'U')
    b, a, plus, minus, cap = [number(data[k], k) for k in demand_fields]
    h, g, initial = [number(data[k], k) for k in ('alpha', 'gamma', 'r_0')]
    need(a > 0 and b > 0 and plus > minus >= 0, 'inadmissible demand coefficients')
    need(b / (2*a) <= cap <= b / (a+minus), 'price cap violates a model bound')
    need(0 <= h < 1 and 0 <= g < 1 and 0 <= initial <= cap, 'inadmissible dynamics or initial state')
    if 'r' in data:
        need(0 <= number(data['r'], 'r') <= cap, 'query state outside the price interval')
    derived = data['derived']
    keys(derived, ('demand', 'profit'), 'derived')
    profit = derived['profit']
    keys(profit, ('family', 'demand'), 'derived profit')
    need(profit['family'] == 'zero_marginal_cost_revenue', 'wrong profit family')
    for demand in (derived['demand'], profit['demand']):
        keys(demand, (*demand_fields, 'family'), 'derived demand')
        need(demand['family'] == 'gain_seeking_reference_price', 'wrong demand family')
        for k in demand_fields:
            need(number(demand[k], k) == data[k], 'derived demand disagrees at ' + k)
    unit = b/a
    checks.append({'check': 'admissible model and both derived demand records', 'price_unit': str(unit), 'profit_unit': str(b*unit), 'U_over_price_unit': str(cap/unit), 'eta_minus_over_a': str(minus/a), 'eta_plus_over_a': str(plus/a), 'alpha': str(h), 'gamma': str(g), 'r0_over_U': str(initial/cap), 'minimum_demand': str(b-(a+minus)*cap), 'U_minus_base_profit_vertex': str(cap-b/(2*a))})
    if name in CASES:
        cap64, memory, loss, discount, eighths = CASES[name]
        path='explicit_periods' in data
        if path:
            index=int(name.split('_')[1])
            need(name.startswith('large_') and data['explicit_periods']==1000003+200*index,'wrong explicit trading dates')
            memory,discount=0,1-F(index,1000000)
        expected_cap = b/(a+minus) if cap64 is None else unit*cap64/64
        k, j = unit/5, a/1000000
        need(k.denominator == j.denominator == 1 and 1 <= k <= 16 and 1 <= j <= 25, 'coefficient scales outside the frozen case generator')
        need((cap, h, minus/a, g, initial/cap) == (expected_cap, memory, loss*EPS, discount, F(eighths, 8)), 'parameters disagree with the named frozen case')
        need(plus/a == (2 if loss == 1000000 else 1), 'gain sensitivity disagrees with the named case')
        tier = name.split('_')[0]
        metadata = data['metadata']
        need(isinstance(metadata, dict), 'missing frozen case metadata')
        if path:
            metadata=dict(metadata)
            need(metadata.pop('trajectory_scope',None)=='Exact original infinite-horizon policy; explicit linked price and reference state for the first T positive-weight trading dates.','trajectory scope')
        fixed(metadata, {'label_role': 'Parameter ID only. No finite structural tiers exist for this formulation.', 'source_tier_statement': TIER_TEXT[tier], 'periods': 'All nonnegative integers', 'price_domain': 'Closed real interval [0,U]', 'structural_size': 'Countably many controls and transitions. Scalar local state and action.'}, 'case metadata')
        checks.append({'check': 'frozen parameter ID and tier wording', 'tier_label': tier, 'price_unit_multiple_of_5': int(k), 'a_in_millions': int(j), 'local_state_dimension': 1, 'local_action_dimension': 1, 'trajectory_periods': 'countably infinite', 'positive_weight_periods': 'one' if g == 0 else 'countably infinite'})


def sign(x):
    return (x > 0) - (x < 0)


def field_decoder(d):
    need(d >= 0, 'negative radicand')
    root = F(isqrt(d.numerator), isqrt(d.denominator))
    square = root*root == d

    @total_ordering
    class Real:
        __slots__ = ('a', 'b')

        def __init__(self, a, b=0):
            self.a, self.b = F(a), F(b)
            if square:
                self.a += root*self.b
                self.b = F(0)

        def sign(self):
            if not self.b:
                return sign(self.a)
            if not self.a or sign(self.a) == sign(self.b):
                return sign(self.b)
            return sign(self.a)*sign(self.a*self.a-d*self.b*self.b)

        def __eq__(self, other):
            if not isinstance(other, (Real, F, int)):
                return NotImplemented
            return (self-other).sign() == 0

        def __lt__(self, other):
            if not isinstance(other, (Real, F, int)):
                return NotImplemented
            return (self-other).sign() < 0

        def __neg__(self):
            return Real(-self.a, -self.b)

        def __abs__(self):
            return -self if self.sign() < 0 else self

        def __add__(self, other):
            other = lift(other)
            return Real(self.a+other.a, self.b+other.b)

        __radd__ = __add__

        def __sub__(self, other):
            return self + (-lift(other))

        def __rsub__(self, other):
            return lift(other) + (-self)

        def __mul__(self, other):
            other = lift(other)
            return Real(self.a*other.a+d*self.b*other.b, self.a*other.b+self.b*other.a)

        __rmul__ = __mul__

        def __truediv__(self, other):
            other = lift(other)
            norm = other.a*other.a-d*other.b*other.b
            need(norm != 0, 'division by zero in exact field')
            product = self*Real(other.a, -other.b)
            return Real(product.a/norm, product.b/norm)

        def __rtruediv__(self, other):
            return lift(other)/self

        def encoded(self):
            return [str(self.a), str(self.b)] if self.b else str(self.a)

    def lift(x):
        return x if isinstance(x, Real) else Real(x)

    def decode(raw):
        if isinstance(raw, list):
            a, b = vector(raw, 2, 'quadratic-field scalar')
            return Real(rational(a), rational(b))
        return Real(rational(raw))

    return decode


def display(x):
    if isinstance(x, list):
        return [display(y) for y in x]
    return x.encoded() if hasattr(x, 'encoded') else str(x)


def polynomial(coeff, x):
    c, linear, quadratic = coeff
    return c+x*(linear+x*quadratic)


def interval_minimum(c, linear, quadratic, left, right):
    coeff = (c, linear, quadratic)
    least = min(polynomial(coeff, left), polynomial(coeff, right))
    if quadratic > 0:
        vertex = -linear/(2*quadratic)
        if left < vertex < right:
            least = min(least, polynomial(coeff, vertex))
    return least


def rectangle_minimum(coeff, u):
    # C(x) + B(x)*v + A*v^2. After eliminating v, each candidate is
    # univariate, with a closed interval on which that price is feasible.
    c, cx, cxx, b0, bx, A = coeff
    candidates = [interval_minimum(c+b0*v+A*v*v, cx+bx*v, cxx, F(0), u) for v in (F(0), u)]
    if A <= 0:
        return min(candidates)
    left, right = F(0), u
    if bx == 0:
        if not -2*A*u <= b0 <= 0:
            return min(candidates)
    else:
        crossing1 = (-2*A*u-b0)/bx
        crossing2 = -b0/bx
        left = max(left, min(crossing1, crossing2))
        right = min(right, max(crossing1, crossing2))
    if left <= right:
        scale = 4*A
        candidates.append(interval_minimum(c-b0*b0/scale, cx-2*b0*bx/scale, cxx-bx*bx/scale, left, right))
    return min(candidates)


def extension_best(data, state, e, low, high):
    a, b = data['a'], data['b']
    vertex = (b+e*state)/(2*(a+e))
    price = max(low, min(high, vertex))
    return price*(b+e*state-(a+e)*price), price


def physical_best(data, state):
    gain = extension_best(data, state, data['eta_plus'], F(0), state)
    loss = extension_best(data, state, data['eta_minus'], state, data['U'])
    return max(gain, loss)


def independent_bounds(data, state):
    a, b, h, g = (data[k] for k in ('a', 'b', 'alpha', 'gamma'))
    price = b/(2*a)
    base = price*(b-a*price)

    def adjustment(r):
        eta = data['eta_plus'] if r > price else data['eta_minus']
        return price*eta*(r-price)

    def constant_value(r):
        return base/(1-g) + adjustment(r)/(1-g*h)

    lower = constant_value(state)
    next_state = h*state+(1-h)*price
    need(lower == base+adjustment(state)+g*constant_value(next_state), 'constant-sequence return fails its recurrence')
    first_max = physical_best(data, state)[0]
    stage_bound = physical_best(data, data['U'])[0]
    upper = first_max+g*stage_bound/(1-g)
    need(lower <= upper and first_max <= stage_bound, 'inconsistent independent bounds')
    return lower, upper, first_max, stage_bound


def exact_record(price, value):
    return {'first_price': price, 'value': value, 'lower_bound': value, 'upper_bound': value}


def dynamic_policy(data, proof, actions, checks):
    keys(proof, 'kind radicand exact_scalar_encoding coordinates value_rule pieces slack_definition slack_domain branch_tests price_unit profit_unit'.split(), 'Bellman certificate')
    fixed(proof, {'kind': 'global_continuous_Bellman_certificate', 'exact_scalar_encoding': 'A string is rational. A pair [A,B] represents A+B*sqrt(radicand).', 'coordinates': 'x=r/price_unit, v=p/price_unit, W=V/profit_unit', 'value_rule': 'W=max(W_loss,W_gain). Each coefficient list is in ascending power order.', 'slack_definition': 'W_current(x)-v*(1+e*x-(1+e)*v)-gamma*W_continuation(alpha*x+(1-alpha)*v), e=eta_current/a', 'slack_domain': '0<=x,v<=U/price_unit'}, 'Bellman certificate')
    keys(actions, 'kind select formula rules first_price'.split(), 'feedback actions')
    fixed(actions, {'kind': 'stationary_feedback', 'select': 'loss if W_loss(x)>=W_gain(x), gain otherwise', 'formula': 'p=price_unit*(intercept+slope*x), x=r/price_unit'}, 'feedback policy')
    d = rational(proof['radicand'])
    decode = field_decoder(d)
    a, b = data['a'], data['b']
    unit, profit_unit = b/a, b*b/a
    u, h, g = data['U']/unit, data['alpha'], data['gamma']
    t = 1-h
    eta = {'loss': data['eta_minus']/a, 'gain': data['eta_plus']/a}
    keys(proof['pieces'], BRANCHES, 'value pieces')
    keys(actions['rules'], BRANCHES, 'price rules')
    pieces, rules = {}, {}
    for i in BRANCHES:
        pieces[i] = tuple(decode(k) for k in vector(proof['pieces'][i], 3, 'quadratic ' + i))
        rule = actions['rules'][i]
        keys(rule, ('intercept', 'slope'), 'affine rule ' + i)
        intercept, slope = decode(rule['intercept']), decode(rule['slope'])
        rules[i] = (intercept, slope)
        endpoints = (intercept, intercept+slope*u)
        need(min(endpoints) >= 0 and max(endpoints) <= u, 'affine price leaves the feasible interval on ' + i)
        checks.append({'check': 'whole-interval price feasibility', 'branch': i, 'radicand': str(d), 'normalized_price_at_0': display(endpoints[0]), 'normalized_price_at_U': display(endpoints[1])})
    rows = {}
    for row in vector(proof['branch_tests'], 4, 'branch tests'):
        keys(row, 'current continuation minimum_slack minimizing_state_price attained_along_current_rule'.split(), 'branch test')
        ij = (row['current'], row['continuation'])
        need(all(k in BRANCHES for k in ij) and ij not in rows, 'unknown or repeated branch test')
        rows[ij] = row
    for i in BRANCHES:
        ci, yi, zi = pieces[i]
        intercept, slope = rules[i]
        e = eta[i]
        for j in BRANCHES:
            row = rows[i, j]
            cj, yj, zj = pieces[j]
            c, cx, cxx = ci-g*cj, yi-g*h*yj, zi-g*h*h*zj
            b0, bx, A = -1-g*t*yj, -e-2*g*h*t*zj, 1+e-g*t*t*zj
            minimum = rectangle_minimum((c, cx, cxx, b0, bx, A), u)
            label = i + ' to ' + j
            need(minimum >= 0, 'negative Bellman slack on ' + label + ' ' + str(display(minimum)))
            need(decode(row['minimum_slack']) == minimum, 'incorrect reported minimum on ' + label)
            x, v = [decode(k) for k in vector(row['minimizing_state_price'], 2, 'minimizing state and price')]
            need(0 <= x <= u and 0 <= v <= u, 'infeasible minimizer on ' + label)
            stage = v*(1+e*x-(1+e)*v)
            direct_gap = polynomial(pieces[i], x)-stage-g*polynomial(pieces[j], h*x+t*v)
            need(direct_gap == minimum, 'reported point misses the minimum on ' + label)
            # Substitute the full price rule, checking the polynomial coefficients.
            rc = c+b0*intercept+A*intercept*intercept
            rl = cx+b0*slope+bx*intercept+2*A*intercept*slope
            rq = cxx+bx*slope+A*slope*slope
            tight = rc == 0 and rl == 0 and rq == 0
            need(row['attained_along_current_rule'] is tight, 'incorrect whole-rule equality flag on ' + label)
            if i != j:
                need(tight, 'missing attaining continuation on ' + label)
            checks.append({'check': 'global Bellman slack', 'current': i, 'continuation': j, 'minimum': display(minimum), 'witness': [display(x), display(v)], 'gap_coefficients_after_rule_substitution': [display(rc), display(rl), display(rq)]})
    terminal_bound = max(abs(c)+u*abs(y)+u*u*abs(z) for c, y, z in pieces.values())
    checks.append({'check': 'uniform bound for the discounted terminal term', 'normalized_abs_value_bound': display(terminal_bound), 'factor_at_period_T': 'gamma**T', 'gamma': str(g), 'radicand': str(d)})

    def evaluate(state):
        x = state/unit
        values = {i: polynomial(pieces[i], x) for i in BRANCHES}
        i = 'loss' if values['loss'] >= values['gain'] else 'gain'
        intercept, slope = rules[i]
        v = intercept+slope*x
        price = unit*v
        new_state = h*state+t*price
        ep = data['eta_plus'] if state > price else data['eta_minus']
        stage = price*(b-a*price+ep*(state-price))
        next_value = profit_unit*max(polynomial(piece, new_state/unit) for piece in pieces.values())
        value = profit_unit*values[i]
        need(0 <= price <= data['U'] and 0 <= new_state <= data['U'], 'selected action or transition is infeasible')
        need(value == stage+g*next_value, 'selected rule fails the physical Bellman equality')
        return exact_record(price, value), {'selected_rule': i, 'next_reference': display(new_state), 'current_profit': display(stage), 'continuation_value': display(next_value)}

    return decode, evaluate


def static_policy(data, proof, actions):
    keys(proof, 'kind time_zero_weight branch_order later_weights coordinates price_unit profit_unit'.split(), 'zero-discount certificate')
    fixed(proof, {'kind': 'continuous_branch_maxima', 'branch_order': list(BRANCHES), 'coordinates': 'x=r/price_unit, u=U/price_unit, e=eta_branch/a'}, 'zero-discount certificate')
    need(number(proof['time_zero_weight'], 'time-zero weight') == 1 and number(proof['later_weights'], 'later weights') == 0, 'wrong zero-discount weights')
    keys(actions, ('kind', 'formula', 'first_price'), 'zero-discount actions')
    fixed(actions, {'kind': 'stationary_feedback', 'formula': 'For each branch use v=min(u,(1+e*x)/(2*(1+e))). Choose the lexicographically greatest (v*(1+e*x-(1+e)*v),v) and charge price_unit*v.'}, 'zero-discount policy')
    profit_unit = data['b']*data['b']/data['a']

    def evaluate(state):
        value, price = physical_best(data, state)
        extensions = [extension_best(data, state, data[k], F(0), data['U']) for k in ('eta_minus', 'eta_plus')]
        need(max(extensions) == (value, price), 'extension selector disagrees with the physical branch optimum')
        expected = exact_record(price, value)
        expected['branch_maxima_in_profit_units'] = [v/profit_unit for v, p in extensions]
        return expected, {'kink_price': str(state), 'kink_profit': str(state*(data['b']-data['a']*state)), 'time_zero_weight': 1, 'later_weight': 0}

    return rational, evaluate


def bounded_policy(data, proof, actions):
    keys(proof, 'kind lower upper price_unit profit_unit'.split(), 'bounds certificate')
    fixed(proof, {'kind': 'feasible_constant_policy_and_global_upper_bound', 'lower': 'Exact infinite return of p=b/(2a), using r_t=p+alpha^t*(r_0-p).', 'upper': 'Static maximum at the given state plus gamma/(1-gamma) times the static maximum at U. Profit is nondecreasing in the state at every price.'}, 'bounds certificate')
    keys(actions, ('kind', 'price_all_periods', 'first_price'), 'constant policy')
    price = data['b']/(2*data['a'])
    need(actions['kind'] == 'constant_feasible_sequence' and rational(actions['price_all_periods']) == price <= data['U'], 'wrong constant sequence')

    def evaluate(state):
        lower, upper, _, _ = independent_bounds(data, state)
        return {'first_price': price, 'lower_bound': lower, 'upper_bound': upper}, {'certified_gap': str(upper-lower), 'state_deviation_ratio': str(data['alpha']), 'discounted_deviation_ratio': str(data['gamma']*data['alpha'])}

    return rational, evaluate


def verify(data, sol, name, checks, limitations):
    need(isinstance(sol, dict) and sol.get('instance_id') == name, 'solution identity mismatch')
    status = sol.get('status')
    need(status in ('optimal', 'certified_bounds'), 'missing or unsupported solution status')
    g = data['gamma']
    if name in CASES or g == 0:
        need(status == 'optimal', 'an exact result is required for this input')
    outputs = ['lower_bound', 'upper_bound']
    if status == 'optimal':
        outputs.append('value')
    if g == 0:
        outputs.append('branch_maxima_in_profit_units')
    expected_keys = ['instance_id', 'status', 'actions', 'certificate', *outputs]
    if 'r' in data:
        expected_keys.append('bellman_query')
    if 'explicit_periods' in data:expected_keys.append('time_trajectory')
    keys(sol, expected_keys, 'solution')
    proof, actions = sol['certificate'], sol['actions']
    need(isinstance(proof, dict) and isinstance(actions, dict), 'expected certificate and action objects')
    unit = data['b']/data['a']
    need(rational(proof['price_unit']) == unit and rational(proof['profit_unit']) == data['b']*unit, 'incorrect physical units')
    if g == 0:
        decode, evaluate = static_policy(data, proof, actions)
    elif status == 'optimal':
        decode, evaluate = dynamic_policy(data, proof, actions, checks)
    else:
        decode, evaluate = bounded_policy(data, proof, actions)
        limitations.append('The result certifies the return of the constant sequence and an upper bound on the optimum. Its status claims only bounds.')
    initial = {k: sol[k] for k in outputs}
    initial['first_price'] = actions['first_price']
    records = [('initial', data['r_0'], initial)]
    if 'r' in data:
        query = sol['bellman_query']
        keys(query, ['r', 'first_price', *outputs], 'Bellman query')
        need(rational(query['r']) == data['r'], 'query response uses a different state')
        records.append(('query', data['r'], query))
    for label, state, record in records:
        expected, details = evaluate(state)
        for k, wanted in expected.items():
            if isinstance(wanted, list):
                actual = [decode(x) for x in vector(record[k], len(wanted), k)]
            else:
                actual = decode(record[k])
            need(actual == wanted, label + ' disagrees at ' + k)
        lower, upper, first_max, stage_max = independent_bounds(data, state)
        need(lower <= expected['lower_bound'] <= expected['upper_bound'] <= upper, label + ' contradicts the independent value bracket')
        checks.append({'check': label + ' policy and objective', 'status': status, 'state': str(state), 'verified_outputs': {k: display(v) for k, v in expected.items()}, 'constant_policy_return': str(lower), 'current_static_maximum': str(first_max), 'uniform_stage_maximum': str(stage_max), 'independent_upper_bound': str(upper), **details})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--solution', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    checks = []
    limitations = ['This report covers one supplied instance and solution. Seed provenance, collection completeness, tier authorization and backend execution require separate evidence.']
    name, passed = None, False
    try:
        data = load_json(args.instance)
        name = identity(data)
        validate_input(data, name, checks)
        submission=load_json(args.solution)
        verify(data, submission, name, checks, limitations)
        if 'explicit_periods' in data:
            from publication_check import verify_path
            verify_path(data,submission,checks)
        passed = True
    except (OSError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, RecursionError) as error:
        checks.append({'check': 'verification failure', 'error_type': type(error).__name__, 'error': str(error)})
    report = {'instance_id': name, 'passed': passed, 'checks': checks, 'limitations': limitations}
    with open(args.output, 'w', encoding='utf-8') as stream:
        json.dump(report, stream, indent=2, allow_nan=False)
        stream.write('\n')
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
