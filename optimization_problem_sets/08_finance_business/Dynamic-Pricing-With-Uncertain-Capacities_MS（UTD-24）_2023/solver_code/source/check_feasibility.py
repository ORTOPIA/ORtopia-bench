import argparse
import json
from fractions import Fraction
from pathlib import Path


HALF = Fraction(1, 2)
LIMITS = [
    'One prescribed symmetric pooling assessment for the supplied instance. The checker derives the pooling price and on-path posterior directly from the prior and submitted strategies.',
    'The global action domain is unspecified. The deviation inequalities cover every real quote as an upper-bound argument.'
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key ' + key)
        result[key] = value
    return result


def invalid_constant(token):
    raise ValueError('Nonfinite JSON number ' + token)


def read_json(path):
    with path.open('r', encoding='utf-8-sig') as stream:
        return json.load(stream, parse_float=Fraction, parse_constant=invalid_constant,
                         object_pairs_hook=unique_object)


def number(value):
    if type(value) in (int, Fraction):
        return Fraction(value)
    if type(value) is dict and value.keys() == {'numerator', 'denominator'}:
        n, d = value['numerator'], value['denominator']
        if type(n) is int and type(d) is int and d != 0:
            return Fraction(n, d)
    raise ValueError('Expected an exact number')


def input_number(value, name):
    require(type(value) in (int, Fraction), name + ' must be a JSON number')
    return Fraction(value)


def fields(obj, names, where):
    require(type(obj) is dict and obj.keys() == set(names), 'Incorrect fields in ' + where)


def match(actual, expected, where):
    if type(expected) is dict:
        fields(actual, expected, where)
        for key, value in expected.items():
            match(actual[key], value, where + '.' + key)
    elif type(expected) is list:
        require(type(actual) is list and len(actual) == len(expected), 'Incorrect list in ' + where)
        for i, value in enumerate(expected):
            match(actual[i], value, f'{where}[{i}]')
    elif type(expected) in (int, Fraction):
        require(number(actual) == expected, 'Incorrect number in ' + where)
    else:
        require(type(actual) is type(expected) and actual == expected, 'Incorrect value in ' + where)


def polynomial_value(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return value


def complement(line):
    return (1 - line[0], -line[1])


def product(left, right):
    # Coefficients of the product of two affine functions in ascending powers.
    b, m = left
    c, n = right
    return (b * c, b * n + m * c, m * n)


def check_game(case, case_id):
    a = input_number(case['alpha'], 'alpha')
    index = 16 * a
    require(index.denominator == 1 and 1 <= index <= 10, 'Prior outside the ten original cases')
    require(case_id == f'case_{int(index):02d}' and case.get('instance_id', case_id) == case_id,
            'Original case identifier and prior disagree')
    require(case['characterization'] == 'symmetric_pooling', 'Unsupported characterization')
    capacity = case['initial_capacity']
    fields(capacity, ('c', 'u'), 'initial_capacity')
    require(type(capacity['c']) is int and capacity['c'] == 1 and
            capacity['u'] == 'sufficient_for_both_periods', 'Incorrect capacities')
    demand = case['demand']
    require(demand == [1, 1] and all(type(v) is int for v in demand), 'Incorrect demand')
    require(input_number(case['production_cost'], 'cost') == 0 and
            input_number(case['willingness_to_pay'], 'valuation') == 1 and
            input_number(case['tie_winning_probability'], 'tie probability') == HALF,
            'Incorrect cost, purchase threshold or tie probability')
    return a


def check_beliefs(case, beliefs, certificate, a, on_path):
    mid = 3 * a / 2
    expected = [
        {'condition': 'x < a/2', 'intercept': a, 'slope': 0},
        {'condition': 'a/2 <= x < a', 'intercept': mid, 'slope': -1},
        {'condition': 'x >= a', 'intercept': a, 'slope': 0}
    ]
    match(beliefs, {
        'argument_x': 'observed rival first-period quote',
        'probability_rival_originally_constrained': expected,
        'probability_rival_still_active': {'rival_sold_at_x': '1-posterior(x)', 'rival_did_not_sell': 1}
    }, 'beliefs')
    lines = [(number(row['intercept']), number(row['slope']))
             for row in beliefs['probability_rival_originally_constrained']]
    lower = polynomial_value(lines[1], a)
    upper = polynomial_value(lines[1], a / 2)
    require(0 < lower == a / 2 < upper == a < 1 and lines[0] == lines[2] == (upper, 0),
            'Sale posterior leaves the interior or has incorrect endpoints')
    require(polynomial_value(lines[2], a) == on_path, 'On-path posterior violates Bayes')
    return lines


def continuation(actions, certificate, tie, a, checks):
    fields(actions, ('first_period_sale', 'no_first_period_sale'), 'second-period actions')
    match(actions['no_first_period_sale'], {'1': {'price': 0}, '2': {'price': 0}}, 'no-sale actions')
    # Both firms are active here. Against zero, z<0 wins at a loss, z=0 ties at zero,
    # and every z>0 loses. This proves the no-sale comparison for the whole line.
    match(certificate['second_period_payoff_after_no_sale'], 'min(z,0)', 'no-sale payoff')
    sale = actions['first_period_sale']
    match(sale, {
        'S': 'observed first-period winner', 'N': 'other firm',
        't': 'posterior at first-period price of S',
        'r': 'independent uniform draw on [0,1) for each active firm',
        'S_constrained': {'action': 'exit'},
        'S_unconstrained': {'quantile': 't/(1-(1-t)*r)'},
        'N_either_type': {'quantile_if_r_below_1_minus_t': 't/(1-r)',
                          'quantile_otherwise': 1, 'atom_at_1': 't'}
    }, 'sale actions')

    # Represent affine functions of the arbitrary sale posterior t by (constant, slope).
    one, t = (1, 0), (0, 1)
    live = complement(t)
    # Each continuous quantile is t/(1-k*r), increasing from t to 1.
    scales = {'t/(1-(1-t)*r)': live, 't/(1-r)': one}
    scale = {'S': scales[sale['S_unconstrained']['quantile']],
             'N': scales[sale['N_either_type']['quantile_if_r_below_1_minus_t']]}
    continuous = {'S': one, 'N': live}  # lengths of the two uniform-draw intervals
    for role in ('S', 'N'):
        require(product(scale[role], continuous[role]) == (1, -1, 0),
                'Continuous quantile has incorrect limit at 1 for ' + role)

    integrated = {}
    endpoints = []
    measurements = {}
    for own, rival, rival_active in [('N', 'S', live), ('S', 'N', one)]:
        # For t<=z<1, inversion gives Pr(rival quote<=z | active)=(z-t)/(k*z).
        # The payoff z-rival_active*(z-t)/k is identically t when rival_active=k.
        require(rival_active == scale[rival], 'Interior deviation payoff varies with price')
        absent = complement(rival_active)
        atom = complement(continuous[rival])
        tie_mass = product(rival_active, atom)
        require(tie_mass[2] == 0, 'Unexpected quadratic endpoint tie probability')
        at_one = tuple(absent[j] + tie * tie_mass[j] for j in (0, 1))
        require(at_one[0] == 0 and 0 <= at_one[1] <= 1, 'Profitable endpoint deviation')
        endpoints.append({1: 't', HALF: 't/2'}[at_one[1]])
        # Integrate the constant interior payoff and the separate endpoint payoff
        # against the firm's own law, including any positive atom at 1.
        interior_part = product(continuous[own], t)
        endpoint_part = product(complement(continuous[own]), at_one)
        total = tuple(v + w for v, w in zip(interior_part, endpoint_part))
        require(total == (0, 1, 0), 'Mixed strategy fails to attain t for ' + own)
        integrated[own] = total
        measurements[own] = {
            'mixed_payoff_coefficients_1_t_t_squared': list(map(str, total)),
            'upper_atom_at_on_path_posterior': str(polynomial_value(complement(continuous[own]), a)),
            'payoff_at_price_one_on_path': str(polynomial_value(at_one, a))
        }
    # Below t a quote wins certainly. Above the reservation price it cannot sell.
    match(certificate['second_period_payoff_after_sale'], {
        'columns': ['deviation z', 'N', 'active S'],
        'rows': [['z < t', 'z', 'z'], ['t <= z < 1', 't', 't'],
                 ['z == 1', *endpoints], ['z > 1', 0, 0]],
        'best_response_value_each_active_role': 't'
    }, 'sale deviation certificate')
    checks.append({'sale_continuation': measurements, 'no_sale_best_response_value': '0'})
    return integrated


def evaluate(case, solution, case_id, checks):
    a = check_game(case, case_id)
    fields(solution, ('instance_id', 'status', 'solution_concept', 'characterization', 'a',
                      'actions', 'beliefs', 'bounds', 'certificate'), 'solution')
    require(solution['instance_id'] == case_id and number(solution['a']) == a and
            solution['characterization'] == case['characterization'] and
            solution['solution_concept'] == 'perfect_bayesian_equilibrium' and
            solution['status'] == 'EQUILIBRIUM_CERTIFIED', 'Solution instance, objective or status mismatch')
    actions = solution['actions']
    fields(actions, ('first_period', 'allocation_in_each_period', 'second_period'), 'actions')
    first = actions['first_period']
    match(first, {i: {s: {'price': a, 'probability': 1} for s in ('c', 'u')}
                  for i in ('1', '2')}, 'first-period actions')
    allocation = actions['allocation_in_each_period']
    match(allocation, {
        'eligible': 'available firms at the minimum available price if that price is <= 1',
        'unique_minimum': 'whole unit to that firm', 'no_eligible_firm': 'no sale',
        'two_way_tie': {'whole_unit_to_1': HALF, 'whole_unit_to_2': HALF}
    }, 'allocation')
    tie = number(allocation['two_way_tie']['whole_unit_to_1'])
    certificate = solution['certificate']
    fields(certificate, ('joint_type_probabilities', 'bayes_at_pooling_price',
                         'second_period_payoff_after_sale', 'second_period_payoff_after_no_sale',
                         'first_period_payoff_with_best_continuation'), 'certificate')
    prior = {'c': a, 'u': 1 - a}
    joint = {i + j: p * q for i, p in prior.items() for j, q in prior.items()}
    match(certificate['joint_type_probabilities'], joint, 'joint type law')
    for firm, strategy in first.items():
        mass_c = a * number(strategy['c']['probability'])
        mass = mass_c + (1 - a) * number(strategy['u']['probability'])
        on_path = mass_c / mass
        winner_probability = number(allocation['two_way_tie']['whole_unit_to_' + firm])
        require((mass_c * winner_probability) / (mass * winner_probability) == on_path == a,
                'Public tie outcome changes the posterior')
        match(certificate['bayes_at_pooling_price'], {
            'constrained_joint_mass': mass_c, 'price_mass': mass, 'posterior': on_path
        }, 'Bayes at pooling price')
    lines = check_beliefs(case, solution['beliefs'], certificate, a, on_path)
    checks.append({'prior': str(a), 'joint_type_probabilities': {k: str(v) for k, v in joint.items()},
                   'posterior_after_either_on_path_winner': str(on_path),
                   'sale_posterior_range': f'({a / 2}, {a}]'})
    integrated = continuation(actions['second_period'], certificate, tie, a, checks)
    seller = polynomial_value(integrated['S'], on_path)
    loser = polynomial_value(integrated['N'], on_path)
    attained = {'c': tie * a + (1 - tie) * loser,
                'u': tie * (a + seller) + (1 - tie) * loser}

    # An undercut wins for sure. Only type u can collect the winner's continuation t(x).
    # A higher quote loses for sure, including above 1, since the rival quotes a<1.
    # At a match use the actual tie-weighted values. Each line is (intercept, slope).
    regions = []
    for condition, end, posterior in [('x < a/2', a / 2, lines[0]),
                                      ('a/2 <= x < a', a, lines[1])]:
        b, m = posterior
        regions.append((condition, end, {'c': (0, 1), 'u': (b, 1 + m)}))
    regions.append(('x == a', a, {s: (v, 0) for s, v in attained.items()}))
    regions.append(('x > a', a, {s: (loser, 0) for s in prior}))
    upper = dict(attained)
    row_values = []
    for condition, end, payoffs in regions:
        row = {'condition': condition, 'maximizing_closure_point': end}
        for kind, (intercept, slope) in payoffs.items():
            # end is the right boundary for the undercuts and the left boundary for x>a.
            require(slope <= 0 if condition == 'x > a' else slope >= 0,
                    'Claimed boundary does not maximize the affine payoff')
            supremum = intercept + slope * end
            upper[kind] = max(upper[kind], supremum)
            row[kind] = {'slope': slope, 'intercept': intercept, 'supremum': supremum}
        row_values.append(row)
    match(certificate['first_period_payoff_with_best_continuation'], row_values,
          'first-period deviations')
    gain = max(upper[s] - attained[s] for s in prior)
    require(gain == 0, 'Profitable type-conditional deviation')
    # Pointwise bounds with optimized continuation also bound every mixture of first quotes.
    lower_mean = sum(prior[s] * attained[s] for s in prior)
    upper_mean = sum(prior[s] * upper[s] for s in prior)
    bounds = {'scope': 'each firm against the prescribed rival, allowing all unilateral deviations',
              'per_firm_ex_ante': {'lower_bound': lower_mean, 'upper_bound': upper_mean},
              'max_typewise_gain': gain}
    for s, label in [('c', 'constrained'), ('u', 'unconstrained')]:
        bounds[label] = {'lower_bound': attained[s], 'upper_bound': upper[s]}
    match(solution['bounds'], bounds, 'unilateral bounds')
    checks.append({'first_period_region_suprema_c_u': [
        [r['condition'], str(r['c']['supremum']), str(r['u']['supremum'])] for r in row_values],
        'typewise_attained_and_upper': {s: [str(attained[s]), str(upper[s])] for s in prior},
        'per_firm_ex_ante_interval': [str(lower_mean), str(upper_mean)],
        'maximum_unilateral_gain': str(gain)})


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    for name in ('instance', 'solution', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    report = {'instance_id': 'unknown', 'passed': False, 'checks': [], 'limitations': LIMITS}
    try:
        case = read_json(args.instance)
        case_id = case['metadata']['instance_id']
        require(type(case_id) is str and bool(case_id), 'Missing instance identifier')
        report['instance_id'] = case_id
        candidate=read_json(args.solution)
        if 'quote_intervals' in case:
            from publication_check import verify_mixture
            verify_mixture(case,candidate['actions'].pop('on_path_price_mixtures'),report['checks'])
        evaluate(case, candidate, case_id, report['checks'])
        report['passed'] = True
    except Exception as error:
        report['checks'].append({'error': type(error).__name__, 'detail': str(error)})
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(report, stream, indent=2, allow_nan=False)
        stream.write('\n')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
