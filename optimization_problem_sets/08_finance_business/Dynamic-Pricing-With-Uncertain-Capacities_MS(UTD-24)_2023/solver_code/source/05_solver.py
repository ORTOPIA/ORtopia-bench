import argparse
import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


def encode_fraction(value):
    if not isinstance(value, Fraction):
        raise TypeError(f'Cannot serialize {type(value).__name__}')
    if value.denominator == 1:
        return value.numerator
    # Emit an ordinary JSON number when its decimal text is exact, as in all ten cases.
    number = float(value)
    if Fraction(str(number)) == value:
        return number
    return {'numerator': value.numerator, 'denominator': value.denominator}


def posterior(a, x):
    if x < a:
        return min(a, 3 * a / 2 - x)
    return a


def payoff_region(condition, closure_point, constrained, unconstrained):
    # On each region the given affine payoffs approach or attain their maxima at closure_point.
    row = {'condition': condition, 'maximizing_closure_point': closure_point}
    for kind, (slope, intercept) in [('c', constrained), ('u', unconstrained)]:
        row[kind] = {
            'slope': slope,
            'intercept': intercept,
            'supremum': slope * closure_point + intercept
        }
    return row


def pooling(instance, a):
    derived = instance.get('derived', {})
    if 'pooling_price' in derived and Fraction(derived['pooling_price']) != a:
        raise ValueError('Inconsistent derived pooling price')
    if 'continuation_posterior' in derived:
        observation = derived['continuation_posterior']
        x = Fraction(observation['first_period_price'])
        if observation['selling_firm'] not in (1, 2) or x > 1:
            raise ValueError('Inconsistent observed sale')
        if Fraction(observation['value']) != posterior(a, x):
            raise ValueError('Inconsistent derived posterior')

    half = Fraction(1, 2)
    on_path = posterior(a, a)
    value_c = half * a + half * on_path
    value_u = half * (a + on_path) + half * on_path
    regions = [
        payoff_region('x < a/2', a / 2, (1, 0), (1, a)),
        payoff_region('a/2 <= x < a', a, (1, 0), (0, 3 * a / 2)),
        payoff_region('x == a', a, (0, value_c), (0, value_u)),
        payoff_region('x > a', a, (0, on_path), (0, on_path))
    ]
    upper_c = max(row['c']['supremum'] for row in regions)
    upper_u = max(row['u']['supremum'] for row in regions)
    attained = a * value_c + (1 - a) * value_u
    upper = a * upper_c + (1 - a) * upper_u
    if (value_c, value_u) != (upper_c, upper_u):
        raise ArithmeticError('Typewise best-response bounds do not close')

    first = {
        str(firm): {kind: {'price': a, 'probability': 1} for kind in ('c', 'u')}
        for firm in (1, 2)
    }
    return {
        'status': 'EQUILIBRIUM_CERTIFIED',
        'solution_concept': 'perfect_bayesian_equilibrium',
        'characterization': 'symmetric_pooling',
        'a': a,
        'actions': {
            'first_period': first,
            'allocation_in_each_period': {
                'eligible': 'available firms at the minimum available price if that price is <= 1',
                'unique_minimum': 'whole unit to that firm',
                'two_way_tie': {'whole_unit_to_1': half, 'whole_unit_to_2': half},
                'no_eligible_firm': 'no sale'
            },
            'second_period': {
                'no_first_period_sale': {'1': {'price': 0}, '2': {'price': 0}},
                'first_period_sale': {
                    'S': 'observed first-period winner',
                    'N': 'other firm',
                    't': 'posterior at first-period price of S',
                    'r': 'independent uniform draw on [0,1) for each active firm',
                    'S_constrained': {'action': 'exit'},
                    'S_unconstrained': {'quantile': 't/(1-(1-t)*r)'},
                    'N_either_type': {
                        'quantile_if_r_below_1_minus_t': 't/(1-r)',
                        'quantile_otherwise': 1,
                        'atom_at_1': 't'
                    }
                }
            }
        },
        'beliefs': {
            'argument_x': 'observed rival first-period quote',
            'probability_rival_originally_constrained': [
                {'condition': 'x < a/2', 'slope': 0, 'intercept': a},
                {'condition': 'a/2 <= x < a', 'slope': -1, 'intercept': 3 * a / 2},
                {'condition': 'x >= a', 'slope': 0, 'intercept': a}
            ],
            'probability_rival_still_active': {
                'rival_sold_at_x': '1-posterior(x)', 'rival_did_not_sell': 1
            }
        },
        'bounds': {
            'scope': 'each firm against the prescribed rival, allowing all unilateral deviations',
            'constrained': {'lower_bound': value_c, 'upper_bound': upper_c},
            'unconstrained': {'lower_bound': value_u, 'upper_bound': upper_u},
            'per_firm_ex_ante': {'lower_bound': attained, 'upper_bound': upper},
            'max_typewise_gain': max(upper_c - value_c, upper_u - value_u)
        },
        'certificate': {
            'joint_type_probabilities': {
                'cc': a*a, 'cu': a*(1-a), 'uc': (1-a)*a, 'uu': (1-a)*(1-a)
            },
            'first_period_payoff_with_best_continuation': regions,
            'second_period_payoff_after_sale': {
                'columns': ['deviation z', 'N', 'active S'],
                'rows': [['z < t', 'z', 'z'], ['t <= z < 1', 't', 't'],
                         ['z == 1', 't', 't/2'], ['z > 1', 0, 0]],
                'best_response_value_each_active_role': 't'
            },
            'second_period_payoff_after_no_sale': 'min(z,0)',
            'bayes_at_pooling_price': {'constrained_joint_mass': a, 'price_mass': 1,
                                       'posterior': on_path}
        }
    }


def semi_obstruction(a, b):
    if not a < b <= 1:
        raise ValueError('Semi-separating index must satisfy alpha < bar_p <= 1')
    return {
        'status': 'infeasible_prescribed_assessment',
        'characterization': 'semi_separating', 'a': a, 'bar_p': b,
        'history': {'first_period_prices': [1, 1], 'winner': 1, 'winner_type': 'u',
                    'tie_winning_probability': Fraction(1, 2), 'loser_posterior': 1},
        'actions': {'second_period_firm_2_unique_best_price': 1,
                    'second_period_firm_1_best_response_set': []},
        'bounds': {'firm_1_continuation_supremum': 1, 'attained': False},
        'certificate': {'firm_1_payoff_at_z_below_1': 'z', 'payoff_at_1': Fraction(1, 2),
                        'payoff_above_1': 0, 'approaching_prices': '1-(1-a)/n, n=1,2,...',
                        'posterior_rule': 'upper atom' if b == 1 else 'above support'}
    }


def solve(instance, fallback_id):
    if instance.get('model_variant') == 'finite_price_actions_v1':
        from publication_check import construct
        return construct(instance)
    expected_capacity = {'c': 1, 'u': 'sufficient_for_both_periods'}
    if (instance['initial_capacity'] != expected_capacity or instance['production_cost'] != 0
            or instance['demand'] != [1, 1] or instance['willingness_to_pay'] != 1
            or Fraction(instance['tie_winning_probability']) != Fraction(1, 2)):
        raise ValueError('Input differs from the frozen baseline game')
    a = Fraction(instance['alpha'])
    if not 0 < a < 1:
        raise ValueError('This certificate requires an interior prior')
    selector = instance.get('characterization', 'baseline')
    if selector in ('baseline', 'symmetric_pooling'):
        result = pooling(instance, a)
    elif selector == 'semi_separating':
        result = semi_obstruction(a, Fraction(instance['bar_p']))
    else:
        raise ValueError(f'Unknown characterization {selector!r}')
    metadata = instance.get('metadata', {})
    result['instance_id'] = instance.get('instance_id', metadata.get('instance_id', fallback_id))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--time-limit',type=int,default=3600)
    args = parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('limit must be in (0,3600]')
    instance = json.loads(args.instance.read_text(encoding='utf-8-sig'), parse_float=Decimal)
    result = solve(instance, args.instance.stem)
    if 'quote_intervals' in instance:
        from publication_check import mixture
        result['actions']['on_path_price_mixtures']=mixture(instance,args.time_limit)
    data = json.dumps(result, default=encode_fraction, indent=2, allow_nan=False) + '\n'
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(data.encode('utf-8'))


if __name__ == '__main__':
    main()
