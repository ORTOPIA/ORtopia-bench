"""Exact solution of the public one- or two-period martingale inventory model."""

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


FORMULATION_SHA256 = "8a52504a17fd164b921d4f4c8316b55da12d7cd4212626dce79b192df61b1813"


def read_primitives(instance):
    periods = int(instance['periods'])
    cap = instance.get('demand_upper_bound', instance.get('U'))
    mean = instance.get('mean_demand', instance.get('mu'))
    if cap is None or mean is None:
        counts = {Fraction(quantity): int(count)
                  for quantity, count in instance['weekly_sales_histogram'].items()}
        if cap is None:
            cap = max(quantity for quantity, count in counts.items() if count > 0)
        if mean is None:
            mean = sum(quantity * count for quantity, count in counts.items()) / sum(counts.values())
    cap = Fraction(cap)
    mean = Fraction(mean)
    initial = Fraction(instance['initial_stock'])
    backlog = Fraction(instance['backlog_unit_cost'])
    if not (cap > 0 and backlog > 0 and 0 <= mean <= cap and 0 <= initial <= cap):
        raise ValueError('Invalid inventory problem parameters')
    if Fraction(instance.get('holding', 1)) != 1:
        raise ValueError('Expected unit holding cost')
    return periods, cap, mean, initial, backlog


def cost(action, demand, backlog):
    return max(action - demand, 0) + backlog * max(demand - action, 0)


def two_point_law(mean, lower, upper):
    if not lower <= mean <= upper:
        raise ValueError('Mean outside the selected support interval')
    if mean == lower or mean == upper:
        return [(mean, Fraction(1))]
    upper_mass = (mean - lower) / (upper - lower)
    return [(lower, 1 - upper_mass), (upper, upper_mass)]


def atom_records(law):
    return [{'demand': str(demand), 'probability': str(probability)}
            for demand, probability in law]


class ExactPolicy:
    """Post-order action rules and upper concave envelopes, with rational knots.

    In the last period the adversary can use the endpoints since the cost is
    convex in demand. Optimizing the resulting affine function of inventory
    gives the last-period mean cutoff a = U/(b+1).

    In the first of two periods, fix the action x and consider the current
    cost plus optimal last-period value as a function of first demand d.
    On [0,a] this function is convex: below x the quadratic coefficient is
    (b+1)/U, above x it is affine, and the slope can only jump up at x.
    On [a,U] it is convex because the last-period value is U-d. Its least
    concave majorant is therefore the hull of its values at 0, a and U.
    The middle point is above the endpoint chord precisely for x<U/(b+2).
    Below that action cutoff the envelope slope in x is 2-(b+2)*mean/a
    for mean<=a, and -b otherwise. Above the action cutoff it is
    2-(b+2)*mean/U. Minimization gives the two mean cutoffs in the table;
    inheriting inventory simply truncates the minimizer from below.
    """

    def __init__(self, periods, cap, backlog):
        if periods not in (1, 2):
            raise ValueError('This exact solver covers the supplied two-period horizon and its one-period tail')
        self.periods = periods
        self.cap = cap
        self.backlog = backlog
        self.last_cutoff = cap / (backlog + 1)
        self.action_cutoff = cap / (backlog + 2)
        second_mean_cutoff = 2 * self.action_cutoff
        first_mean_cutoff = 2 * self.last_cutoff / (backlog + 2)
        self.stock_tables = {
            1: ((self.last_cutoff, Fraction(0)), (cap, cap)),
            2: ((first_mean_cutoff, Fraction(0)),
                (second_mean_cutoff, self.action_cutoff), (cap, cap)),
        }

    def action(self, remaining, inherited, mean):
        base_stock = next(level for cutoff, level in self.stock_tables[remaining]
                          if mean <= cutoff)
        return max(inherited, base_stock)

    def law(self, remaining, action, mean):
        if remaining == 1 or action >= self.action_cutoff:
            return two_point_law(mean, Fraction(0), self.cap)
        if mean <= self.last_cutoff:
            return two_point_law(mean, Fraction(0), self.last_cutoff)
        return two_point_law(mean, self.last_cutoff, self.cap)

    def serialize_policy(self, first_action):
        return {
            'first_action': str(first_action),
            'state_rules': {
                'first': {'inherited_inventory': 'initial_stock', 'mean': 'common_mean'},
                'later': {'inherited_inventory': 'previous_action - previous_demand',
                          'mean': 'previous_demand'},
                'action': 'max(inherited_inventory, base_stock)',
            },
            'base_stock_table': [
                {'periods_remaining': remaining,
                 'rows': [{'mean_upper_inclusive': str(cutoff), 'base_stock': str(level)}
                          for cutoff, level in self.stock_tables[remaining]]}
                for remaining in range(self.periods, 0, -1)
            ],
            'row_selection': 'Choose the first row whose mean_upper_inclusive is at least the mean.',
        }

    def serialize_laws(self, root_law, last_nodes):
        tables = [
            {'periods_remaining': 1, 'rows': [
                {'condition': {}, 'support_endpoints': ['0', str(self.cap)]},
            ]},
        ]
        if self.periods == 2:
            tables.insert(0, {'periods_remaining': 2, 'rows': [
                {'condition': {'action_gte': str(self.action_cutoff)},
                 'support_endpoints': ['0', str(self.cap)]},
                {'condition': {'action_lt': str(self.action_cutoff),
                               'mean_lte': str(self.last_cutoff)},
                 'support_endpoints': ['0', str(self.last_cutoff)]},
                {'condition': {'action_lt': str(self.action_cutoff),
                               'mean_gt': str(self.last_cutoff)},
                 'support_endpoints': [str(self.last_cutoff), str(self.cap)]},
            ]})
        return {
            'support_tables': tables,
            'probability_rule': 'On endpoints (L,R), use masses (R-mean)/(R-L) and (mean-L)/(R-L); omit zero masses.',
            'realized_tree': [{'history': [], 'atoms': atom_records(root_law)}, *last_nodes],
        }

    def solve(self, initial, mean):
        first_action = self.action(self.periods, initial, mean)
        root_law = self.law(self.periods, first_action, mean)
        expected_cost = Fraction(0)
        last_nodes = []
        for demand, probability in root_law:
            path_expected_cost = cost(first_action, demand, self.backlog)
            if self.periods == 2:
                last_action = self.action(1, first_action - demand, demand)
                last_law = self.law(1, last_action, demand)
                path_expected_cost += sum(mass * cost(last_action, last_demand, self.backlog)
                                          for last_demand, mass in last_law)
                last_nodes.append({'history': [str(demand)], 'action': str(last_action),
                                   'atoms': atom_records(last_law)})
            expected_cost += probability * path_expected_cost
        return {
            'variables': {
                'demand_upper_bound': str(self.cap),
                'common_mean': str(mean),
                'policy': self.serialize_policy(first_action),
                'conditional_laws': self.serialize_laws(root_law, last_nodes),
            },
            'objective_exact': str(expected_cost),
        }


def main():
    if len(sys.argv) != 3:
        raise SystemExit('usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH')
    raw = Path(sys.argv[1]).read_bytes()
    instance = json.loads(raw, parse_float=Fraction)
    periods, cap, mean, initial, backlog = read_primitives(instance)
    solver = ExactPolicy(periods, cap, backlog)
    result = {
        'schema_version': 'benchmark.template.v1',
        'problem_id': 'P0457',
        'instance_sha256': hashlib.sha256(raw).hexdigest(),
        'decisions': solver.solve(initial, mean),
    }
    Path(sys.argv[2]).write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
