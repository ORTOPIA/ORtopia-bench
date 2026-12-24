"""Exact finite-horizon lost-sales DP for integer-valued empirical demand.

The real-order problem has the same optimum as this finite DP:

1. Fix a real policy (including any private randomness) and let S[w] be its
   cumulative supply through week w, inclusive of the receipt. Cumulative
   sales satisfy Q[w] = min(S[w], Q[w-1] + D[w]). Draw a single uniform U
   on [0,1) and round cumulative supply with R(x) = floor(x+U). Monotonicity
   and R(x+n)=R(x)+n for integer n give rounded sales R(Q[w]) by induction.
   End inventory and lost sales are differences of rounded quantities,
   so their means over U equal the original values. Rounded orders are
   differences of rounded cumulative placed orders; they are nonnegative
   and use only information available at placement. The rounded controller
   can simulate the original controller on the same past demand history.

2. Let M be the maximum demand. Given any integer-order controller, release
   at most M of its desired order plus the excess deferred from last week.
   In receipt week, if there is still a deferred balance, the new receipt
   M suffices to meet all demand. Inductively, cumulative sales are the same
   as in the simulated controller: when the remaining deferred balance is
   zero, cumulative receipts (and available inventory) are identical; when
   it is positive, both systems satisfy demand in full. In every week the
   modified system has weakly smaller inventory. Excess at the end can be
   dropped. The deferral operates at placement and needs no future demand.

The first two steps can use full past demand histories for the bound. For
bounded integer actions, Bellman's recursion minimizes even over controllers
with that extra information or private randomization, since demand is iid
and the opening inventory and pipeline determine the transition. Its
minimizing Markov rule therefore also attains the bound in the original
policy class. The assigned instance has zero initial stock and pipeline.
"""

import hashlib
import json
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction
from functools import cache
from pathlib import Path


class TimeLimit(Exception):
    pass


def solve(instance, instance_hash, deadline, publish):
    order_weeks = instance['order_weeks']
    lead = instance['lead_weeks']
    first = instance['first_charged_week']
    last = instance['last_charged_week']
    holding = Fraction(str(instance['costs_cents']['holding_per_unit_week']))
    penalty = Fraction(str(instance['costs_cents']['lost_sale']))
    cost_scale = holding.denominator * penalty.denominator
    hold_units = int(holding * cost_scale)
    lost_units = int(penalty * cost_scale)
    histogram = tuple((demand, count) for demand, count in instance['demand_histogram'] if count)
    assert all(isinstance(demand, int) and demand >= 0 for demand, _ in histogram)
    max_demand = max(demand for demand, _ in histogram)
    total_count = sum(count for _, count in histogram)
    powers = [total_count ** exponent for exponent in range(last + 1)]
    pipeline = tuple(instance['initial_pipeline']) or (0,) * lead
    assert len(pipeline) == lead and lead > 0
    root = (instance['initial_inventory'], *pipeline)
    assert all(isinstance(quantity, int) and quantity >= 0 for quantity in root)

    orders = {}
    last_useful_order = min(order_weeks, last - lead)
    demand_count_sum = sum(demand * count for demand, count in histogram)
    fallback_target = max_demand + (lead * demand_count_sum + total_count - 1) // total_count

    @cache
    def demand_transition(available):
        """Aggregate equally valued next stocks and the scaled stage cost."""
        branches = defaultdict(int)
        weighted_cost = 0
        for demand, count in histogram:
            remainder = available - demand
            ending = max(remainder, 0)
            branches[ending] += count
            weighted_cost += count * (hold_units * ending + lost_units * max(-remainder, 0))
        return tuple(branches.items()), weighted_cost

    @cache
    def bellman(week, available, outstanding):
        """Return optimal scaled numerator with denominator total_count**remaining.

        Available stock already includes this week's fixed receipt. The state
        only needs the outstanding quantities due strictly after this week.
        """
        if time.monotonic() >= deadline:
            raise TimeLimit
        branches, weighted_cost = demand_transition(available)
        paid = weighted_cost * powers[last - week] if week >= first else 0
        if week == last:
            return paid
        best = None
        best_order = 0
        for order in range(max_demand + 1 if week <= last_useful_order else 1):
            receipt, *tail = (*outstanding, order)
            shifted = tuple(tail)
            continuation = sum(count * bellman(week + 1, ending + receipt, shifted)
                               for ending, count in branches)
            if best is None or continuation < best:
                best = continuation
                best_order = order
        if week <= last_useful_order:
            orders[(week, available, outstanding)] = best_order
        return paid + best

    def evaluate_policy(optimum, evaluated_states=0):
        masses = {root: 1}
        held = lost = 0
        rows = []
        for week in range(1, last + 1):
            next_masses = defaultdict(int)
            weekly_held = weekly_lost = 0
            for state, mass in sorted(masses.items()):
                stock, receipt, *outstanding = state
                available = stock + receipt
                if week > last_useful_order:
                    order = 0
                elif optimum is not None:
                    order = orders[(week, available, tuple(outstanding))]
                else:
                    order = min(max_demand, max(0, fallback_target - available - sum(outstanding)))
                if week <= order_weeks:
                    rows.append([week, *state, order])
                for demand, count in histogram:
                    sales = min(available, demand)
                    ending = available - sales
                    branch_mass = count * mass
                    next_masses[(ending, *outstanding, order)] += branch_mass
                    if week >= first:
                        weekly_held += branch_mass * ending
                        weekly_lost += branch_mass * (demand - sales)
            assert sum(next_masses.values()) == powers[week]
            held += weekly_held * powers[last - week]
            lost += weekly_lost * powers[last - week]
            masses = next_masses
        evaluated = held * hold_units + lost * lost_units
        assert optimum is None or evaluated == optimum
        objective = Fraction(evaluated, cost_scale * powers[last])
        relaxation = Fraction(
            (last - first + 1) * min(demand_transition(stock)[1]
                                     for stock in range(max_demand + 1)),
            total_count * cost_scale,
        )
        lower_bound = objective if optimum is not None else relaxation
        assert lower_bound <= objective
        certificate = {
            'status': 'optimal' if optimum is not None else 'feasible',
            'objective_cents_exact': str(objective),
            'lower_bound_cents_exact': str(lower_bound),
            'holding_cost_cents_exact': str(holding * Fraction(held, powers[last])),
            'lost_sale_cost_cents_exact': str(penalty * Fraction(lost, powers[last])),
        }
        if optimum is None:
            certificate['method'] = 'Relaxation allowing arbitrary available stock each charged week'
        else:
            certificate['method'] = 'Exact Bellman recursion plus independent forward probability evaluation'
            certificate['bellman_recurrence'] = (
                'At week w with available stock s and remaining pipeline p, add the charged '
                'expected one-week cost to the minimum over allowed orders of the expected '
                'next-week value. For each histogram demand d, append the order to p, pop '
                'the next receipt r, and pass next available stock max(s-d,0)+r and the '
                'tail pipeline. The value after last_charged_week is zero.'
            )
            certificate['bellman_states'] = evaluated_states
            certificate['integer_action_bound_units'] = max_demand
            certificate['continuous_domain_justification'] = [
                'Round cumulative supply with the same independent uniform shift in every week. '
                'Cumulative sales update by min(cumulative supply, previous cumulative sales plus '
                'integer demand), so the rounding commutes with this update. In expectation it '
                'preserves all inventory and loss costs and yields nonnegative integer orders '
                'without using future demands.',
                'Defer any desired order plus previously deferred quantity in excess of maximum '
                'weekly demand to the next placement week, dropping the final excess. In a week '
                'with positive remaining deferred quantity the capped receipt covers all demand; '
                'otherwise cumulative receipts equal those of the original policy. Thus sales '
                'are unchanged and inventories cannot increase.',
                'The Bellman optimum over the bounded integer actions is a lower bound even for '
                'history-dependent randomized policies with those actions, because demands are '
                'iid. Its minimizing Markov policy attains the same value in the given state space.',
            ]

        return {
            'schema_version': 'benchmark.template.v1',
            'problem_id': 'P0490',
            'instance_sha256': instance_hash,
            'decisions': {
                'type': 'state_action_table',
                'order_weeks': order_weeks,
                'lead_weeks': lead,
                'first_charged_week': first,
                'last_charged_week': last,
                'initial_state': list(root),
                'quantity_unit': 'product units',
                'state_convention': 'stock is before the current receipt; pipeline_due_in_0 is '
                                    'the receipt this week, followed by the future weeks in order. '
                                    'Equivalently, with stock measured after receipt, match on '
                                    'stock + pipeline_due_in_0 and the remaining pipeline columns.',
                'columns': ['week', 'stock', *[f'pipeline_due_in_{offset}' for offset in range(lead)], 'order'],
                'table': rows,
                'post_receipt_lookup': 'For order(week, available_stock, future_pipeline), '
                                       'match the week, the sum of stock and pipeline_due_in_0, '
                                       'and the remaining pipeline columns in order. Matches '
                                       'always agree. The order arrives in week + lead_weeks.',
                'default_order': 0,
                'default_rule': 'Order zero after order_weeks and at unlisted states.',
            },
            'objective': float(objective),
            'objective_units': 'expected cents',
            'certificate': certificate,
        }

    publish(evaluate_policy(None))
    try:
        optimum = bellman(1, root[0] + root[1], root[2:])
    except TimeLimit:
        return
    publish(evaluate_policy(optimum, bellman.cache_info().currsize))


def main():
    start = time.monotonic()
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    reserve = max(0.25, min(5.0, seconds_left * 0.1))
    instance_path, output_path = map(Path, sys.argv[1:])
    raw = instance_path.read_bytes()

    def publish(result):
        temporary = output_path.with_name(f'.{output_path.name}.{os.getpid()}.tmp')
        with temporary.open('w', encoding='utf-8') as output:
            json.dump(result, output, ensure_ascii=False, separators=(',', ':'), allow_nan=False)
            output.write('\n')
        os.replace(temporary, output_path)

    solve(json.loads(raw), hashlib.sha256(raw).hexdigest(), start + seconds_left - reserve, publish)


if __name__ == '__main__':
    main()
