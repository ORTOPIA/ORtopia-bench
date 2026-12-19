import argparse
import hashlib
import random
import json
from collections import Counter, deque
from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def number(value):
    # Used only for dyadic outputs exactly representable on the three input tiers.
    value = F(value)
    return value.numerator if value.denominator == 1 else float(value)


def read_family(case):
    T = case['horizon']
    L = case['lead_time']
    require(case['paper'] == 28 and type(T) is int and T in (4**7, 4**8, 4**9, 4**10) and L == 1,
            'Unsupported paper, horizon or lead time')
    K = isqrt(T)
    r = K.bit_length() - 1
    require(T == 4 ** r and K == 2 ** r, 'Nonintegral schedule')
    require(case['supply'] == {'formulation': 2, 'lower_endpoint': F(1, 4),
                               'upper_endpoint': F(5, 4)}, 'Unsupported supply')
    require(case['holding_cost'] == F(3, 2) and case['lost_sales_penalty'] == 1
            and case['order_upper_bound'] == 1 and case['demand_upper_bound'] == F(5, 4),
            'Unsupported costs or bounds')
    require(case['kappa_2'] == {'kind': 'rational_over_log', 'numerator': 72,
                                'denominator': 1, 'log_argument': 4}, 'Unsupported kappa_2')
    require(case['proof'] == {'kappa_1': 1, 'lambda': F(1, 2)}, 'Unsupported proof constants')
    atoms = [tuple(F(x) for x in row) for row in case['environment']['joint_atoms']]
    demand = {F(1): F(3, 4), F(5, 4): F(1, 4)}
    capacity = {F(1, 4): F(1, 2), F(1): F(1, 4), F(5, 4): F(1, 4)}
    product = {(d, z): pd * pz for d, pd in demand.items() for z, pz in capacity.items()}
    actual = Counter()
    for d, z, p in atoms:
        require(p > 0 and (16 * p).denominator == 1, 'Invalid atom mass')
        actual[d, z] += p
    require(dict(actual) == product and sum(actual.values()) == 1, 'Unsupported joint law')
    require(all(min(1, z) <= d for d, z, p in atoms), 'Zero-inventory certificate failed')
    return T, L, K, 72 * r, atoms


class Epoch:
    # Quantities and inventories are integers in units of 1/K.
    def __init__(self, n, start, L, K, burn, h, b, active):
        self.n = n
        self.start = start
        self.sim_start = start + L
        self.window = start + burn
        self.stop = start + burn * 4 ** (n + 1)
        self.K = K
        self.h = h
        self.b = b
        self.active = active
        self.leader = max(active)
        self.radius = (h + b) / 2 ** (n + 1)
        self.stock = None  # Shared representation of an all-zero vector.
        self.stock_sums = [0] * len(active)
        self.deliveries = Counter()
        self.sim_steps = 0

    def observe(self, t, beginning, delivery, ending):
        if t < self.sim_start:
            return
        if t == self.sim_start and beginning:
            self.stock = [beginning] * len(self.active)
        if t >= self.window:
            self.deliveries[delivery] += 1
            if self.stock is not None:
                for j, stock in enumerate(self.stock):
                    self.stock_sums[j] += stock
        if ending == 0:
            self.stock = None
        else:
            if self.stock is None:
                self.stock = [0] * len(self.active)
            adjustment = ending - beginning - delivery
            for j, arm in enumerate(self.active):
                self.stock[j] = max(0, self.stock[j] + min(arm, delivery) + adjustment)
        self.sim_steps += 1

    def eliminate(self):
        m = self.stop - self.window
        require(sum(self.deliveries.values()) == m and self.sim_steps == self.stop - self.sim_start,
                'Incomplete feedback window')
        scale = self.h.denominator * self.b.denominator
        hold = int(scale * self.h)
        penalty = int(scale * self.b)
        denominator = scale * self.K * m
        scores = []
        for arm, stock_sum in zip(self.active, self.stock_sums):
            supply_sum = sum(count * min(arm, y) for y, count in self.deliveries.items())
            scores.append(hold * stock_sum - penalty * supply_sum)
        best = min(scores)
        kept = [arm for arm, score in zip(self.active, scores)
                if (score - best) * self.radius.denominator <= denominator * self.radius.numerator]
        report = {
            'epoch': self.n, 'start': self.start, 'stop_exclusive': self.stop,
            'sim_start': self.sim_start, 'sim_updates_per_arm': self.sim_steps,
            'window_start': self.window, 'm': m, 'grid_denominator': self.K,
            'active_before_indices': self.active, 'order_index': self.leader,
            'observation_histogram_grid_units': sorted(self.deliveries.items()),
            'beginning_stock_sums_grid_units': self.stock_sums,
            'final_simulated_stocks_grid_units': self.stock or [0] * len(self.active),
            'empirical_cost_numerators': scores, 'common_cost_denominator': denominator,
            'minimum_cost_numerator': best, 'confidence_radius_and_elimination_allowance': str(self.radius),
            'active_after_indices': kept,
        }
        return kept, report


def certify_window(epoch, report):
    # Evaluator-only law for every possible observation history of this family.
    K = epoch.K
    m = report['m']
    radius = epoch.radius
    require(epoch.leader == K and set(epoch.deliveries) <= {K // 4, K},
            'Largest-arm delivery certificate failed')
    H = epoch.deliveries[K]
    max_counts = []
    for i in range(K + 1):
        low_delivery = min(i, K // 4)
        intercept = K // 4 - low_delivery
        slope = 3 * K // 4 - i + low_delivery
        budget = K * radius / epoch.b - intercept
        if slope == 0:
            cap = m if budget >= 0 else -1
        else:
            cap = max(-1, min(m, floor(m * budget / slope)))
        max_counts.append(cap)
    implied = [i for i in epoch.active if H <= max_counts[i]]
    require(implied == report['active_after_indices'], 'Observation and count eliminations disagree')
    tolerance = radius / (epoch.b * F(3, 4))
    lo = max(0, ceil(m * (F(1, 2) - tolerance)))
    hi = min(m, floor(m * (F(1, 2) + tolerance)))
    errors = []
    for i, num in zip(epoch.active, report['empirical_cost_numerators']):
        low = min(i, K // 4)
        empirical = F(num, report['common_cost_denominator'])
        require(empirical == -epoch.b * F(low * m + (i - low) * H, m * K),
                'Closed score disagrees with censored recursion')
        stationary = -epoch.b * F(low + i, 2 * K)
        errors.append(abs(empirical - stationary))
    largest_error = epoch.b * F(3, 4) * abs(F(H, m) - F(1, 2))
    require(max(errors) == largest_error and (largest_error <= radius) == (lo <= H <= hi),
            'Confidence certificate disagrees with scores')
    report.update({'high_count': H, 'survival_max_high_count_by_original_grid_index': max_counts,
                   'maximum_stationary_score_error': str(largest_error),
                   'within_confidence_on_witness': lo <= H <= hi})
    return {'m': m, 'lo': lo, 'hi': hi}


def replay(T, L, K, burn, h, b, atoms, seed, replicate):
    outcomes = []
    for d, z, p in atoms:
        outcomes.extend([(int(K * d), int(K * z))] * int(16 * p))
    require(len(outcomes) == 16, 'Witness atom partition failed')
    random_stream = random.Random(seed + '/' + str(replicate))
    atom_tickets = [j for j, (_, _, p) in enumerate(atoms) for _ in range(int(16 * p))]
    tape = bytes(random_stream.getrandbits(4) for _ in range(T))
    atom_tape = bytes(atom_tickets[ticket] for ticket in tape)
    pipe = deque([0] * L)
    inventory = 0
    demand_sum = supply_sum = ending_sum = lost_sum = 0
    actions, reports, factors = [], [], []
    active = list(range(K + 1))
    start, n = 1, 1
    partial = None
    while start <= T:
        epoch = Epoch(n, start, L, K, burn, h, b, active)
        end = min(T + 1, epoch.stop)
        actions.extend([number(F(epoch.leader, K))] * (end - start))
        for t in range(start, end):
            index = tape[t - 1]
            d, z = outcomes[index]
            incoming = pipe.popleft()
            y = min(incoming, z)
            pipe.append(epoch.leader)
            net = inventory + y - d
            after = max(0, net)
            lost_sum += max(0, -net)
            ending_sum += after
            demand_sum += d
            supply_sum += y
            epoch.observe(t, inventory, y, after)
            inventory = after
        if end < epoch.stop:
            partial = {'epoch': n, 'start': start, 'printed_stop_exclusive': epoch.stop,
                       'last_order_period': T, 'order_index': epoch.leader,
                       'active_indices': active, 'observed_sim_updates_per_arm': epoch.sim_steps}
            break
        active, report = epoch.eliminate()
        factors.append(certify_window(epoch, report))
        reports.append(report)
        start, n = epoch.stop, n + 1
    require(len(actions) == T and ending_sum == 0 and all(q == 1 for q in actions),
            'History disagrees with all-history action certificate')
    require(lost_sum == demand_sum - supply_sum + inventory, 'Physical balance failed')
    witness = {'path_seed': seed, 'replicate': replicate, 'encoding': 'Python Random(path_seed + / + replicate).getrandbits(4) selects one of sixteen input-ordered tickets per period', 'atom_tape_sha256': hashlib.sha256(atom_tape).hexdigest(),
               'tape_sha256': hashlib.sha256(tape).hexdigest(), 'grid_denominator': K,
               'demand_sum_grid_units': demand_sum, 'supply_sum_grid_units': supply_sum,
               'ending_stock_sum_grid_units': ending_sum, 'lost_sum_grid_units': lost_sum,
               'terminal_stock_grid_units': inventory, 'terminal_pipeline_grid_units': list(pipe),
               'realized_cost_exact': str((h * ending_sum + b * lost_sum) / K),
               'completed_epochs': reports, 'unfinished_epoch': partial}
    return actions, witness, factors


def solve(case, instance_id):
    T, L, K, burn, atoms = read_family(case)
    h, b = F(case['holding_cost']), F(case['lost_sales_penalty'])
    mean_d = sum(p * d for d, z, p in atoms)
    mean_y = sum(p * min(1, z) for d, z, p in atoms)
    drift_gap = mean_d - mean_y
    benchmark = b * drift_gap
    empty = min(L, T)
    lower = b * (T * mean_d - (T - empty) * mean_y)

    def phase_cost(order):
        total = F(0)
        for d, z, p in atoms:
            net = min(order, z) - d
            total += p * (h * max(0, net) + b * max(0, -net))
        return total

    upper = empty * phase_cost(0) + (T - empty) * phase_cost(1)
    require(upper == lower, 'Global lower and policy upper bounds disagree')
    # The breakpoints of every positive part and capacity truncation lie among
    # 1/4, 1 and 5/4. One extra point on each side determines both affine tails.
    probes = [F(-3, 4), F(1, 4), F(1), F(5, 4), F(9, 4)]
    surplus = []
    for x in probes:
        s = sum(p * min(x, z) for d, z, p in atoms)
        j = sum(p * max(0, min(x, z) - d) for d, z, p in atoms)
        surplus.append(b * (mean_y - s) + h * j)
    slopes = [(v - u) / (y - x) for x, y, u, v in zip(probes, probes[1:], surplus, surplus[1:])]
    require(surplus[2] == 0 and slopes == [-1, F(-1, 2), F(1, 32), 0],
            'Global arrival surplus certificate failed')
    k1 = F(case['proof']['kappa_1'])
    lam = F(case['proof']['lambda'])
    dbar = F(case['demand_upper_bound'])
    sufficient = [2 * k1 / drift_gap, 4 * dbar / drift_gap ** 2, F(4),
                  2 * (dbar + 1 + k1), 24 / (1 - lam), 12 * dbar ** 2]
    require(max(sufficient) == 48 and 72 / F(3, 2) >= max(sufficient),
            'Appendix sufficient bound failed')
    actions, witness, factors = replay(T, L, K, burn, h, b, atoms, case['environment']['path_seed'], 1)
    second_actions, second_witness, second_factors = replay(T, L, K, burn, h, b, atoms, case['environment']['path_seed'], 2)
    require(actions == second_actions and factors == second_factors, 'All-history action or confidence certificate disagrees across replications')
    N = len(factors) + int(witness['unfinished_epoch'] is not None)
    regret = upper - T * benchmark
    theorem_bound = burn * (L + K)
    require(regret == b * mean_y * empty and regret <= theorem_bound, 'Regret identity failed')
    return {
        'paper': 28, 'instance_id': instance_id, 'status': 'optimal',
        'actions': actions, 'objective': number(upper), 'objective_kind': 'expected cumulative holding and lost-sales cost (1)',
        'lower_bound': number(lower), 'upper_bound': number(upper), 'absolute_gap': number(upper - lower),
        'exact_bounds': {'all_nonanticipative_lower': str(lower), 'algorithm_1_upper': str(upper)},
        'optimal_constant_order': 1, 'long_run_constant_cost_exact': str(benchmark),
        'regret': number(regret), 'regret_exact': str(regret),
        'certificate': {
            'expected_demand': str(mean_d), 'expected_delivery_at_one': str(mean_y),
            'empty_pipeline_periods': empty, 'empty_period_expected_cost': str(phase_cost(0)),
            'filled_period_expected_cost': str(phase_cost(1)), 'stationary_inventory': 0,
            'arrival_surplus_points': [[str(x), str(y)] for x, y in zip(probes, surplus)],
            'arrival_surplus_slopes_including_tails': [str(v) for v in slopes],
            'unique_order_for_arrivals_through_T': 1, 'last_arrival_affecting_order_period': T - empty,
            'strict_demand_supply_gap': str(drift_gap), 'kappa_1': str(k1), 'lambda': str(lam),
            'appendix_sufficient_terms': [str(v) for v in sufficient],
            'appendix_sufficient_maximum': str(max(sufficient)), 'kappa_2_exact': '72/log(4)',
            'kappa_2_comparison': 'log(4)<3/2 gives kappa_2>48',
            'K': K, 'burn_in_periods': burn, 'N': N,
            'theorem_1_upper_with_kappa_one': theorem_bound,
            'event_11_probability_exact': {'operation': 'product of sum(comb(m,j), j=lo..hi) / 2^m over factors',
                                           'factors': factors},
            'event_11_direct_probability_lower': str(1 - F(2 * len(factors), T * T)),
            'lemma_6_probability_lower': str(1 - F(7 * (K + 1) * N, T * T)),
            'active_set_law': 'Independent Binomial(m,1/2) counts, one per completed epoch. Keep an original grid index through epoch n iff every count through n is at most its reported survival_max_high_count.'},
        'witness': witness, 'second_witness': second_witness,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    with args.instance.open(encoding='utf-8-sig') as stream:
        case = json.load(stream, parse_float=F)
    instance_id = case.get('instance_id', args.instance.stem)
    result = solve(case, instance_id)
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(result, stream, separators=(',', ':'), allow_nan=False)
        stream.write('\n')


if __name__ == '__main__':
    main()
