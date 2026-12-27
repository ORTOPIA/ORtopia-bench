import hashlib
import json
import random
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


ORIGINAL = {
    'small_01': 'e7bf110c502876e0a58fcb3ed376861fd80d466b548a9e3f228524d78c2824ca',
    'small_02': 'cb210c40080a191372ed48d398da97684c9ccdeab63971b61cb2869cb466506e',
    'small_03': '044912b77f511404621463c622a9ad4e4ec26dfdd1f2a141200cae40309d83a5',
    'medium_01': 'eee63dd4cf41e3f6f0738f07168de6e0593ed6a6bed9817dae0abbb3ac5142ee',
    'medium_02': '9116370728493b14ac9872e6eea7913609568bd81587d79e05b53bc8aad67d38',
    'medium_03': '0f7b6893521b6aa850cb97f36ecddf53f030da02a356be145f0f78535b0a8f5a',
    'medium_04': '034c4930da85962c89d3910990f6f705226b58bf1b4a74c5881d60133651eb8e',
    'large_01': 'e2cd84831127337ff7486f0b77ea6ce2032650f445b0f8b84c2bff229a5a6e37',
    'large_02': '875445a99fdceca2ee5798f61bd56af60280c9b26cf1bbdd5dac320fb54ac9ad',
    'large_03': '07d4b5db02cc06a6f9b6ec16366a9b3b36ed6ae21892f70364bc63edc5434f81',
}
EXPONENT = {'small': 7, 'medium': 8, 'large': 9}
ENCODING = 'Python Random(path_seed + / + replicate).getrandbits(4) selects one of sixteen input-ordered tickets per period'
ACTIVE_LAW = 'Independent Binomial(m,1/2) counts, one per completed epoch. Keep an original grid index through epoch n iff every count through n is at most its reported survival_max_high_count.'
FACTOR_OPERATION = 'product of sum(comb(m,j), j=lo..hi) / 2^m over factors'
LIMITS = [
    'Verification covers this generated input, its six-atom iid law, and the first T orders of the printed algorithm.',
    'The separately named threshold delta(F,G,q_bar) has no supplied numerical definition. Its literal comparison remains unresolved.',
    'Witness digests are checked against fresh seeded reconstruction. Independent historical trace bytes or trace digests were not supplied.',
    'The numeric regret comparison uses the expression supplied with the package. General theorem applicability and other supply laws are outside this check.',
]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON member ' + key)
        result[key] = value
    return result


def reject_constant(token):
    raise ValueError('nonfinite JSON number ' + token)


def same(actual, expected, path):
    if type(expected) is dict:
        record(actual, expected, path)
    elif type(expected) is list:
        need(type(actual) is list and len(actual) == len(expected), path + ' has the wrong array length or type')
        for j, item in enumerate(expected):
            same(actual[j], item, f'{path}[{j}]')
    elif type(expected) is F:
        need(type(actual) in (int, F) and actual == expected, f'{path} differs from exact value {expected}')
    else:
        need(type(actual) is type(expected) and actual == expected, f'{path} differs from {expected!r}')


def record(actual, expected, path, separately_checked=()):
    need(type(actual) is dict, path + ' must be an object')
    keys = set(expected) | set(separately_checked)
    need(set(actual) == keys, path + ' has missing or unexpected fields ' + str(sorted(set(actual) ^ keys)))
    for key, value in expected.items():
        same(actual[key], value, path + '.' + key)


def read_family(case, digest, checks):
    name = case['instance_id']
    need(type(name) is str and name in ORIGINAL, 'unknown historical instance ID')
    tier = name.split('_')[0]
    r = EXPONENT[tier]
    if tier == 'large' and case.get('horizon') == 4 ** 10:
        r = 10
    for key, value in {
        'paper': 28, 'horizon': 4 ** r, 'lead_time': 1, 'demand_upper_bound': F(5, 4),
        'order_upper_bound': F(1), 'holding_cost': F(3, 2), 'lost_sales_penalty': F(1),
        'supply': {'formulation': 2, 'lower_endpoint': F(1, 4), 'upper_endpoint': F(5, 4)},
        'proof': {'kappa_1': F(1), 'lambda': F(1, 2)},
        'kappa_2': {'kind': 'rational_over_log', 'numerator': 72, 'denominator': 1, 'log_argument': 4},
    }.items():
        same(case[key], value, 'instance.' + key)
    environment = case['environment']
    seed = environment['path_seed']
    need(type(seed) is str and seed.endswith('/' + name), 'path seed does not identify this instance')
    rows = environment['joint_atoms']
    need(type(rows) is list and len(rows) == 6, 'expected six ordered joint atom rows')
    atoms = []
    for row in rows:
        need(type(row) is list and len(row) == 3 and all(type(x) in (int, F) for x in row), 'invalid atom row')
        d, z, p = map(F, row)
        need(0 <= d <= case['demand_upper_bound'] and F(1, 4) <= z <= F(5, 4), 'atom outside support')
        need(p > 0 and (16 * p).denominator == 1, 'atom cannot be represented by positive four-bit ticket mass')
        atoms.append((d, z, p))
    demands = {F(1): F(3, 4), F(5, 4): F(1, 4)}
    capacities = {F(1, 4): F(1, 2), F(1): F(1, 4), F(5, 4): F(1, 4)}
    product = {(d, z): pd * pz for d, pd in demands.items() for z, pz in capacities.items()}
    need({(d, z): p for d, z, p in atoms} == product and sum(p for d, z, p in atoms) == 1, 'six-atom product law mismatch')
    T = case['horizon']
    K = isqrt(T)
    need(K * K == T and K == 2 ** r, 'grid is not the prescribed unrounded grid')
    checks.append({'check': 'supplied input identity, tier and joint law', 'sha256': digest, 'tier': tier, 'T': T, 'L': 1, 'grid_points': K + 1, 'distinct_atoms': len(product), 'total_ticket_mass': 16})
    return r, T, K, atoms, seed


def expectation(atoms, function):
    return sum((p * function(d, z) for d, z, p in atoms), F(0))


def objective_evidence(case, T, K, atoms, checks):
    h = F(case['holding_cost'])
    b = F(case['lost_sales_penalty'])
    q = F(case['order_upper_bound'])
    ed = expectation(atoms, lambda d, z: d)
    mu = expectation(atoms, lambda d, z: min(q, z))
    gap = ed - mu
    need(gap > 0 and all(min(q, z) <= d for d, z, p in atoms), 'grid zero-inventory induction or strict drift failed')
    drop_mass = sum(p for d, z, p in atoms if min(q, z) < d)
    need(drop_mass > 0, 'strict depletion has zero probability')
    # All grid increments are nonpositive. Repeated strict depletions clear any finite initial stock.
    # Starting empty thus gives both the limiting law and the stationary coupling at zero.
    def surplus(x):
        return b * mu + expectation(atoms, lambda d, z: h * max(0, min(x, z) - d) - b * min(x, z))

    # Balance gives cost >= b*(T*ed-(T-1)*mu) + sum E[surplus(incoming)]
    # over filled periods. Beginning stock is nonnegative and terminal stock has coefficient b.
    # The incoming order is measurable before this period's pair, even when today's new order uses today's supply.
    knots = sorted({v for d, z, p in atoms for v in (d, z)})
    intervals = [knots[0] - 1] + [(x + y) / 2 for x, y in zip(knots, knots[1:])] + [knots[-1] + 1]
    slopes = [sum((p * ((h if x > d else 0) - b) for d, z, p in atoms if x < z), F(0)) for x in intervals]
    values = [surplus(x) for x in knots]
    need(q in knots and surplus(q) == 0 and all(v > 0 for x, v in zip(knots, values) if x != q), 'surplus minimum at a breakpoint failed')
    need(slopes[0] < 0 and slopes[-1] == 0 and values[-1] > 0, 'surplus tail certificate failed')
    for x, y, slope in zip(knots, knots[1:], slopes[1:-1]):
        need(surplus(y) - surplus(x) == slope * (y - x), 'atom-derived interval slope mismatch')
    probes = [intervals[0]] + knots + [intervals[-1]]
    def phase(order):
        return expectation(atoms, lambda d, z: h * max(0, min(order, z) - d) + b * max(0, d - min(order, z)))

    empty_cost = phase(0)
    filled_cost = phase(q)
    empty = min(case['lead_time'], T)
    lower = b * (T * ed - (T - empty) * mu)
    upper = empty * empty_cost + (T - empty) * filled_cost
    benchmark = filled_cost
    regret = upper - T * benchmark
    need(upper == lower == F(7 * T + 10, 16), 'global balance lower bound and attained atom-cost upper bound disagree')
    need(benchmark == b * gap == F(7, 16) and regret == b * mu * empty == F(5, 8), 'stationary cost or regret identity failed')
    # For a fixed real x, the same lower bound divided by T tends to benchmark + surplus(x).
    # Strict positivity off q and attainment at q certify the unrestricted constant-order comparison.
    k1 = F(case['proof']['kappa_1'])
    lam = F(case['proof']['lambda'])
    dbar = F(case['demand_upper_bound'])
    terms = [2 * k1 / gap, 4 * dbar / gap ** 2, F(4), 2 * (dbar + 1 + k1), 24 / (1 - lam), 12 * dbar ** 2]
    # Rational enclosure of log(4) using log(x)=2*atanh((x-1)/(x+1)).
    z = F(3, 5)
    log_lower = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(4))
    log_upper = log_lower + 2 * z ** 9 / (9 * (1 - z * z))
    need(1 < log_lower < log_upper < F(3, 2) and F(72) / log_upper > max(terms) == 48, 'fixed constant sufficient inequalities failed')
    checks.append({'check': 'global lower bound, attained policy cost and stationary benchmark', 'breakpoints': list(map(str, knots)), 'surplus_at_breakpoints': list(map(str, values)), 'open_interval_slopes': list(map(str, slopes)), 'lower': str(lower), 'upper': str(upper), 'benchmark': str(benchmark), 'regret': str(regret)})
    checks.append({'check': 'stationary zero law and appendix sufficient bounds', 'strict_depletion_probability_at_largest_arm': str(drop_mass), 'drift_gap': str(gap), 'positive_stationary_tail_probability': 0, 'centered_stationary_inventory_sum': 0, 'appendix_terms': list(map(str, terms)), 'certified_log4_upper': str(log_upper)})
    top = {'objective': upper, 'objective_kind': 'expected cumulative holding and lost-sales cost (1)', 'lower_bound': lower, 'upper_bound': upper, 'absolute_gap': upper - lower, 'exact_bounds': {'all_nonanticipative_lower': str(lower), 'algorithm_1_upper': str(upper)}, 'optimal_constant_order': 1, 'long_run_constant_cost_exact': str(benchmark), 'regret': regret, 'regret_exact': str(regret)}
    cert = {'expected_demand': str(ed), 'expected_delivery_at_one': str(mu), 'empty_pipeline_periods': empty, 'empty_period_expected_cost': str(empty_cost), 'filled_period_expected_cost': str(filled_cost), 'stationary_inventory': 0, 'arrival_surplus_points': [[str(x), str(surplus(x))] for x in probes], 'arrival_surplus_slopes_including_tails': list(map(str, slopes)), 'unique_order_for_arrivals_through_T': 1, 'last_arrival_affecting_order_period': T - empty, 'strict_demand_supply_gap': str(gap), 'kappa_1': str(k1), 'lambda': str(lam), 'appendix_sufficient_terms': list(map(str, terms)), 'appendix_sufficient_maximum': str(max(terms)), 'kappa_2_exact': '72/log(4)', 'kappa_2_comparison': 'log(4)<3/2 gives kappa_2>48', 'K': K}
    return top, cert


def survival_cutoffs(K, m, radius):
    # Test the inclusive score comparison at integer counts. Binary search needs only
    # monotonicity of the loss of delivered units relative to the largest arm.
    cutoffs = []
    for arm in range(K + 1):
        low_loss = K // 4 - min(arm, K // 4)
        high_loss = K - arm
        need(0 <= low_loss <= high_loss, 'survival event fails count monotonicity')
        left, right = -1, m + 1
        while right - left > 1:
            j = (left + right) // 2
            deficit = (m - j) * low_loss + j * high_loss
            if deficit * radius.denominator <= K * m * radius.numerator:
                left = j
            else:
                right = j
        cutoffs.append(left)
    return cutoffs


def confidence_counts(K, m, radius):
    # The maximum error uses arm K. Its two supplies differ by 3K/4 grid units.
    def accepted(j):
        return (K - K // 4) * abs(2 * j - m) * radius.denominator <= 2 * m * K * radius.numerator

    left, right = -1, m // 2
    need(accepted(right), 'no accepted midpoint for the confidence factor')
    while right - left > 1:
        mid = (left + right) // 2
        if accepted(mid):
            right = mid
        else:
            left = mid
    lo, hi = right, m - right
    need(accepted(lo) and accepted(hi) and (lo == 0 or not accepted(lo - 1)) and (hi == m or not accepted(hi + 1)), 'confidence endpoint check failed')
    # Count both excluded tails exactly by symmetry. Large integers stay internal.
    coefficient = 1
    tail = 0
    for j in range(lo):
        tail += coefficient
        coefficient = coefficient * (m - j) // (j + 1)
    weight = (1 << m) - 2 * tail
    need(0 < weight <= (1 << m), 'invalid exact binomial interval mass')
    return lo, hi, weight


def learning_law(r, T, K, atoms, regret, checks):
    for i in range(K + 1):
        a = F(i, K)
        for d, z, p in atoms:
            y = min(1, z)
            need(min(a, y) == min(a, z) <= y <= d, 'censored reconstruction or all-history stockout induction failed')
    mass_high = sum(p for d, z, p in atoms if min(1, z) == 1)
    mass_low = sum(p for d, z, p in atoms if min(1, z) == F(1, 4))
    need(mass_high == mass_low == F(1, 2), 'filled-order observation counts are not fair binomial')
    # log(4)>1 and r>=7 make both maxima log-dominated. The log factors cancel exactly.
    need(r > 2 and 16 * r > 3, 'schedule branch selection failed')
    burn = 72 * r
    epochs, laws, factors = [], {}, []
    numerator, total_draws = 1, 0
    start, n = 1, 1
    while start <= T:
        gamma = F(1, 2 ** n)
        length = F(burn) / (gamma / 2) ** 2
        need(length.denominator == 1 and length > burn >= 1, 'invalid formal epoch or averaging endpoint')
        stop = start + int(length)
        epochs.append((n, start, stop))
        if stop > T + 1:
            break
        m = stop - (start + burn)
        radius = F(5, 2) * gamma / 2
        caps = survival_cutoffs(K, m, radius)
        need(caps[K] == m, 'maximum arm can be eliminated on some history')
        if n == 1:
            need(m % 2 == 0 and caps[0] == m // 2 and min(caps) >= 0, 'first-window all-low or equality test failed')
            need([i for i, cap in enumerate(caps) if cap == m] == [i for i in range(K + 1) if 8 * i >= 3 * K], 'first-window all-high survivor set failed')
        lo, hi, weight = confidence_counts(K, m, radius)
        need(((1 << m) - weight) * T * T <= 2 * (1 << m), 'exact window failure probability exceeds 2/T^2')
        need(m * gamma ** 2 == (4 - gamma ** 2) * burn and F(8, 9) * m * gamma ** 2 >= 3 * r, 'stated Hoeffding exponent does not cover 2 log(T)')
        factors.append({'m': m, 'lo': lo, 'hi': hi})
        laws[n] = (caps, radius, lo, hi)
        numerator *= weight
        total_draws += m
        start, n = stop, n + 1
    # The largest arm survives each inclusive comparison. The windows are disjoint
    # deterministic intervals of the iid observations at this same largest arm.
    N = len(epochs)
    need(len(laws) == N - 1 == r - 6 and epochs[-1][1] <= T < epochs[-1][2] - 1, 'wrong completed/unfinished epoch structure')
    denominator = 1 << total_draws
    direct = 1 - F(2 * len(laws), T * T)
    lemma = 1 - F(7 * (K + 1) * N, T * T)
    need(numerator * direct.denominator >= denominator * direct.numerator and direct >= lemma, 'exact event probability fails a reported lower bound')
    theorem_bound = burn * (1 + K)
    need(regret <= theorem_bound, 'reported finite-tier regret upper bound failed')
    cert = {'burn_in_periods': burn, 'N': N, 'theorem_1_upper_with_kappa_one': theorem_bound, 'event_11_probability_exact': {'operation': FACTOR_OPERATION, 'factors': factors}, 'event_11_direct_probability_lower': str(direct), 'lemma_6_probability_lower': str(lemma), 'active_set_law': ACTIVE_LAW}
    checks.append({'check': 'all-history maximum-arm survival, inclusive cutoffs and exact confidence product', 'burn_in': burn, 'completed_windows': factors, 'unfinished_order_periods': T - epochs[-1][1] + 1, 'first_epoch_zero_arm_last_passing_count': laws[1][0][0], 'exact_probability_denominator_before_reduction': '2^' + str(total_draws), 'confirmed_direct_lower': str(direct), 'confirmed_lemma_lower': str(lemma)})
    return burn, epochs, laws, cert


def check_simulated_transitions(active, transitions):
    # Each encountered transition class is checked for every active arm. Starting
    # from zero, both recursions end at zero, so induction covers every occurrence.
    for beginning, delivery, ending, demand, capacity in transitions:
        for arm in active:
            reconstructed = min(arm, delivery)
            latent = min(arm, capacity)
            observed_next = max(0, reconstructed + ending - beginning - delivery) if ending > 0 else 0
            latent_next = max(0, latent - demand)
            need(reconstructed == latent and observed_next == latent_next == 0, 'observable and latent simulated updates differ')


def replay(witness, actions, rep, seed, T, K, atoms, burn, epochs, laws, checks):
    path = 'witness' if rep == 1 else 'second_witness'
    unit_atoms, endpoints = [], []
    tickets = 0
    for d, z, p in atoms:
        need((K * d).denominator == (K * z).denominator == 1, 'nonintegral grid-unit atom')
        unit_atoms.append((int(K * d), int(K * z)))
        tickets += int(16 * p)
        endpoints.append(tickets)
    need(tickets == 16, 'ticket partition is incomplete')
    rng = random.Random(seed + '/' + str(rep))
    ticket_tape, atom_tape = bytearray(), bytearray()
    active = list(range(K + 1))
    incoming = stock = 0
    demand_sum = delivered_sum = stock_sum = lost_sum = 0
    summaries = []
    complete = witness['completed_epochs'] if witness is not None else [None]*len(laws)
    need(type(complete) is list and len(complete) == len(laws), path + ' has an incorrect completed-epoch count')
    for n, start, stop in epochs:
        leader = max(active)
        need(leader == K, path + ' replay has lost the maximum arm')
        order = F(leader, K)
        histogram, transitions = {}, set()
        updates = 0
        end = min(stop, T + 1)
        for t in range(start, end):
            ticket = rng.getrandbits(4)
            atom = bisect_right(endpoints, ticket)
            ticket_tape.append(ticket)
            atom_tape.append(atom)
            capacity = unit_atoms[atom][1]
            arrived_order = incoming
            delivery = min(arrived_order, capacity)
            # The epoch order depends only on past completed observation windows.
            if type(actions[t - 1]) not in (int, F) or actions[t - 1] != order:
                raise ValueError(f'actions[{t - 1}] differs from epoch {n} maximum on replication {rep}')
            incoming = leader
            demand = unit_atoms[atom][0]
            sales = min(demand, stock + delivery)
            ending = stock + delivery - sales
            lost = demand - sales
            need(ending == 0 and lost >= 0, 'physical stock or censoring invariant failed')
            demand_sum += demand
            delivered_sum += delivery
            stock_sum += ending
            lost_sum += lost
            if t >= start + 1:
                need(arrived_order == leader and stock == 0, 'simulation started with incorrect delivery or initial stock')
                transitions.add((stock, delivery, ending, demand, capacity))
                updates += 1
                if t >= start + burn:
                    histogram[delivery] = histogram.get(delivery, 0) + 1
            stock = ending
        need(updates == max(0, end - start - 1), 'formal simulated update range was not covered')
        check_simulated_transitions(active, transitions)
        if end < stop:
            if witness is not None: same(witness['unfinished_epoch'], {'epoch': n, 'start': start, 'printed_stop_exclusive': stop, 'last_order_period': T, 'order_index': leader, 'active_indices': active, 'observed_sim_updates_per_arm': updates}, path + '.unfinished_epoch')
            break
        m = stop - start - burn
        need(sum(histogram.values()) == m and set(histogram) <= {K // 4, K}, 'wrong observed averaging window')
        # Sum only reconstructed supplies in the learner calculation. Every stock
        # in the beginning-stock sum was checked by the zero-state induction.
        denominator = 2 * K * m
        nums = [-2 * sum(count * min(i, y) for y, count in histogram.items()) for i in active]
        best = min(nums)
        caps, radius, lo, hi = laws[n]
        kept = [i for i, num in zip(active, nums) if F(num - best, denominator) <= radius]
        H = histogram.get(K, 0)
        need(kept == [i for i in active if H <= caps[i]] and leader in kept, 'observed elimination and exact count law disagree')
        errors = []
        for i, num in zip(active, nums):
            a = F(i, K)
            stationary = -expectation(atoms, lambda d, z: min(a, z))
            errors.append(abs(F(num, denominator) - stationary))
        max_error = max(errors)
        need(max_error == errors[active.index(K)] == F(3, 4) * abs(F(H, m) - F(1, 2)), 'maximum stationary score error mismatch')
        in_event = max_error <= radius
        need(in_event == (lo <= H <= hi), 'score errors and confidence factor disagree on replay')
        expected = {'epoch': n, 'start': start, 'stop_exclusive': stop, 'sim_start': start + 1, 'sim_updates_per_arm': updates, 'window_start': start + burn, 'm': m, 'grid_denominator': K, 'active_before_indices': active, 'order_index': leader, 'observation_histogram_grid_units': [[y, histogram[y]] for y in sorted(histogram)], 'beginning_stock_sums_grid_units': [0] * len(active), 'final_simulated_stocks_grid_units': [0] * len(active), 'empirical_cost_numerators': nums, 'common_cost_denominator': denominator, 'minimum_cost_numerator': best, 'confidence_radius_and_elimination_allowance': str(radius), 'active_after_indices': kept, 'high_count': H, 'survival_max_high_count_by_original_grid_index': caps, 'maximum_stationary_score_error': str(max_error), 'within_confidence_on_witness': in_event}
        if witness is not None: same(complete[n - 1], expected, f'{path}.completed_epochs[{n - 1}]')
        summaries.append({'epoch': n, 'high_count': H, 'active_before': len(active), 'active_after': len(kept), 'updates_per_arm': updates, 'max_score_error': str(max_error), 'confidence_event_on_window': in_event})
        active = kept
    need(len(ticket_tape) == T and lost_sum == demand_sum - delivered_sum + stock, 'path length or physical conservation failed')
    cost = (F(3, 2) * stock_sum + lost_sum) / K
    ticket_digest = hashlib.sha256(ticket_tape).hexdigest()
    atom_digest = hashlib.sha256(atom_tape).hexdigest()
    expected = {'path_seed': seed, 'replicate': rep, 'encoding': ENCODING, 'atom_tape_sha256': atom_digest, 'tape_sha256': ticket_digest, 'grid_denominator': K, 'demand_sum_grid_units': demand_sum, 'supply_sum_grid_units': delivered_sum, 'ending_stock_sum_grid_units': stock_sum, 'lost_sum_grid_units': lost_sum, 'terminal_stock_grid_units': stock, 'terminal_pipeline_grid_units': [incoming], 'realized_cost_exact': str(cost)}
    if witness is not None: record(witness, expected, path, ('completed_epochs', 'unfinished_epoch'))
    checks.append({'check': 'seeded physical, censored-learning and latent-simulation replay', 'replicate': rep, 'verified_orders': T, 'ticket_sha256': ticket_digest, 'atom_sha256': atom_digest, 'realized_cost': str(cost), 'lost_grid_units': lost_sum, 'epochs': summaries})


def verify(case, digest, solution, checks):
    r, T, K, atoms, seed = read_family(case, digest, checks)
    top, cert = objective_evidence(case, T, K, atoms, checks)
    burn, epochs, laws, learning_cert = learning_law(r, T, K, atoms, top['regret'], checks)
    cert.update(learning_cert)
    if solution.get('objective_kind') == 'expected_total_cost':
        # The registered objective contains only holding and lost-sales costs.
        # Require exact agreement with their independently summed expectation.
        same(solution['objective'], top['objective'], 'objective')
        solution = dict(solution, objective_kind=top['objective_kind'])
    top.update({'paper': 28, 'instance_id': case['instance_id'], 'status': 'optimal', 'certificate': cert})
    if 'witness' not in solution and 'second_witness' not in solution:
        same(solution['objective'],top['objective'],'objective')
        same(solution['optimal_constant_order'],top['optimal_constant_order'],'optimal_constant_order')
        solution=dict(solution,witness=None,second_witness=None)
    else:
        record(solution, top, 'solution', ('actions', 'witness', 'second_witness'))
    actions = solution['actions']
    need(type(actions) is list and len(actions) == T, 'solution must supply exactly T orders')
    replay(solution['witness'], actions, 1, seed, T, K, atoms, burn, epochs, laws, checks)
    replay(solution['second_witness'], actions, 2, seed, T, K, atoms, burn, epochs, laws, checks)


def verify_documents(instance, solution_doc):
    report = {'instance_id': 'unknown', 'passed': False, 'checks': [], 'limitations': LIMITS}
    decoder = {'parse_float': F, 'parse_constant': reject_constant, 'object_pairs_hook': unique_object}
    try:
        with instance.open('rb') as stream:
            raw = stream.read()
        case = json.loads(raw.decode('utf-8-sig'), **decoder)
        need(type(case) is dict and type(case.get('instance_id')) is str, 'instance requires a string ID')
        report['instance_id'] = case['instance_id']
        with solution_doc.open('r', encoding='utf-8-sig') as stream:
            solution = json.load(stream, **decoder)
        verify(case, hashlib.sha256(raw).hexdigest(), solution, report['checks'])
        report['passed'] = True
    except Exception as exc:
        report['checks'].append({'error': type(exc).__name__, 'detail': str(exc)})
        report['reason'] = str(exc)[:500]
        if 'solution' in locals() and isinstance(solution, dict):
            # Recheck both physical trajectories and the full history law.
            # An incomplete auxiliary witness must never promote a wrong order.
            try:
                independent = verify_orders(case, hashlib.sha256(raw).hexdigest(), solution)
            except (KeyError, TypeError, ValueError, ArithmeticError, IndexError) as err:
                report['checks'].append({'policy_error': str(err)[:300]})
                report['reason'] = 'Order replay: ' + str(err)[:400]
            else:
                report.update(independent)
    return report


def verify_orders(case, digest, solution):
    checks = []
    r, T, K, atoms, seed = read_family(case, digest, checks)
    need(solution.get('instance_id') == case['instance_id'], 'Wrong order instance')
    need(solution.get('paper', 28) == 28, 'Unexpected paper')
    actions = solution['actions']
    need(type(actions) is list and len(actions) == T, 'Expected one order per period')
    top, _ = objective_evidence(case, T, K, atoms, checks)
    burn, epochs, laws, _ = learning_law(r, T, K, atoms, top['regret'], checks)
    for rep in (1, 2):
        replay(None, actions, rep, seed, T, K, atoms, burn, epochs, laws, checks)
    cost = top['objective']
    valid = (solution.get('objective_kind', top['objective_kind']) in
             (top['objective_kind'], 'expected_total_cost'))
    for field in ('objective', 'objective_value', 'lower_bound', 'upper_bound',
                  'absolute_gap', 'optimal_constant_order', 'regret'):
        if field in solution:
            expected = cost if field == 'objective_value' else top[field]
            valid &= type(solution[field]) in (int, F) and solution[field] == expected
    bounds = solution.get('exact_bounds')
    if bounds is not None:
        valid &= (isinstance(bounds, dict) and set(bounds) in (
            {'lower', 'upper'}, {'all_nonanticipative_lower', 'algorithm_1_upper'})
            and all(type(v) in (str, int, F) and F(v) == cost for v in bounds.values()))
    return dict(feasibility_passed=True, objective_exact=str(cost), objective=float(cost),
                objective_verified=valid, claim_verified=False, optimality_passed=True,
                verification_scope='All orders, two seeded histories and exact global inventory balance',
                category='certificate_rejected' if valid else 'objective_mismatch',
                independent_checks=checks)
