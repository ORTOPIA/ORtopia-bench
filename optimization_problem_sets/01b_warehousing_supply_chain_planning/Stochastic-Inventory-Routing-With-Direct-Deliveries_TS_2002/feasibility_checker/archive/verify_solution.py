import json
from decimal import Decimal
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from pathlib import Path


LIMIT = 64 * 1024 * 1024
VERSION = 'paper36-rational-enumeration-1'
ENCODING = 'Integers are JSON integers. Nonintegral exact results use numerator/denominator strings.'
GUIDE = ('Indices start at zero. Interpolate profile scores between consecutive vertices for any feasible continuous delivery. '
         'Local Q comparisons include the infinite-horizon continuation. System Q comparisons include alpha times the zero-state knapsack value. '
         'Each comparison covers all vehicle splits of the same total counts. At a fixed policy the unique stationary system law is concentrated at state 0. '
         'Stationary exceptional rows and finite-sample reduced transition rows are reported separately.')
LIMITATIONS = [
    'This check covers one supplied instance from the three frozen affine reset-demand recipes and its three recorded policy updates.',
    'Replay establishes consistency with a policy fixed before each demand draw. Implementation provenance, elapsed time, peak memory, and batch-generation history cannot be inferred from these records.',
    'The logical dimensions describe the historical formulation. Optimality of the system policy uses the proved zero successor on this family.'
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON key ' + key[:80])
        result[key] = value
    return result


def invalid_constant(token):
    raise ValueError('nonfinite JSON constant ' + token)


def read_json(path, budget):
    with path.open('rb') as stream:
        raw = stream.read(budget + 1)
    require(len(raw) <= budget, 'combined instance and solution exceed 64 MiB')
    value = json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid_constant, parse_float=Decimal)
    require(type(value) is dict, 'expected a JSON object')
    return value, len(raw)


def same(actual, expected, path, wire=True):
    # The solver serializes every nonintegral rational as a reduced fraction string.
    if isinstance(expected, F):
        if not wire:
            require(type(actual) in (int, Decimal) and actual == expected, path + ' numeric mismatch, expected ' + str(expected))
            return
        expected = expected.numerator if expected.denominator == 1 else str(expected)
    if isinstance(expected, dict):
        require(type(actual) is dict and actual.keys() == expected.keys(), path + ' field set mismatch')
        for key, value in expected.items():
            same(actual[key], value, path + '.' + key, wire)
    elif isinstance(expected, (tuple, list)):
        require(type(actual) is list and len(actual) == len(expected), path + ' array length/type mismatch')
        for index, value in enumerate(expected):
            same(actual[index], value, path + '[' + str(index) + ']', wire)
    else:
        require(type(actual) is type(expected) and actual == expected, path + ' mismatch, expected ' + str(expected)[:180])


def number(value, allowed, label):
    require(type(value) in (int, Decimal), label + ' must be a JSON number')
    for candidate in allowed:
        if value == candidate:
            return F(candidate)
    raise ValueError(label + ' outside the frozen recipe')


def vector(values, n, allowed, label):
    require(type(values) is list and len(values) == n, label + ' length mismatch')
    return [number(value, allowed, label) for value in values]


def zero_action(s, n, m):
    return dict(state_id=s, visit_counts=[[0] * m for _ in range(n)], deliveries=[[0] * m for _ in range(n)])


def expect_instance(data):
    recipes = {f'paper36_{tier}_{i:02d}': n for tier, n, count in [('small', 2, 3), ('medium', 3, 4), ('large', 4, 3)] for i in range(1, count + 1)}
    ident = data['instance_id']
    require(type(ident) is str and ident in recipes, 'unknown frozen instance ID')
    n, m = recipes[ident], 2
    caps = vector(data['customer_capacity'], n, range(1, 5), 'customer capacity')
    cv = number(data['vehicle_capacity'], range(1, 4), 'vehicle capacity')
    work = number(data['work_time'], [F(1, 2)], 'work time')
    times = vector(data['trip_duration'], n, [F(1, 4)], 'trip duration')
    alpha = number(data['discount'], [F(1, 2), F(3, 4), F(7, 8)], 'discount')
    cost = vector(data['visit_cost'], n, [F(k, 2) for k in range(1, 5)], 'visit cost')
    domains = {'delivery': range(1, 6), 'holding': [F(k, 4) for k in range(1, 5)], 'shortage': range(1, 9)}
    slopes, functions = {}, {}
    for name, allowed in domains.items():
        curves = data['reward_functions'][name]
        require(type(curves) is list and len(curves) == n, name + ' function count')
        slopes[name] = [number(curve['tail_slope'], allowed, name + ' slope') for curve in curves]
        functions[name] = [dict(knots=[F(0)], values=[F(0)], tail_slope=a) for a in slopes[name]]
    seed = data['algorithm']['controls']['seed']
    require(type(seed) is int and 0 <= seed < 2**32, 'invalid replay seed')
    if ident in ('paper36_small_01', 'paper36_small_03'):
        first = ident.endswith('_01')
        require(caps == ([2, 3] if first else [3, 3]) and cv == (2 if first else 1), 'reference capacity mismatch')
        require(alpha == F(3, 4) and cost == [1, 1] and slopes == dict(delivery=[3, 4], holding=[F(1, 2)] * 2, shortage=[5, 6]), 'reference economic parameters mismatch')
        require(not first or seed == 1, 'small_01 replay seed mismatch')
    bounds = [m * work // t for t in times]
    states = list(product(*[(F(0), c) for c in caps]))
    atoms = [caps, [c + 1 for c in caps]]
    masses = [F(1, 2), F(1, 2)]
    demand = dict(support=atoms, probability=masses)
    marg = []
    for i in range(n):
        law = {}
        for atom, mass in zip(atoms, masses):
            law[atom[i]] = law.get(atom[i], 0) + mass
        levels = sorted(law)
        require(min(levels) >= caps[i] and sum(law.values()) == 1, 'reset proof failed')
        marg.append(dict(support=levels, probability=[law[u] for u in levels]))
    S = len(states)
    kernel = [dict(state_id=s, next_state_id=0, probability=F(1)) for s in range(S)]
    controls = dict(iterations=3, simulation_transitions=[32] * 3, seed=seed, rng='lcg32_inverse_cdf', state_reset='initial_state_each_iteration', estimator_reset='initial_tables_each_iteration', validation_tolerance=F(1, 10**8))
    priors = {}
    for name, field in [('initial_weights', 'weight'), ('initial_probabilities', 'probability')]:
        priors[name] = [[{'inventory': x, 'visits': k, field: F(1) if field == 'weight' else F(1, b + 1)} for x in (F(0), c) for k in range(b + 1)] for c, b in zip(caps, bounds)]
    idle = [zero_action(s, n, m) for s in range(S)]
    pooled = [v for v in product(*(range(b + 1) for b in bounds)) if sum(t * k for t, k in zip(times, v)) <= m * work]
    H = sum(2 * (b + 1) for b in bounds)
    K = S * sum(b + 1 for b in bounds)
    V = 8 * H + K + S * n + S * (2 * n * m + 7 * n)
    C = 7 * H + S * (2 * n + 1) + S * (m + n * m + 7 * n)
    slots = 3 * (2 * S * len(pooled) + 32 * (4 + 3 * n) + 32 * H + 100 * n * S) + 100 * H
    projected = 65536 + 256 * slots
    size = dict(states=S, local_states=H, knapsack_selectors=K, logical_variables=V, logical_constraints=C, projected_serialized_bytes=projected, projected_working_bytes=4 * projected + 4 * 1024**2)
    domain = dict(mode='full_day_direct_routes', day_length=F(1), customer_windows=[[F(0), F(1)] for _ in caps], additional_restrictions=[])
    expected = dict(instance_id=ident, N=n, M=m, vehicle_capacity=cv, customer_capacity=caps, trip_duration=times, work_time=work, discount=alpha, visit_cost=cost, demand=demand, inventory_states=states, reward_functions=functions, system_itinerary_domain=domain, estimation=priors, simulation=dict(initial_state=[F(0)] * n), algorithm=dict(initial_policy=idle, controls=controls), derived=dict(trip_bounds=bounds, demand_marginals=marg, Q=kernel), size_plan=size)
    same(data, expected, 'instance', wire=False)
    return dict(id=ident, n=n, m=m, caps=caps, cv=cv, work=work, times=times, alpha=alpha, cost=cost, slopes=slopes, B=bounds, states=states, atoms=atoms, masses=masses, demand=demand, marg=marg, kernel=kernel, controls=controls, idle=idle, pooled=pooled, size=size)


def components(a, i, x, j, d, system):
    r, h, p = (a['slopes'][name][i] for name in ('delivery', 'holding', 'shortage'))
    stock = x + d
    law = a['marg'][i]
    losses = []
    for u, mass in zip(law['support'], law['probability']):
        short = max(0, u - stock)
        losses.append((u, mass, short, p * short))
    penalty = sum(mass * price for _, mass, _, price in losses)
    holding = h * (stock if system else x)
    transport = j * a['cost'][i]
    return dict(delivery_reward=r * d, visit_cost=transport, holding=holding, expected_shortage_penalty=penalty, demand_mass_shortage_penalty=losses, reward=r * d - transport - holding - penalty)


def continuous_bounds(a):
    # Every shortage argument stays nonnegative over the whole feasible interval.
    # The positive slope therefore certifies its right endpoint as the unique optimum.
    profiles, local, system, bounds = [], [], [], []
    for i, cap in enumerate(a['caps']):
        b = a['B'][i]
        r, h, p = (a['slopes'][name][i] for name in ('delivery', 'holding', 'shortage'))
        absolute = [r * cap, h * cap, p * max(a['marg'][i]['support']), b * abs(a['cost'][i])]
        G = sum(absolute)
        bounds.append(G)
        profile = dict(available_counts=list(range(b + 1)), absolute_bound_terms=absolute, stage_absolute_bound=G)
        for is_system, tables, label in [(False, local, 'local'), (True, system, 'system')]:
            gradient = r + p - (h if is_system else 0)
            require(gradient > 0, 'continuous upper bound needs a positive fixed-count slope')
            table, rows = {}, []
            for x in (F(0), cap):
                for j in range(b + 1):
                    d = min(cap - x, a['cv'] * j)
                    start = components(a, i, x, j, 0, is_system)['reward']
                    best = start + gradient * d
                    require(best == components(a, i, x, j, d, is_system)['reward'], 'affine endpoint identity failed')
                    require(max(abs(start), abs(best)) <= G, 'absolute reward bound failed')
                    table[x, j] = best, d
                    vertices = [0, d] if d else [0]
                    rows.append(dict(inventory=x, visits=j, interval=[0, d], vertices=vertices, stage_scores=[start + gradient * z for z in vertices], best=best, delivery=d))
            profile[label] = rows
            tables.append(table)
        profiles.append(profile)
    return profiles, local, system, bounds


def vehicle_matrices(a):
    # Generate actual route lists on one vehicle. Customer ordering suffices for full-day windows.
    n = a['n']
    columns = []
    for count in range(a['work'] // min(a['times']) + 1):
        for route in combinations_with_replacement(range(n), count):
            if sum(a['times'][i] for i in route) <= a['work']:
                columns.append(tuple(route.count(i) for i in range(n)))
    groups = {}
    for fleet in product(columns, repeat=a['m']):
        matrix = tuple(zip(*fleet))
        total = tuple(map(sum, matrix))
        groups.setdefault(total, []).append(matrix)
    return columns, groups


def itinerary(a, state, matrix, loads):
    n, m = a['n'], a['m']
    totals = [sum(row) for row in loads]
    storage = [c - x - d for c, x, d in zip(a['caps'], state, totals)]
    margins = [[a['cv'] * matrix[i][v] - loads[i][v] for v in range(m)] for i in range(n)]
    require(min(storage) >= 0 and all(d >= 0 for row in loads for d in row) and all(s >= 0 for row in margins for s in row), 'infeasible storage or vehicle load')
    trips, slacks = [], []
    for v in range(m):
        clock, schedule = F(0), []
        for i in range(n):
            j, remaining = matrix[i][v], loads[i][v]
            require(type(j) is int and j >= 0, 'invalid visit count')
            for _ in range(j):
                load = min(a['cv'], remaining)
                finish = clock + a['times'][i]
                arrival = (clock + finish) / 2
                require(0 <= clock <= arrival <= finish <= a['work'] < 1 and 0 <= load <= a['cv'], 'route time or load violation')
                schedule.append(dict(customer=i, load=load, start=clock, arrival=arrival, finish=finish))
                remaining -= load
                clock = finish
            require(remaining == 0, 'undelivered load')
        trips.append(schedule)
        slacks.append(a['work'] - clock)
    return dict(visits=list(map(sum, matrix)), delivery=totals, storage_slack=storage, aggregate_load_slack=margins, work_slack=slacks, trips_by_vehicle=trips)


def replay(a, policy, z, length):
    hist = [[[0] * (b + 1) for _ in range(2)] for b in a['B']]
    trace = []
    state = a['states'][0]
    for t in range(length):
        s = a['states'].index(state)
        action = policy[s]
        visits = list(map(sum, action['visit_counts']))
        deliveries = list(map(sum, action['deliveries']))
        for i, j in enumerate(visits):
            hist[i][int(state[i] == a['caps'][i])][j] += 1
        z = (1664525 * z + 1013904223) % (1 << 32)
        # Compare the midpoint to rational cumulative masses without float rounding.
        cumulative = F(0)
        for atom, mass in enumerate(a['masses']):
            cumulative += mass
            if 2 * z + 1 < (1 << 33) * cumulative:
                break
        u = a['atoms'][atom]
        after = tuple(max(0, x + d - demand) for x, d, demand in zip(state, deliveries, u))
        successor = a['states'].index(after)
        require(successor == 0, 'realized pushforward mismatch')
        trace.append(dict(t=t, state_id=s, actual_visits=visits, deliveries=deliveries, lcg_state=z, joint_atom=atom, next_state_id=successor))
        state = after
    return trace, hist, z


def customer(a, i, local, G, hist, behavior):
    b, cap, alpha = a['B'][i], a['caps'][i], a['alpha']
    ks = range(b + 1)
    estimation = dict(counts=[], histograms=[], probabilities=[])
    posterior = []
    for x, counts in zip((0, cap), hist):
        total = sum(counts)
        probabilities = [(F(1, b + 1) + h) / (1 + total) for h in counts]
        require(sum(probabilities) == 1 and min(probabilities) >= 0, 'posterior row mass mismatch')
        posterior.append(probabilities)
        estimation['counts'].append(dict(inventory=x, count=total))
        estimation['histograms'].append(dict(inventory=x, histogram=counts, posterior_denominator=1 + total))
        estimation['probabilities'].extend(dict(inventory=x, visits=k, probability=probabilities[k]) for k in ks)
    tail = sum(mass for u, mass in zip(a['marg'][i]['support'], a['marg'][i]['probability']) if u >= cap)
    require(tail == 1, 'inclusive tail at capacity failed')
    q = [tail * probability for probability in posterior[0]]
    trans = [dict(next_inventory=0, next_visits=k, probability=q[k]) for k in ks]
    choices = {(x, k): min(range(k + 1), key=lambda j: (-local[x, j][0], j)) for x in (0, cap) for k in ks}
    stage = {(x, k): local[x, j][0] for (x, k), j in choices.items()}
    future = alpha * sum(q[k] * stage[0, k] for k in ks) / (1 - alpha)
    values = {key: reward + future for key, reward in stage.items()}
    bellman_future = alpha * sum(q[k] * values[0, k] for k in ks)
    require(bellman_future == future, 'discounted continuation fixed-point failure')
    upper = G / (1 - alpha)
    rewards, rows, comparisons = [], [], []
    for (x, k), j in choices.items():
        options = [local[x, actual][0] + bellman_future for actual in range(k + 1)]
        value = values[x, k]
        residual = value - max(options)
        slack = upper - stage[x, k] - alpha * upper
        require(residual == 0 and slack >= 0 and abs(value) <= upper, 'Bellman optimality or constant witness failure')
        rewards.append(dict(inventory=x, available_trips=k, visits=j, delivery=local[x, j][1], value=stage[x, k]))
        rows.append(dict(inventory=x, available_trips=k, value=value))
        comparisons.append(dict(inventory=x, available=k, Q_max_by_actual_count=options, bellman_residual=residual, policy_evaluation_residual=value - bellman_future - stage[x, k], constant_LP_witness_slack=slack, idle_reward=local[x, 0][0], idle_storage_slack=cap - x, idle_available_trip_slack=k, idle_load_slack=0))
    j0, d0 = sum(behavior['visit_counts'][i]), sum(behavior['deliveries'][i])
    targets = dict(eq4_positive_condition=dict(inventory=0, delivery=d0, denominator=1, next_inventory=0, next_visits=j0, probability=1), eq4_all_other_conditions='denominator zero, all entries zero', visit_target_at_zero=[int(k == j0) for k in ks], visit_target_at_capacity=[0] * (b + 1), inventory_denominators=[1, 0])
    cert = dict(stationary_targets=targets, positive_next_inventory_mass=0, inclusive_tail_at_capacity=tail, action_comparisons=comparisons, discounted_continuation=bellman_future, closed_form_continuation=future, absolute_value_bound=upper)
    derived = dict(estimation=estimation, customer_transition=trans, customer_value=rows, customer_reward=rewards)
    return values, derived, cert


def knapsacks(a, values):
    result = []
    pooled = a['pooled']
    budget = a['work'] * a['m']
    # Equal-duration tier recipes admit a DP indexed by remaining quarter-day slots.
    unit = a['times'][0]
    require(all(t == unit for t in a['times']), 'unequal slot durations')
    slots = budget // unit
    for s, state in enumerate(a['states']):
        dp = [F(0)] * (slots + 1)
        for i, x in enumerate(state):
            dp = [max(values[i][x, k] + dp[left - k] for k in range(min(left, a['B'][i]) + 1)) for left in range(slots + 1)]
        optimum = dp[slots]
        scores = [sum(values[i][state[i], k] for i, k in enumerate(v)) for v in pooled]
        require(optimum == max(scores), 'knapsack DP and exhaustive bound disagree')
        chosen = min(v for v, g in zip(pooled, scores) if g == optimum)
        zero = (0,) * a['n']
        result.append(dict(state_id=s, allocation=chosen, work_slack=budget - sum(k * t for k, t in zip(chosen, a['times'])), value=optimum, dp_upper_bound=dp[slots], zero_allocation_value=scores[pooled.index(zero)], zero_allocation_work_slack=budget, gaps_in_pooled_order=[optimum - g for g in scores]))
    return result


def system_update(a, tables, groups, ks, bound):
    policy, rewards, records = [], [], []
    vectors = sorted(groups)
    cont = a['alpha'] * ks[0]['value']
    examined = 0
    for s, state in enumerate(a['states']):
        best_key = None
        vector_scores = {}
        for v in vectors:
            for matrix in groups[v]:
                counts = tuple(map(sum, matrix))
                stage = sum(tables[i][x, j][0] for i, (x, j) in enumerate(zip(state, counts)))
                vector_scores[v] = max(vector_scores.get(v, stage), stage)
                require(abs(stage + cont) <= bound, 'lookahead exceeds absolute bound')
                key = (-stage, matrix)
                if best_key is None or key < best_key:
                    best_key = key
                examined += 1
        negative, matrix = best_key
        stage, v = -negative, tuple(map(sum, matrix))
        loads = []
        for i, (x, j) in enumerate(zip(state, v)):
            remaining = tables[i][x, j][1]
            row = []
            for vehicle in range(a['m']):
                later_capacity = a['cv'] * sum(matrix[i][vehicle + 1:])
                delivery = max(0, remaining - later_capacity)
                row.append(delivery)
                remaining -= delivery
            require(remaining == 0, 'canonical load split incomplete')
            loads.append(row)
        route = itinerary(a, state, matrix, loads)
        terms = [components(a, i, x, j, route['delivery'][i], True) for i, (x, j) in enumerate(zip(state, v))]
        require(sum(t['reward'] for t in terms) == stage == max(vector_scores.values()), 'system witness does not attain upper bound')
        action = dict(state_id=s, visit_counts=matrix, deliveries=loads)
        policy.append(action)
        rewards.append(dict(**action, value=stage))
        true_value = stage + a['alpha'] * rewards[0]['value'] / (1 - a['alpha'])
        records.append(dict(state_id=s, chosen_vector_index=vectors.index(v), stage_reward=stage, discounted_continuation=cont, eq6_value=stage + cont, Q_max_by_schedulable_vector=[vector_scores[w] + cont for w in vectors], itinerary=route, reward_terms=terms, true_system_value_on_this_family=true_value))
    return policy, rewards, records, examined


def verify(a, sol, input_bytes, solution_bytes):
    n, m, states = a['n'], a['m'], a['states']
    controls = a['controls']
    require(input_bytes + a['size']['projected_serialized_bytes'] <= LIMIT and a['size']['projected_working_bytes'] <= 256 * 1024**2, 'historical projection exceeds generation budget')
    profiles, local, system, bounds = continuous_bounds(a)
    total_bound = sum(bounds) / (1 - a['alpha'])
    columns, groups = vehicle_matrices(a)
    vectors = sorted(groups)
    matrices = sum(map(len, groups.values()))
    idle_witnesses = []
    for state, action in zip(states, a['idle']):
        witness = itinerary(a, state, action['visit_counts'], action['deliveries'])
        witness['stage_reward'] = sum(components(a, i, x, 0, 0, True)['reward'] for i, x in enumerate(state))
        idle_witnesses.append(witness)
    alternate = (sol.get('status') in ('optimal','feasible') and type(sol.get('iterations')) is list
                 and all(type(row) is dict and 'input_policy' in row for row in sol['iterations']))
    if not alternate:
        same(sol['status'], 'optimal_on_generated_inputs', 'solution.status')
    else:
        same(sol['instance_id'], a['id'], 'instance_id')
        same(sol['inventory_states'], states, 'inventory states')
        for k in ('seed','simulation_transitions','iterations'):
            same(sol['controls'][k],controls[k],'controls.'+k)
    compact='iterations' not in sol
    if compact: sol['iterations']=[None]*controls['iterations']
    require(type(sol['iterations']) is list and len(sol['iterations']) == controls['iterations'], 'incomplete update sequence')
    settings = dict(version=VERSION, arithmetic='exact rational', optimization_tolerance=0, input_validation_tolerance=controls['validation_tolerance'], tie_order='lexicographic customer-major vehicle-minor counts, then loads')
    z = controls['seed']
    policy = a['idle']
    measurements = []
    scale_rows = []
    for it, (reported, length) in enumerate(zip(sol['iterations'], controls['simulation_transitions']), 1):
        prefix = 'solution.iterations[' + str(it - 1) + ']'
        if alternate:
            same(reported['iteration'], it-1, prefix+'.iteration')
            same(reported['input_policy'],policy,prefix+'.input_policy')
        elif not compact:
            same(reported['behavior_policy'], policy, prefix + '.behavior_policy')
        old_z = z
        trace, hist, z = replay(a, policy, z, length)
        if alternate:
            converted=[dict(step=r['t'], state_id=r['state_id'], visits=r['actual_visits'],
                            total_deliveries=r['deliveries'], rng_state=r['lcg_state'],
                            demand_index=r['joint_atom'], demand=a['atoms'][r['joint_atom']],
                            next_state_id=r['next_state_id']) for r in trace]
            same(reported['simulation'],converted,prefix+'.simulation')
        elif not compact:
            same(reported['simulation_trace'], trace, prefix + '.simulation_trace')
        values, certificates = [], []
        derived = {name: [] for name in ('estimation', 'customer_transition', 'customer_value', 'customer_reward')}
        for i in range(n):
            val, tables, certificate = customer(a, i, local[i], bounds[i], hist[i], policy[0])
            values.append(val)
            certificates.append(certificate)
            for name, rows in tables.items():
                derived[name].append(rows)
        ks = knapsacks(a, values)
        require(all(abs(row['value']) <= total_bound for row in ks), 'knapsack exceeds absolute bound')
        improved, rewards, look, examined = system_update(a, system, groups, ks, total_bound)
        derived.update(continuation_value=[row['value'] for row in ks], system_reward=rewards)
        H = sum(map(len, values))
        S = len(look)
        observed = dict(transitions=len(trace), estimator_observations=[sum(map(sum, h)) for h in hist], customer_values=H, knapsacks=len(ks), policy_states=len(improved), system_count_scores=sum(len(row['Q_max_by_schedulable_vector']) for row in look))
        expected = dict(iteration=it, settings=settings, behavior_policy=policy, initial_rng=old_z, final_rng=z, simulation_trace=trace, derived=derived, customer_certificates=certificates, knapsacks=ks, system_lookaheads=look, updated_policy=improved, observed=observed)
        if alternate:
            # Zero-based compact logs contain the same decisions in a different
            # layout. Rebuild the Bellman, pooled and fleet optima before
            # checking any of the reported choices.
            same(reported['improved_policy'],improved,prefix+'.improved_policy')
            require(len(reported['allocations']) == len(ks), 'Allocation count')
            for sub, row in zip(reported['allocations'],ks):
                same(sub['state_id'],row['state_id'],prefix+'.state_id')
                same(sub['k'],row['allocation'],prefix+'.allocation')
                same(sub['b'],[[int(q==choice) for q in range(b+1)]
                               for choice,b in zip(row['allocation'],a['B'])],prefix+'.b')
            source=reported['customer_values']
            decisions=[(i,r) for i,rows in enumerate(derived['customer_reward']) for r in rows]
            require(len(source)==len(decisions),'Missing customer actions')
            for sub,(i,row) in zip(source,decisions):
                same([sub[t] for t in ('customer','inventory','available_visits',
                                       'actual_visits','delivery')],
                     [i,row['inventory'],row['available_trips'],row['visits'],row['delivery']],
                     prefix+'.customer_values')
            require(F(reported['discounted_policy_value']) == look[0]['true_system_value_on_this_family'],
                    'Incorrect discounted value')
        elif not compact:
            same(reported, expected, prefix)
        measured_b = [len(rows) - 1 for rows in derived['customer_transition']]
        Hrows = sum(len(c['action_comparisons']) for c in certificates)
        K = len(ks) * sum(b + 1 for b in measured_b)
        fleet = len(look[0]['itinerary']['trips_by_vehicle'])
        customers = len(values)
        V = 7 * Hrows + H + K + len(ks) * customers + S * (2 * customers * fleet + 7 * customers)
        C = 6 * Hrows + H + len(ks) * (2 * customers + 1) + S * (fleet + customers * fleet + 7 * customers)
        require(Hrows == H and S == len(states) == len(ks) and examined == S * matrices, 'incomplete optimization coverage')
        require((V, C) == {2: (296, 240), 3: (648, 498), 4: (1408, 1032)}[customers], 'historical formulation dimensions mismatch')
        scale_rows.append(dict(N=customers, M=fleet, B_n=measured_b, system_states_per_iteration=S, logical_variables_per_iteration=V, logical_constraints_per_iteration=C))
        reference = {}
        if it == 1:
            reference_row = [F(161, 165)] + [F(1, 165)] * 4
            for rows in derived['customer_transition']:
                require([r['probability'] for r in rows] == reference_row, 'initial zero-policy posterior oracle failed')
            reference['first_zero_inventory_posterior'] = list(map(str, reference_row))
        if a['id'] in ('paper36_small_01', 'paper36_small_03'):
            expected_g = F(7) if a['id'].endswith('_01') else F(-13, 2)
            require(look[0]['stage_reward'] == expected_g and look[0]['true_system_value_on_this_family'] == 4 * expected_g, 'reference zero-state objective mismatch')
            reference['zero_state_true_discounted_value'] = str(4 * expected_g)
        measurements.append(dict(iteration=it, transitions=len(trace), rng_start=old_z, rng_end=z, joint_atom_frequencies=[sum(step['joint_atom'] == k for step in trace) for k in range(len(a['atoms']))], behavior_visits_at_zero=list(map(sum, policy[0]['visit_counts'])), customer_states=H, bellman_count_comparisons=sum(len(r['Q_max_by_actual_count']) for c in certificates for r in c['action_comparisons']), maximum_absolute_bellman_residual='0', pooled_allocations_scored=len(ks) * len(a['pooled']), feasible_matrices_scored=examined, maximum_system_optimality_gap='0', zero_state_knapsack=str(ks[0]['value']), zero_state_stage_reward=str(look[0]['stage_reward']), zero_state_eq6=str(look[0]['eq6_value']), reference=reference))
        policy = improved
    require(all(row == scale_rows[0] for row in scale_rows), 'scale changed between updates')
    scale = dict(scale_rows[0], complete_policy_updates=len(measurements))
    dims = dict(customers=n, vehicles=m, inventory_states=len(states), marginal_support_sizes=[len(law['support']) for law in a['marg']], joint_atoms=len(a['atoms']), trip_bounds=scale['B_n'], local_state_count=H, knapsack_selectors=K, local_Bellman_rows=Hrows, reduced_nonzeros=sum(b + 1 for b in scale['B_n']), expanded_local_nonzeros=sum(2 * (b + 1)**2 for b in scale['B_n']), system_kernel_nonzeros=len(a['kernel']), pooled_vectors=len(a['pooled']), one_vehicle_vectors=len(columns), feasible_count_matrices=matrices, schedulable_vectors=len(groups), iterations=len(measurements), local_profile_vertices=sum(len(r['vertices']) for p in profiles for r in p['local']), system_profile_vertices=sum(len(r['vertices']) for p in profiles for r in p['system']), approved_logical_variables_per_iteration=V, approved_logical_constraints_per_iteration=C)
    top = dict(instance_id=a['id'], status='optimal_on_generated_inputs', solver=VERSION, dimensions=dims, inventory_states=states, controls=controls, joint_demand=a['demand'], demand_marginals=a['marg'], system_transition=a['kernel'], system_idle_witness_by_state=idle_witnesses, reward_profiles=profiles, pooled_vectors=a['pooled'], schedulable_vectors=vectors, lex_min_count_matrix_by_schedulable_vector=[min(groups[v]) for v in vectors], system_absolute_discounted_bound=total_bound, final_policy=policy, rational_encoding=ENCODING, certificate_guide=GUIDE)
    if alternate:
        same(sol['final_policy'],policy,'final decisions')
        value=look[0]['true_system_value_on_this_family']
        return dict(objective=float(value), objective_exact=str(value), optimality_passed=True,
                    verified_states=len(policy), updates=measurements,
                    minimum_joint_demand_minus_capacity=str(min(u[i]-a['caps'][i] for u in a['atoms'] for i in range(n))),
                    scope='All policy updates and state actions, zero-state discounted reward')
    if compact:
        same(sol['inventory_states'],states,'inventory_states')
        chosen=sol['final_policy']
        require(type(chosen) is list and len(chosen)==len(states),'Missing physical states')
        stage=[]
        for s,(state,action) in enumerate(zip(states,chosen)):
            require(type(action) is dict and set(action)=={'state_id','visit_counts','deliveries'} and
                    type(action['state_id']) is int and action['state_id']==s,'Policy state index or keys')
            counts=action['visit_counts']
            loads=action['deliveries']
            for matrix in (counts,loads):
                require(type(matrix) is list and len(matrix)==n and
                        all(type(row) is list and len(row)==m for row in matrix),'Physical policy dimensions')
            require(all(type(k) is int and 0<=k<=a['B'][i] for i,row in enumerate(counts) for k in row),'Visit domain')
            require(all(type(z) in (int,Decimal) for row in loads for z in row),'Load domain')
            plan=itinerary(a,state,counts,[[F(z) for z in row] for row in loads])
            reward=sum(components(a,i,x,plan['visits'][i],plan['delivery'][i],True)['reward'] for i,x in enumerate(state))
            require(reward<=look[s]['stage_reward'],'Policy reward exceeds enumerated upper bound')
            stage.append(reward)
        discounted=stage[0]/(1-a['alpha'])
        require(F(str(sol['objective_value']))==discounted,'Wrong discounted objective')
        return dict(objective=float(discounted),objective_exact=str(discounted),verified_states=len(stage),
                    optimality_passed=all(r==opt['stage_reward'] for r,opt in zip(stage,look)),
                    zero_state_optimal=discounted==look[0]['true_system_value_on_this_family'])
    else:
        same({k: v for k, v in sol.items() if k != 'iterations'}, top, 'solution')
    return dict(historical_scale=scale, instance_bytes=input_bytes, solution_bytes=solution_bytes, pooled_vectors=len(a['pooled']), one_vehicle_vectors=len(columns), feasible_matrices=matrices, local_profile_vertices=dims['local_profile_vertices'], system_profile_vertices=dims['system_profile_vertices'], minimum_joint_demand_minus_capacity=str(min(u[i] - a['caps'][i] for u in a['atoms'] for i in range(n))), updates=measurements)


def verify_compact_case(instance,solution,input_bytes):
    import importlib.util
    spec=importlib.util.spec_from_file_location('inventory_routing_physics',Path(__file__).resolve().parents[2] / 'solver_code' / 'source' / '05_solver.py')
    physics=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(physics)
    data=json.loads(instance.read_bytes(),parse_float=F,object_pairs_hook=unique_object,parse_constant=invalid_constant)
    sol,_=read_json(solution,LIMIT-input_bytes)
    return verify_fleet(data,sol,physics)


def verify_fleet(data,submission,physics):
    from fractions import Fraction as F
    import base64, math, zlib
    import numpy as np
    parse,validate_fleet_family=physics.parse,physics.validate_fleet_family
    profiles,terms,pooled_values=physics.profiles,physics.terms,physics.pooled_values
    routing_updates,ZERO=physics.routing_updates,F(0)
    import numpy as np
    model = parse(data)
    validate_fleet_family(model,data)
    n = model['n']
    ids = np.arange(1<<n)
    dense='fleet_policy' not in submission and 'final_policy' in submission
    if dense:
        # Dense policies enumerate the binary inventory product explicitly.
        # Preserve each vehicle's trip count and deliveries in that order.
        rows=submission['final_policy']
        require(submission['instance_id']==data['instance_id'] and len(rows)==len(ids),'Policy identity or size')
        table=bytearray()
        for index,row in enumerate(rows):
            state=[int(c['cap']) if index>>(n-i-1)&1 else 0 for i,c in enumerate(model['customers'])]
            require(state==row['state']==submission['inventory_states'][index],'State order')
            require(len(row['j'])==len(row['d'])==n,'Customer action dimension')
            for i,(j,v) in enumerate(zip(row['j'],row['d'])):
                require(len(j)==len(v)==2 and all(type(x)is int and 0<=x<=255 for x in j+v),'Vehicle action units')
                require(sum(j)==row['visits'][i] and sum(v)==row['total_delivery'][i],'Inconsistent aggregate decisions')
                table.extend(j+v)
        require(not any(k in submission for k in ('updates','policy_format','zero_state_discounted_value')),
                'Conflicting policy formats')
        submission=dict(submission,
                        policy_format='uint8[state,customer,(visits0,visits1,delivery0,delivery1)]',
                        fleet_policy=base64.b64encode(zlib.compress(table)).decode('ascii'),
                        zero_state_discounted_value=str(F(rows[0]['discounted_policy_value'])))
    compact='state_count' not in submission and 'updates' not in submission
    require(submission['instance_id']==data['instance_id'] and (compact or submission['state_count']==len(ids))
            and (submission['status']=='optimal_on_generated_inputs' or dense and submission['status'] in ('feasible','optimal'))
            and submission['policy_format']=='uint8[state,customer,(visits0,visits1,delivery0,delivery1)]',
            'Incorrect policy identity, dimensions or format')
    expected = len(ids)*n*4
    decoder = zlib.decompressobj()
    buf = decoder.decompress(base64.b64decode(submission['fleet_policy'],validate=True),expected+1)
    require(len(buf)==expected and decoder.eof and not decoder.unused_data,'Invalid policy dimensions or encoding')
    policy = np.frombuffer(buf,dtype=np.uint8).reshape(len(ids),n,4)
    require(np.max(policy[:,:,:2].sum(axis=1))<=2,'Vehicle work time exceeded')
    raw = []
    for c in model['customers']:
        prof,_ = profiles(c,model['cv'],True)
        raw.append([prof[x,j][0] for x in (ZERO,c['cap']) for j in range(5)])
    maximum,denominator = pooled_values(raw)
    price_unit = math.lcm(*(f.denominator for c in model['customers'] for f in
                          (c['cost'],c['r'][2],c['h'][2],c['p'][2],*(c['p'][2]*mass for _,mass in c['marginal']))))
    common = math.lcm(price_unit,denominator)
    maximum = maximum*(common//denominator)
    denominator = common
    rewards = np.zeros(len(ids),dtype=maximum.dtype)
    for i,c in enumerate(model['customers']):
        side = (ids>>(n-1-i))%2
        counts = policy[:,i,:2].astype(np.int64)
        loads = policy[:,i,2:].astype(np.int64)
        total = loads.sum(axis=1)
        require(np.all(loads<=counts*int(model['cv'])) and np.all(total <= int(c['cap'])*(1-side)),
                'Per-vehicle load or customer storage capacity exceeded')
        # Independently evaluate the submitted delivery, including nonmaximal loads.
        position = counts.sum(axis=1)
        for s,x in enumerate((ZERO,c['cap'])):
            for k in range(5):
                select = (side==s)&(position==k)
                for d in np.unique(total[select]):
                    v = terms(c,x,k,F(int(d)),True)['reward']*denominator
                    require(v.denominator==1,'Nonintegral evaluation in objective units')
                    rewards[select & (total==d)] += int(v)
    require(np.all(rewards<=maximum),'A prescribed opening action beats its upper bound')
    all_optimal=bool(np.array_equal(rewards,maximum))
    discounted = F(int(rewards[0]),denominator)/(1-model['alpha'])
    require(submission['zero_state_discounted_value']==str(discounted),'Incorrect discounted value')
    replayed=routing_updates(model,policy)
    if not compact: require(submission['updates']==replayed,'Estimator or simulation replay disagrees')
    return dict(verified_states=len(ids),fleet_capacity_rows=len(ids)*n*2,zero_state_value=str(discounted),
                optimality_passed=all_optimal,objective=float(discounted))


def verify_documents(instance, solution_doc):
    result = dict(instance_id=None, passed=False, checks=[], limitations=LIMITATIONS)
    try:
        data, input_bytes = read_json(instance, LIMIT)
        if type(data.get('instance_id')) is str:
            result['instance_id'] = data['instance_id']
        if isinstance(data.get('inventory_states'),dict):
            check=verify_compact_case(instance,solution_doc,input_bytes)
            result['checks'].append(check)
            result.update(feasibility_passed=True,optimality_passed=check['optimality_passed'],
                          objective=check['objective'])
            result['passed']=True
            return result
        a = expect_instance(data)
        sol, solution_bytes = read_json(solution_doc, LIMIT - input_bytes)
        checked=verify(a, sol, input_bytes, solution_bytes)
        result['checks'].append(checked)
        if 'objective' in checked:
            result.update(feasibility_passed=True,optimality_passed=checked['optimality_passed'],
                          objective=checked['objective'],objective_exact=checked['objective_exact'])
        result['passed'] = True
    except (OSError, ValueError, TypeError, LookupError, ArithmeticError, RecursionError) as error:
        result['checks'].append(dict(error=type(error).__name__, detail=str(error)[:600]))
        result['reason'] = str(error)[:450]
    return result
