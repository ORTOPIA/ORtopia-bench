import argparse
import json
from fractions import Fraction as F
from itertools import product


ZERO = F(0)
ONE = F(1)
VERSION = 'paper36-rational-enumeration-1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def certify(condition, message):
    if not condition:
        raise ArithmeticError(message)


def num(x):
    require(type(x) in (int, F), 'Expected a finite JSON number')
    return F(x)


def vector(xs, size):
    require(isinstance(xs, list) and len(xs) == size, 'Wrong numeric vector length')
    return tuple(num(x) for x in xs)


def exact(value):
    if isinstance(value, F):
        return value.numerator if value.denominator == 1 else str(value)
    raise TypeError('Unexpected result field type')


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), ZERO)


def read_curve(record):
    require(set(record) == {'knots', 'values', 'tail_slope'}, 'Invalid function fields')
    knots = tuple(num(t) for t in record['knots'])
    values = vector(record['values'], len(knots))
    require(knots and knots[0] == 0 and all(a < b for a, b in zip(knots, knots[1:])), 'Invalid knots')
    return knots, values, num(record['tail_slope'])


def evaluate(curve, x):
    knots, values, tail = curve
    certify(x >= 0, 'Negative function argument')
    for i in range(1, len(knots)):
        if x <= knots[i]:
            return values[i-1] + (values[i]-values[i-1]) * (x-knots[i-1]) / (knots[i]-knots[i-1])
    return values[-1] + tail*(x-knots[-1])


def magnitude(curve, upper):
    points = [ZERO, upper] + [z for z in curve[0] if 0 < z < upper]
    return max(abs(evaluate(curve, z)) for z in points)


def prior_rows(data, n, cap, bound):
    keys = [(x, k) for x in (ZERO, cap) for k in range(bound+1)]
    tables = []
    for name, field in [('initial_weights', 'weight'), ('initial_probabilities', 'probability')]:
        rows = data[name][n]
        require(len(rows) == len(keys), 'Incomplete initial estimator table')
        table = {}
        for row in rows:
            require(type(row['visits']) is int, 'Noninteger prior visit index')
            table[num(row['inventory']), row['visits']] = num(row[field])
        require(set(table) == set(keys), 'Invalid initial estimator indices')
        tables.append(table)
    w, p = tables
    result = []
    for x in (ZERO, cap):
        weight = w[x, 0]
        probs = [p[x, k] for k in range(bound+1)]
        require(weight > 0 and all(w[x, k] == weight for k in range(bound+1)), 'Need a positive shared weight in each row')
        require(min(probs) > 0 and sum(probs) == 1, 'Invalid initial probability law')
        result.append((weight, probs))
    return result


def parse(data):
    n, m = data['N'], data['M']
    require(type(n) is int and 1 <= n <= (16 if isinstance(data['inventory_states'],dict) else 4) and type(m) is int and 1 <= m <= 2, 'Outside the implemented customer or fleet size')
    caps = vector(data['customer_capacity'], n)
    times = vector(data['trip_duration'], n)
    costs = vector(data['visit_cost'], n)
    cv, work, alpha = map(num, (data['vehicle_capacity'], data['work_time'], data['discount']))
    require(min(caps) > 0 and cv > 0 and 0 < min(times) <= max(times) <= work < 1 and 0 < alpha < 1, 'Invalid capacity, duration or discount')
    bounds = [m*work//t for t in times]
    require(max(bounds) <= 4, 'Enumeration supports derived bounds through four')
    compact = isinstance(data['inventory_states'],dict)
    if compact:
        require(data['inventory_states']=={'order':'binary_customer_product','count':2**n} and all(x.denominator==1 for x in caps),'Invalid binary product')
        states = list(product(*[(0,int(c)) for c in caps]))
    else:
        states = list(product(*[(ZERO,c) for c in caps]))
        require([tuple(row) for row in data['inventory_states']]==states,'Incomplete state product')
    domain = dict(mode='full_day_direct_routes', day_length=1, customer_windows=[[0, 1] for _ in caps], additional_restrictions=[])
    require(data['system_itinerary_domain'] == domain, 'Unsupported route windows or application restrictions')
    law = data['demand']
    require(set(law) == {'support', 'probability'}, 'Invalid demand fields')
    atoms = [vector(u, n) for u in law['support']]
    masses = vector(law['probability'], len(atoms))
    require(len(atoms) >= 2 and len(set(atoms)) == len(atoms) and min(masses) > 0 and sum(masses) == 1, 'Invalid joint demand law')
    require(all(all(v >= c for v, c in zip(u, caps)) for u in atoms), 'Demand does not certify the zero-successor family')
    curves = data['reward_functions']
    require(set(curves) == {'delivery', 'holding', 'shortage'} and all(len(rows) == n for rows in curves.values()), 'Incomplete reward functions')
    require(all(len(data['estimation'][f]) == n for f in ('initial_weights', 'initial_probabilities')), 'Incomplete estimator initialization')
    customers, marginals = [], []
    for i, cap in enumerate(caps):
        law_i = {}
        for u, mass in zip(atoms, masses):
            law_i[u[i]] = law_i.get(u[i], ZERO) + mass
        support = sorted(law_i)
        marginals.append(dict(support=support, probability=[law_i[u] for u in support]))
        r, h, p = [read_curve(curves[f][i]) for f in ('delivery', 'holding', 'shortage')]
        abs_bounds = [magnitude(r, cap), magnitude(h, cap), magnitude(p, max(support)), abs(costs[i])*bounds[i]]
        customers.append(dict(cap=cap, bound=bounds[i], cost=costs[i], r=r, h=h, p=p, marginal=sorted(law_i.items()),
                              prior=prior_rows(data['estimation'], i, cap, bounds[i]), bound_terms=abs_bounds, G=sum(abs_bounds)))
    kernel = {'rule':'all_states_to_zero','probability':1} if compact else [dict(state_id=s, next_state_id=0, probability=1) for s in range(len(states))]
    derived = data['derived']
    require(derived['trip_bounds'] == bounds and derived['demand_marginals'] == marginals and derived['Q'] == kernel, 'Derived input disagrees with the primary data')
    controls = data['algorithm']['controls']
    lengths = controls['simulation_transitions']
    require(type(controls['iterations']) is int and controls['iterations'] == len(lengths) > 0 and all(type(t) is int and t > 0 for t in lengths), 'Invalid iteration controls')
    require(controls['rng'] == 'lcg32_inverse_cdf' and controls['state_reset'] == 'initial_state_each_iteration' and controls['estimator_reset'] == 'initial_tables_each_iteration', 'Unknown replay convention')
    require(type(controls['seed']) is int and 0 <= controls['seed'] < 2**32 and 0 < num(controls['validation_tolerance']) <= F(1, 10**7), 'Invalid seed or validation tolerance')
    initial = vector(data['simulation']['initial_state'], n)
    require(initial in states, 'Simulation state outside state table')
    return dict(n=n, m=m, caps=caps, times=times, cv=cv, work=work, alpha=alpha, bounds=bounds, states=states,
                index={x:s for s, x in enumerate(states)}, customers=customers, kernel=kernel, marginals=marginals,
                atoms=atoms, masses=masses, controls=controls, start=states.index(initial))


def terms(c, x, j, d, system):
    stock = x+d
    revenue = evaluate(c['r'], d)
    hold = evaluate(c['h'], stock if system else x)
    losses = []
    for u, mass in c['marginal']:
        short = max(ZERO, u-stock)
        losses.append((u, mass, short, evaluate(c['p'], short)))
    penalty = sum(mass*price for _, mass, _, price in losses)
    trip_cost = c['cost']*j
    return dict(delivery_reward=revenue, visit_cost=trip_cost, holding=hold, expected_shortage_penalty=penalty,
                demand_mass_shortage_penalty=losses, reward=revenue-trip_cost-hold-penalty)


def profiles(c, cv, system):
    lookup, report = {}, []
    for x in (ZERO, c['cap']):
        knots = set(c['r'][0])
        if system:
            knots.update(z-x for z in c['h'][0])
        for u, _ in c['marginal']:
            knots.update(u-x-z for z in c['p'][0])
        for j in range(c['bound']+1):
            upper = min(c['cap']-x, j*cv)
            vertices = sorted({ZERO, upper} | {z for z in knots if 0 < z < upper})
            scores = [terms(c, x, j, d, system)['reward'] for d in vertices]
            best = max(scores)
            d = vertices[scores.index(best)]
            certify(max(map(abs, scores)) <= c['G'], 'Stage bound failed')
            lookup[x, j] = best, d
            report.append(dict(inventory=x, visits=j, interval=[0, upper], vertices=vertices, stage_scores=scores, best=best, delivery=d))
    return lookup, report


def route_certificate(model, state, counts, loads):
    n, m = model['n'], model['m']
    cv, times, work = model['cv'], model['times'], model['work']
    require(len(counts) == len(loads) == n and all(len(row) == m for table in (counts, loads) for row in table), 'Wrong itinerary shape')
    visits, totals, storage, margins = [], [], [], []
    for i, (row, amounts) in enumerate(zip(counts, loads)):
        require(all(type(j) is int and j >= 0 for j in row), 'Invalid actual count')
        require(all(0 <= num(d) <= cv*j for d, j in zip(amounts, row)), 'Vehicle/customer load violation')
        visits.append(sum(row))
        totals.append(sum(amounts, ZERO))
        storage.append(model['caps'][i]-state[i]-totals[i])
        margins.append([cv*j-d for j, d in zip(row, amounts)])
    require(min(storage) >= 0, 'Storage violation')
    routes, work_slack = [], []
    for v in range(m):
        elapsed, trips = ZERO, []
        require(sum(times[i]*counts[i][v] for i in range(n)) <= work, 'Vehicle work violation')
        for i in range(n):
            remaining = loads[i][v]
            for _ in range(counts[i][v]):
                load = min(cv, remaining)
                arrival = elapsed+times[i]/2
                trips.append(dict(customer=i, load=load, start=elapsed, arrival=arrival, finish=elapsed+times[i]))
                elapsed += times[i]
                remaining -= load
                certify(0 <= load <= cv and 0 <= arrival <= 1, 'Route reconstruction failed')
            certify(remaining == 0, 'Trip loads do not sum to the assigned amount')
        routes.append(trips)
        work_slack.append(work-elapsed)
    return dict(visits=visits, delivery=totals, storage_slack=storage, aggregate_load_slack=margins, work_slack=work_slack, trips_by_vehicle=routes)


def resources(model):
    times, work, m = model['times'], model['work'], model['m']
    pooled = [v for v in product(*(range(b+1) for b in model['bounds'])) if dot(v, times) <= m*work]
    one = [v for v in pooled if dot(v, times) <= work]
    matrices = {}
    examined = 0
    for columns in product(one, repeat=m):
        rows = tuple(zip(*columns))
        total = tuple(map(sum, rows))
        if total not in matrices or rows < matrices[total]:
            matrices[total] = rows
        examined += 1
    return pooled, sorted(matrices), matrices, len(one), examined


def simulate(model, policy, length, z):
    customers = model['customers']
    hist = [[[0]*(c['bound']+1) for _ in range(2)] for c in customers]
    probs = [[p[:] for _, p in c['prior']] for c in customers]
    state_id = model['start']
    trace = []
    cumulative, running = [], ZERO
    for mass in model['masses']:
        running += mass
        cumulative.append(running)
    for t in range(length):
        state = model['states'][state_id]
        action = policy[state_id]
        visits = [sum(row) for row in action['visit_counts']]
        totals = [sum(row, ZERO) for row in action['deliveries']]
        for i, c in enumerate(customers):
            idx = int(state[i] > 0)
            counts = hist[i][idx]
            old = probs[i][idx]
            effective = c['prior'][idx][0]+sum(counts)
            probs[i][idx] = [(effective*p+int(k == visits[i]))/(effective+1) for k, p in enumerate(old)]
            counts[visits[i]] += 1
            certify(sum(probs[i][idx]) == 1 and min(probs[i][idx]) >= 0, 'Printed update lost row mass')
        z = (1664525*z+1013904223) % (2**32)
        point = F(2*z+1, 2**33)
        atom = next(s for s, edge in enumerate(cumulative) if point < edge)
        u = model['atoms'][atom]
        after = tuple(max(ZERO, x+d-v) for x, d, v in zip(state, totals, u))
        successor = model['index'][after]
        certify(successor == 0, 'Joint pushforward disagrees with closure')
        trace.append(dict(t=t, state_id=state_id, actual_visits=visits, deliveries=totals, lcg_state=z, joint_atom=atom, next_state_id=successor))
        state_id = successor
    return z, trace, hist, probs


def linear_solve(a, b):
    rows = [row[:] + [v] for row, v in zip(a, b)]
    n = len(rows)
    for i in range(n):
        pivot = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        diag = rows[i][i]
        rows[i] = [v/diag for v in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                factor = rows[j][i]
                rows[j] = [v-factor*t for v, t in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def customer_update(c, profile, hist, probs, alpha, behavior_count, behavior_amount):
    b, cap = c['bound'], c['cap']
    ks = range(b+1)
    counts_out, probs_out, hist_out = [], [], []
    for side, x in enumerate((ZERO, cap)):
        weight, prior = c['prior'][side]
        h = hist[side]
        count = sum(h)
        counts_out.append(dict(inventory=x, count=count))
        hist_out.append(dict(inventory=x, histogram=h, posterior_denominator=weight+count))
        for k in ks:
            prob = probs[side][k]
            certify(prob == (weight*prior[k]+h[k])/(weight+count), 'Frequency reconstruction failed')
            probs_out.append(dict(inventory=x, visits=k, probability=prob))
    # At the greatest attainable stock every atom is still in the inclusive tail.
    tail = sum(p for u, p in c['marginal'] if u >= cap)
    certify(tail == 1, 'Incomplete inclusive boundary tail')
    q = [tail*p for p in probs[0]]
    transition = [dict(next_inventory=0, next_visits=k, probability=q[k]) for k in ks]
    certify(min(q) >= 0 and sum(q) == 1, 'Nonstochastic reduced transition')
    pairs = list(product((ZERO, cap), ks))
    chosen = [max(range(k+1), key=lambda j: profile[x, j][0]) for x, k in pairs]
    rewards = [profile[x, j][0] for (x, k), j in zip(pairs, chosen)]
    row = q+[ZERO]*(b+1)
    a = [[F(i == j)-alpha*p for j, p in enumerate(row)] for i in range(len(pairs))]
    v = linear_solve(a, rewards)
    future = alpha*dot(row, v)
    closed_future = alpha*dot(q, rewards[:b+1])/(1-alpha)
    upper = c['G']/(1-alpha)
    values, reward_rows, value_rows, comparisons = {}, [], [], []
    for i, (x, k) in enumerate(pairs):
        j = chosen[i]
        queries = [profile[x, t][0]+future for t in range(k+1)]
        residual = v[i]-max(queries)
        lp_slack = upper-(rewards[i]+alpha*upper)
        certify(residual == 0 and dot(a[i], v) == rewards[i] and v[i] == rewards[i]+closed_future and abs(v[i]) <= upper and lp_slack >= 0, 'Discounted value certificate failed')
        values[x, k] = v[i]
        value_rows.append(dict(inventory=x, available_trips=k, value=v[i]))
        reward_rows.append(dict(inventory=x, available_trips=k, visits=j, delivery=profile[x, j][1], value=rewards[i]))
        idle = terms(c, x, 0, ZERO, False)['reward']
        certify(idle == profile[x, 0][0] and k >= 0 and cap-x >= 0, 'Local idle witness failed')
        comparisons.append(dict(inventory=x, available=k, Q_max_by_actual_count=queries, bellman_residual=residual,
                                policy_evaluation_residual=dot(a[i], v)-rewards[i], constant_LP_witness_slack=lp_slack,
                                idle_reward=idle, idle_storage_slack=cap-x, idle_available_trip_slack=k, idle_load_slack=0))
    stationary = dict(eq4_positive_condition=dict(inventory=0, delivery=behavior_amount, denominator=1, next_inventory=0, next_visits=behavior_count, probability=1),
                      eq4_all_other_conditions='denominator zero, all entries zero', visit_target_at_zero=[int(k == behavior_count) for k in ks],
                      visit_target_at_capacity=[0 for k in ks], inventory_denominators=[1, 0])
    return values, dict(estimation=dict(counts=counts_out, probabilities=probs_out, histograms=hist_out), stationary_targets=stationary,
                        customer_transition=transition, positive_next_inventory_mass=0, inclusive_tail_at_capacity=tail,
                        customer_value=value_rows, customer_reward=reward_rows, action_comparisons=comparisons,
                        discounted_continuation=future, closed_form_continuation=closed_future, absolute_value_bound=upper)


def knapsacks(model, values, pooled):
    times = model['times']
    budget = model['m']*model['work']
    records = []
    for s, state in enumerate(model['states']):
        scores = [sum(values[n][x, k] for n, (x, k) in enumerate(zip(state, v))) for v in pooled]
        best = max(scores)
        allocation = pooled[scores.index(best)]
        dp = {ZERO: ZERO}
        for n, x in enumerate(state):
            updated = {}
            for spent, value in dp.items():
                for k in range(model['bounds'][n]+1):
                    used = spent+k*times[n]
                    if used <= budget:
                        candidate = value+values[n][x, k]
                        if used not in updated or candidate > updated[used]:
                            updated[used] = candidate
            dp = updated
        certify(max(dp.values()) == best and pooled[0] == (0,)*model['n'], 'Knapsack certificate failed')
        records.append(dict(state_id=s, allocation=allocation, work_slack=budget-dot(allocation, times), value=best, dp_upper_bound=max(dp.values()),
                            zero_allocation_value=scores[0], zero_allocation_work_slack=budget-dot(pooled[0], times), gaps_in_pooled_order=[best-g for g in scores]))
    return records


def split_loads(matrix, totals, cv):
    loads = []
    for counts, amount in zip(matrix, totals):
        row = [ZERO]*len(counts)
        for m in reversed(range(len(counts))):
            row[m] = min(amount, cv*counts[m])
            amount -= row[m]
        certify(amount == 0, 'Unassigned delivery')
        loads.append(row)
    return loads


def lookahead(model, profiles_by_n, vectors, matrices, knapsack):
    alpha = model['alpha']
    policy, rewards, report = [], [], []
    for s, state in enumerate(model['states']):
        kernel_row = model['kernel'][s]
        cont = alpha * kernel_row['probability'] * knapsack[kernel_row['next_state_id']]['value']
        stage = [sum(profiles_by_n[n][x, j][0] for n, (x, j) in enumerate(zip(state, v))) for v in vectors]
        best = max(stage)
        idx = min((i for i, value in enumerate(stage) if value == best), key=lambda i: matrices[vectors[i]])
        chosen = vectors[idx]
        matrix = matrices[chosen]
        totals = [profiles_by_n[n][x, j][1] for n, (x, j) in enumerate(zip(state, chosen))]
        loads = split_loads(matrix, totals, model['cv'])
        result = route_certificate(model, state, matrix, loads)
        certify(result['delivery'] == totals and tuple(result['visits']) == chosen, 'Itinerary disagrees with maximizer')
        components = [terms(c, x, j, d, True) for c, x, j, d in zip(model['customers'], state, chosen, totals)]
        certify(sum(item['reward'] for item in components) == best, 'Reconstructed system reward mismatch')
        action = dict(state_id=s, visit_counts=matrix, deliveries=loads)
        policy.append(action)
        rewards.append(dict(**action, value=best))
        report.append(dict(state_id=s, chosen_vector_index=idx, stage_reward=best, discounted_continuation=cont, eq6_value=best+cont,
                           Q_max_by_schedulable_vector=[g+cont for g in stage], itinerary=result, reward_terms=components))
    g0 = rewards[0]['value']
    for rec in report:
        rec['true_system_value_on_this_family'] = rec['stage_reward']+alpha*g0/(1-alpha)
    return policy, rewards, report


import base64
import hashlib
import math
import zlib


def validate_fleet_family(model, data):
    require(model['m'] == 2 and all(t == model['work']/2 for t in model['times']),
            'Two direct trips per vehicle are required for this policy encoding')
    require(data['algorithm']['initial_policy'] == {'rule':'idle_at_every_state'},
            'Expected registered idle starting policy')
    for c in model['customers']:
        require(c['cap'].denominator == 1 and c['cap'] <= 255 and model['cv'].denominator == 1,
                'Byte-packed deliveries require integral capacities')
        require(all(len(c[k][0]) == 1 for k in ('r','h','p')), 'Expected affine economic primitives')


def scaled_values(values):
    import numpy as np
    scale = math.lcm(*(x.denominator for table in values for x in table))
    integers = [[int(x*scale) for x in table] for table in values]
    bound = sum(max(abs(x) for x in table) for table in integers)
    dtype = np.int64 if bound < 2**62 else object
    return scale, [np.asarray(table,dtype=dtype).reshape(2,5) for table in integers]


def fleet_policy(model, profiles_by_customer):
    import numpy as np
    # Process the customer suffix for both vehicles' remaining trip counts.
    n = model['n']
    raw = [[table[x,j][0] for x in (ZERO,c['cap']) for j in range(5)]
           for c,table in zip(model['customers'],profiles_by_customer)]
    scale, tables = scaled_values(raw)
    value = np.zeros((3,3,1),dtype=tables[0].dtype)
    choices = []
    for table in reversed(tables):
        width = value.shape[-1]
        updated = np.empty((3,3,2*width),dtype=value.dtype)
        actions = np.zeros(updated.shape,dtype=np.uint8)
        for side in (0,1):
            span = slice(side*width,(side+1)*width)
            for a in range(3):
                for b in range(3):
                    best = value[a,b] + table[side,0]
                    codes = actions[a,b,span]
                    for i in range(a+1):
                        for j in range(b+1):
                            trial = value[a-i,b-j] + table[side,i+j]
                            better = trial > best
                            codes[better] = 3*i+j
                            best = np.maximum(best,trial)
                    updated[a,b,span] = best
        value = updated
        choices.append(actions)
    ids = np.arange(1<<n)
    policy = np.zeros((len(ids),n,4),dtype=np.uint8)
    a = np.full(len(ids),2)
    b = a.copy()
    for i, (c, profile, choices_i) in enumerate(zip(model['customers'], profiles_by_customer, reversed(choices))):
        suffix = ids % choices_i.shape[-1]
        sides = suffix // (choices_i.shape[-1]//2)
        codes = choices_i[a,b,suffix]
        first, second = codes//3, codes%3
        deliveries = [profile[x,j][1] for x in (ZERO,c['cap']) for j in range(5)]
        require(all(d.denominator == 1 for d in deliveries),'Nonintegral optimal load')
        amount = np.asarray(deliveries,dtype=np.int64)[5*sides+first+second]
        last = np.minimum(amount,second.astype(np.int64)*int(model['cv']))
        policy[:,i,0],policy[:,i,1] = first,second
        policy[:,i,2],policy[:,i,3] = amount-last,last
        a -= first
        b -= second
    return policy, F(int(value[2,2,0]),scale)


def pooled_values(raw):
    import numpy as np
    # For equal-duration direct trips, any pooled set of at most four
    # visits fits the two vehicles, by splitting it into two pairs.
    scale,tables = scaled_values(raw)
    value = np.zeros((5,1),dtype=tables[0].dtype)
    for table in tables:
        updated = np.empty((5,2*value.shape[1]),dtype=value.dtype)
        for side in (0,1):
            for budget in range(5):
                updated[budget,side::2] = np.maximum.reduce(
                    [value[budget-j]+table[side,j] for j in range(budget+1)])
        value = updated
    return value[4], scale


def action_at(policy,s):
    return dict(state_id=s,visit_counts=policy[s,:,:2].tolist(),deliveries=policy[s,:,2:].tolist())


def routing_updates(model,policy):
    alpha = model['alpha']
    n = model['n']
    local = [profiles(c,model['cv'],False)[0] for c in model['customers']]
    zero = dict(state_id=0,visit_counts=[[0,0] for _ in range(n)],deliveries=[[0,0] for _ in range(n)])
    seed = model['controls']['seed']
    updates = []
    for iteration,length in enumerate(model['controls']['simulation_transitions']):
        behavior = {s: (action_at(policy,s) if iteration else dict(zero,state_id=s)) for s in {0,model['start']}}
        seed,trace,hist,probs = simulate(model,behavior,length,seed)
        tables = []
        for i,c in enumerate(model['customers']):
            v,_ = customer_update(c,local[i],hist[i],probs[i],alpha,
                                  sum(behavior[0]['visit_counts'][i]),sum(behavior[0]['deliveries'][i]))
            tables.append([v[x,j] for x in (ZERO,c['cap']) for j in range(5)])
        values,scale = pooled_values(tables)
        # Hash a canonical rational encoding of every state's knapsack value.
        digest = hashlib.sha256()
        for value in values:
            digest.update((str(F(int(value),scale))+'\n').encode('ascii'))
        trace_wire = json.dumps(trace,default=exact,sort_keys=True,separators=(',',':')).encode()
        updates.append(dict(final_rng=seed,simulation_trace_sha256=hashlib.sha256(trace_wire).hexdigest(),
                            knapsacks_sha256=digest.hexdigest(),zero_state_knapsack=str(F(int(values[0]),scale))))
    return updates


def solve_fleet(data):
    model = parse(data)
    validate_fleet_family(model,data)
    profiles_by_customer = [profiles(c,model['cv'],True)[0] for c in model['customers']]
    policy,zero_reward = fleet_policy(model,profiles_by_customer)
    n = model['n']
    return dict(instance_id=data['instance_id'], status='optimal_on_generated_inputs',
                policy_format='uint8[state,customer,(visits0,visits1,delivery0,delivery1)]',
                fleet_policy=base64.b64encode(zlib.compress(policy.tobytes())).decode('ascii'),
                zero_state_discounted_value=str(zero_reward/(1-model['alpha'])),
                state_count=1<<n,updates=routing_updates(model,policy))




def solve(data):
    if isinstance(data.get('inventory_states'),dict):return solve_fleet(data)
    model = parse(data)
    n, m, states, bounds = model['n'], model['m'], model['states'], model['bounds']
    controls = model['controls']
    initial_policy = data['algorithm']['initial_policy']
    by_id = {a['state_id']:a for a in initial_policy}
    require(len(initial_policy) == len(states) and set(by_id) == set(range(len(states))), 'Incomplete initial policy')
    policy = [by_id[s] for s in range(len(states))]
    zero = [[0]*m for _ in range(n)]
    witnesses = []
    for s, state in enumerate(states):
        route_certificate(model, state, policy[s]['visit_counts'], policy[s]['deliveries'])
        witness = route_certificate(model, state, zero, zero)
        witness['stage_reward'] = sum(terms(c, x, 0, ZERO, True)['reward'] for c, x in zip(model['customers'], state))
        witnesses.append(witness)
    local, system, profiles_out = [], [], []
    for c in model['customers']:
        lp, lrows = profiles(c, model['cv'], False)
        sp, srows = profiles(c, model['cv'], True)
        local.append(lp)
        system.append(sp)
        profiles_out.append(dict(available_counts=list(range(c['bound']+1)), local=lrows, system=srows, absolute_bound_terms=c['bound_terms'], stage_absolute_bound=c['G']))
    pooled, vectors, matrices, one_count, matrix_count = resources(model)
    alpha = model['alpha']
    total_bound = sum(c['G'] for c in model['customers'])/(1-alpha)
    z = controls['seed']
    passes = []
    settings = dict(version=VERSION, arithmetic='exact rational', optimization_tolerance=0, input_validation_tolerance=controls['validation_tolerance'],
                    tie_order='lexicographic customer-major vehicle-minor counts, then loads')
    for iteration, length in enumerate(controls['simulation_transitions']):
        old_z = z
        z, trace, hist, probs = simulate(model, policy, length, z)
        values, customer_reports = [], []
        for i, c in enumerate(model['customers']):
            at_zero = policy[0]
            value, report = customer_update(c, local[i], hist[i], probs[i], alpha, sum(at_zero['visit_counts'][i]), sum(at_zero['deliveries'][i], ZERO))
            values.append(value)
            customer_reports.append(report)
        ks = knapsacks(model, values, pooled)
        improved, reward_cache, comparisons = lookahead(model, system, vectors, matrices, ks)
        certify(all(abs(r['value']) <= total_bound for r in ks) and all(abs(v) <= total_bound for r in comparisons for v in r['Q_max_by_schedulable_vector']), 'System objective bound failed')
        derived = {name:[r[name] for r in customer_reports] for name in ('estimation', 'customer_transition', 'customer_value', 'customer_reward')}
        derived.update(continuation_value=[r['value'] for r in ks], system_reward=reward_cache)
        diagnostics = [{key:v for key, v in r.items() if key not in derived} for r in customer_reports]
        passes.append(dict(iteration=iteration+1, settings=settings, behavior_policy=policy, initial_rng=old_z, final_rng=z,
                           simulation_trace=trace, derived=derived, customer_certificates=diagnostics, knapsacks=ks, system_lookaheads=comparisons,
                           updated_policy=improved, observed=dict(transitions=len(trace), estimator_observations=[sum(map(sum, h)) for h in hist],
                           customer_values=sum(map(len, values)), knapsacks=len(ks), policy_states=len(improved), system_count_scores=sum(len(r['Q_max_by_schedulable_vector']) for r in comparisons))))
        policy = improved
    S = len(states)
    H = sum(len(table) for table in local)
    K = S*sum(b+1 for b in bounds)
    dims = dict(customers=n, vehicles=m, inventory_states=S, marginal_support_sizes=[len(c['marginal']) for c in model['customers']],
                joint_atoms=len(model['atoms']), trip_bounds=bounds, local_state_count=H, knapsack_selectors=K, local_Bellman_rows=H,
                reduced_nonzeros=sum(b+1 for b in bounds), expanded_local_nonzeros=sum(2*(b+1)**2 for b in bounds),
                system_kernel_nonzeros=len(model['kernel']), pooled_vectors=len(pooled), one_vehicle_vectors=one_count,
                feasible_count_matrices=matrix_count, schedulable_vectors=len(vectors), iterations=len(passes),
                local_profile_vertices=sum(len(row['vertices']) for c in profiles_out for row in c['local']),
                system_profile_vertices=sum(len(row['vertices']) for c in profiles_out for row in c['system']))
    if m == 2 and all(b == 4 for b in bounds) and all(len(c['marginal']) == 2 for c in model['customers']):
        dims['approved_logical_variables_per_iteration'] = 7*H+H+K+S*n+S*(2*n*m+7*n)
        dims['approved_logical_constraints_per_iteration'] = 6*H+H+S*(2*n+1)+S*(m+n*m+7*n)
    return dict(instance_id=data['instance_id'], status='optimal_on_generated_inputs', solver=VERSION, dimensions=dims, inventory_states=states,
                controls=controls, joint_demand=data['demand'], demand_marginals=model['marginals'], system_transition=model['kernel'],
                system_idle_witness_by_state=witnesses, reward_profiles=profiles_out, pooled_vectors=pooled, schedulable_vectors=vectors,
                lex_min_count_matrix_by_schedulable_vector=[matrices[v] for v in vectors], system_absolute_discounted_bound=total_bound,
                iterations=passes, final_policy=policy, rational_encoding='Integers are JSON integers. Nonintegral exact results use numerator/denominator strings.',
                certificate_guide='Indices start at zero. Interpolate profile scores between consecutive vertices for any feasible continuous delivery. Local Q comparisons include the infinite-horizon continuation. System Q comparisons include alpha times the zero-state knapsack value. Each comparison covers all vehicle splits of the same total counts. At a fixed policy the unique stationary system law is concentrated at state 0. Stationary exceptional rows and finite-sample reduced transition rows are reported separately.')


def reject_constant(value):
    raise ValueError('Nonfinite JSON constant')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    instance_id = None
    encoder = json.JSONEncoder(default=exact, allow_nan=False, separators=(',', ':'))
    try:
        with open(args.instance, 'rb') as stream:
            payload = stream.read(64*1024*1024+1)
        require(len(payload) <= 64*1024*1024, 'Input exceeds data budget')
        data = json.loads(payload, parse_float=F, parse_constant=reject_constant)
        instance_id = data['instance_id']
        require(isinstance(instance_id, str) and instance_id, 'Expected instance_id string')
        result = solve(data)
        output_bytes = 1 + sum(len(piece.encode('utf-8')) for piece in encoder.iterencode(result))
        require(len(payload)+output_bytes <= 64*1024*1024, 'Complete serialized case and report exceed the data budget')
    except (KeyError, TypeError, ValueError, IndexError) as error:
        result = dict(instance_id=instance_id, status='unsupported_or_invalid_input', detail=str(error))
    except ArithmeticError as error:
        result = dict(instance_id=instance_id, status='certificate_failure', detail=str(error))
    with open(args.output, 'w', encoding='utf-8', newline='\n') as stream:
        stream.writelines(encoder.iterencode(result))
        stream.write('\n')


if __name__ == '__main__':
    main()
