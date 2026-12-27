import argparse
import json
from fractions import Fraction as F
from pathlib import Path


ZERO = F(0)
ONE = F(1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(value):
    require(type(value) in (str, int, F), 'Expected an exact rational scalar')
    return F(value)


def nonnegative(value, label):
    number = rational(value)
    require(number >= 0, label + ' must be nonnegative')
    return number


def natural(value, label):
    require(type(value) is int and value >= 0, label + ' must be a nonnegative integer')
    return value


def compare(actual, expected, label):
    if type(expected) is dict:
        require(type(actual) is dict, label + ' must be an object')
        for key, value in expected.items():
            require(key in actual, label + ' is missing ' + key)
            compare(actual[key], value, label + '.' + key)
    elif type(expected) in (tuple, list):
        require(type(actual) in (tuple, list) and len(actual) == len(expected),
                label + ' has the wrong array length or type')
        for i, value in enumerate(expected):
            compare(actual[i], value, f'{label}[{i}]')
    elif type(expected) is F:
        if rational(actual) != expected:
            raise ValueError(f'{label} expected {expected}, received {actual!r}')
    elif type(actual) is not type(expected) or actual != expected:
        raise ValueError(f'{label} expected {expected!r}, received {actual!r}')


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, 'Duplicate JSON member ' + key)
        obj[key] = value
    return obj


def invalid_constant(token):
    raise ValueError('Invalid JSON number ' + token)


def read_json(path):
    with path.open('r', encoding='utf-8') as stream:
        return json.load(stream, parse_float=F, parse_constant=invalid_constant,
                         object_pairs_hook=unique_object)


class WaterModel:
    def __init__(self, data):
        self.k = natural(data['k'], 'k')
        self.t0 = natural(data['t0'], 't0')
        require(self.k >= 1 and self.t0 <= self.k, 'Invalid deadline or initial age')
        self.x0 = nonnegative(data['x0'], 'x0')
        self.capacity = nonnegative(data['capacity'], 'capacity')
        self.gamma = nonnegative(data['gamma'], 'gamma')
        require(self.gamma < 1, 'Discount must be less than one')
        self.cu = nonnegative(data['c_u'], 'c_u')
        self.cr = nonnegative(data['c_r'], 'c_r')
        self.penalty = nonnegative(data['p'], 'p')
        require(type(data['q']) is list and len(data['q']) == self.k, 'Invalid health table length')
        self.q = [nonnegative(q, 'health cost') for q in data['q']]
        require(self.q == sorted(self.q), 'Health costs decrease with age')
        require(type(data['demand']) is list and data['demand'], 'Expected a nonempty demand array')
        self.law = []
        for atom in data['demand']:
            d = nonnegative(atom['d'], 'demand')
            prob = rational(atom['prob'])
            require(prob > 0, 'Nonpositive probability')
            require(not self.law or self.law[-1][0] < d, 'Demand atoms must be strictly increasing')
            self.law.append((d, prob))
        require(sum(prob for d, prob in self.law) == 1, 'Demand mass differs from one')
        self.mean = sum(d * prob for d, prob in self.law)
        self.benchmark = (self.capacity == 1 and self.k == 2 and self.gamma == F(1, 2)
                          and (self.cu, self.cr, self.penalty) == (1, F(1, 2), 6)
                          and self.q == [1, 2] and self.law == [(0, F(1, 2)), (2, F(1, 2))])
        self.make_levels()

    def make_levels(self):
        # Euclidean remainders on exact rationals give the largest common spacing.
        step = self.capacity
        for d, prob in self.law:
            if 0 < d < self.capacity:
                a, b = step, d
                while b:
                    a, b = b, a % b
                step = a
        self.step = step
        self.grid = [ZERO] if step == 0 else [i * step for i in range(1 + int(self.capacity / step))]
        levels = set(self.grid)
        starts = [self.x0]
        if self.benchmark:
            starts.extend([F(7, 15), F(3, 4)])
        for x in starts:
            if step and x <= self.capacity:
                levels.update(x - j * step for j in range(1 + int(x // step)))
        self.levels = sorted(levels)
        self.targets = {x: [x] + [g for g in self.grid if g > x] for x in self.levels}
        self.successors = {}
        for z in self.levels:
            branches = [(d, prob, max(ZERO, z - d)) for d, prob in self.law]
            require(all(y in levels for d, prob, y in branches), 'Inventory mesh is not closed')
            self.successors[z] = branches


def cycle_at(m, trial):
    # Each pair is a stopped plan's cost before continuation and its discount to reset.
    # Select a purchase using its expectation, before choosing a successor branch.
    following = {x: (m.cr * x, ONE) for x in m.levels}
    values = [{} for t in range(m.k + 1)]
    prices = [{} for t in range(m.k)]
    values[m.k] = {x: m.cr * x + trial for x in m.levels}
    root = None
    for t in reversed(range(m.k)):
        operating = {}
        for z, branches in m.successors.items():
            cost, discount = m.cu * z, ZERO
            for d, prob, y in branches:
                consumed = z - y
                future_cost, future_discount = following[y]
                charge = m.penalty * (d - consumed) + m.q[t] * consumed
                cost += prob * (charge + m.gamma * future_cost)
                discount += prob * m.gamma * future_discount
            operating[z] = (cost, discount)
            prices[t][z] = cost + discount * trial
        current = {}
        for x in m.levels:
            # Enumerate every eligible endpoint and the exact current inventory.
            z = min(m.targets[x], key=prices[t].__getitem__)
            cost, discount = operating[z]
            cost -= m.cu * x
            if t == 0 and x == 0:
                root = (z, cost, discount)
            keep = cost + discount * trial
            stop = m.cr * x + trial
            if stop < keep:
                current[x] = (m.cr * x, ONE)
                values[t][x] = stop
            else:
                current[x] = (cost, discount)
                values[t][x] = keep
        following = current
    return root, values, prices


def verify_renewal(m, trace):
    require(type(trace) is list and trace, 'Missing renewal iterations')
    trial = m.penalty * m.mean / (1 - m.gamma)
    lower = ZERO
    for i, submitted in enumerate(trace, 1):
        (z, a, b), values, prices = cycle_at(m, trial)
        require(a >= 0 and 0 <= b <= m.gamma, 'Invalid independent fresh-cycle coefficients')
        fresh_cost = a + b * trial
        residual = trial - fresh_cost
        require(residual >= 0, 'Renewal trial fell below the fresh operating cost')
        upper = a / (1 - b)
        lower = max(lower, trial - residual / (1 - m.gamma))
        require(lower <= upper <= trial, 'Renewal bounds crossed')
        if 's' in trace[0]:
            start=trace[0].get('iteration')
            require(type(start) is int and start in (0,1), 'Invalid initial iteration number')
            require(set(submitted)=={'iteration','s','A','B','F','residual','next_s'}, 'Mixed renewal trace formats')
            compare(submitted,{'iteration':start+i-1,'s':trial,'A':a,'B':b,'F':fresh_cost,
                               'residual':-residual,'next_s':upper},f'cycle_iteration_trace[{i - 1}]')
        else:
            compare(submitted, {'iteration': i, 'trial': trial, 'F_at_trial': fresh_cost,
                                'trial_minus_F': residual, 'cycle_cost_before_continuation': a,
                                'expected_discount_to_first_reset': b, 'fresh_purchase': z,
                                'lower_bound': lower, 'repeated_cycle_upper_bound': upper},
                    f'cycle_iteration_trace[{i - 1}]')
        if residual == 0:
            require(i == len(trace), 'Trace continues after closure')
            require(lower == upper == values[0][ZERO] == trial, 'Fresh bounds did not coincide')
            return trial, z, values, prices, i
        require(upper < trial, 'Renewal improvement failed to decrease the bound')
        trial = upper
    raise ValueError('Trace ended before exact renewal closure')


def controls(m, x, t, raw_r, raw_u, raw_z, label):
    r = natural(raw_r, label + '.r')
    require(r in (0, 1), label + ' has a nonbinary reset')
    u, z = rational(raw_u), rational(raw_z)
    xi, tau = x * (1 - r), t * (1 - r)
    require(0 <= u <= m.capacity - xi and z == xi + u, label + ' violates the purchase constraints')
    require(tau + 1 <= m.k, label + ' violates the reset deadline')
    require(z in m.successors, label + ' lacks represented successors for its purchase')
    return r, u, z


def verify_table(m, cert, v, root_z, values, prices, checks):
    compare(cert['inventory_levels_in_row_order'], m.levels, 'inventory levels')
    compare(cert['columns'], ['J', 'r', 'u', 'z', 'minimum_keep_cost', 'minimum_reset_cost'], 'columns')
    rows = cert['rows_by_age_starting_at_zero']
    require(type(rows) is list and len(rows) == m.k + 1, 'Wrong number of age layers')
    fresh_min = min(prices[0][g] for g in m.grid)
    require(fresh_min == prices[0][root_z] == v, 'Fresh purchase fails the independent minimum')
    comparisons = len(m.grid)
    max_bellman = ZERO
    max_action = ZERO
    actions = {}
    for t, layer in enumerate(rows):
        require(type(layer) is list and len(layer) == len(m.levels), f'Wrong inventory count at age {t}')
        for x, row in zip(m.levels, layer):
            label = f'certificate age {t}, inventory {x}'
            require(type(row) is list and len(row) == 6, label + ' has malformed columns')
            reported = rational(row[0])
            r, u, z = controls(m, x, t, row[1], row[2], row[3], label)
            reset = m.cr * x + fresh_min
            keep = None
            optimum = reset
            if t < m.k:
                candidates = m.targets[x]
                comparisons += len(candidates)
                keep = min(prices[t][g] for g in candidates) - m.cu * x
                optimum = min(reset, keep)
            compare(row[4], keep, label + ' minimum keep cost')
            compare(row[5], reset, label + ' minimum reset cost')
            require(values[t][x] == optimum, label + ' disagrees with the closed-cycle optimum')
            if r:
                require(z == root_z, label + ' reset purchase differs from the fresh plan')
                selected = m.cr * x + prices[0][z]
            else:
                selected = prices[t][z] - m.cu * x
            max_bellman = max(max_bellman, abs(reported - optimum))
            max_action = max(max_action, abs(reported - selected))
            compare(reported, optimum, label + ' value')
            compare(selected, optimum, label + ' selected action cost')
            actions[t, x] = (r, u, z)
    compare(cert, {'fresh_and_keep_targets_compared': comparisons,
                   'max_absolute_Bellman_residual': max_bellman,
                   'max_absolute_selected_action_residual': max_action}, 'certificate')
    checks.append({'check': 'All Bellman minima and selected physical actions', 'states': len(actions),
                   'fresh_and_keep_targets_compared': comparisons, 'maximum_value_error': max_bellman,
                   'maximum_action_error': max_action, 'deadline_resets_checked': len(m.levels)})
    return actions


def verify_decision(m, values, x, t, action, optimum, submitted, label):
    r, u, z = controls(m, x, t, *action, label)
    xi, tau = x * (1 - r), t * (1 - r)
    purchase, purge = m.cu * u, m.cr * x * r
    stage_mean, next_mean = ZERO, ZERO
    outcomes = []
    for d, prob in m.law:
        diff = z - d
        y = max(diff, ZERO)
        shortage = -min(diff, ZERO)
        consumed = z - y
        health_cost, shortage_cost = m.q[tau] * consumed, m.penalty * shortage
        stage = purchase + purge + shortage_cost + health_cost
        future = values[tau + 1][y]
        stage_mean += prob * stage
        next_mean += prob * future
        outcomes.append({'demand': d, 'prob': prob, 'next_x': y, 'next_t': tau + 1,
                         'shortage': shortage, 'consumption': consumed, 'shortage_cost': shortage_cost,
                         'health_cost': health_cost, 'stage_cost': stage, 'next_value': future})
    discounted = m.gamma * next_mean
    compare(stage_mean + discounted, optimum, label + ' expected total')
    record = {'x': x, 't': t, 'value': optimum, 'r': r, 'xi': xi, 'tau': tau, 'u': u, 'z': z,
              'purchase_cost': purchase, 'purge_cost': purge, 'expected_stage_cost': stage_mean,
              'discounted_expected_next_value': discounted, 'outcomes': outcomes}
    compare(submitted, record, label)
    return record


def special_cases(m, v, initial, checks):
    def breakpoints(x):
        return {x, m.capacity} | {d for d, prob in m.law if x <= d <= m.capacity}

    def day(x, t, z):
        return m.cu * (z - x) + sum(prob * (m.penalty * max(d - z, ZERO) + m.q[t] * min(z, d))
                                    for d, prob in m.law)

    if m.k == 1:
        def one_cycle(z):
            leftovers = sum(prob * max(z - d, ZERO) for d, prob in m.law)
            return day(ZERO, 0, z) + m.gamma * m.cr * leftovers
        single = min(one_cycle(z) for z in breakpoints(ZERO)) / (1 - m.gamma)
        compare(v, single, 'one-day renewal formula')
        checks.append({'check': 'One-day renewal with discounted compulsory purge', 'fresh_value': single})
    if m.gamma == 0:
        fresh = min(day(ZERO, 0, z) for z in breakpoints(ZERO))
        best = m.cr * m.x0 + fresh
        if m.x0 <= m.capacity and m.t0 < m.k:
            best = min(best, min(day(m.x0, m.t0, z) for z in breakpoints(m.x0)))
        compare(v, fresh, 'zero-discount fresh minimum')
        compare(initial, best, 'zero-discount initial minimum')
        checks.append({'check': 'Zero-discount minima at demand breakpoints', 'fresh': fresh, 'initial': best})


def verify_benchmark(m, v, initial, values, actions, fresh_record, block, checks):
    # Expand the two-day tree by combining child plans one demand outcome at a time.
    def enumerate_plans(x, t, force_operation):
        plans = [] if force_operation else [(m.cr * x, ONE)]
        if t == m.k or x > m.capacity:
            return plans
        for z in sorted({x, m.capacity}):
            partial = [(m.cu * (z - x), ZERO)]
            for d, prob in m.law:
                y = max(ZERO, z - d)
                charge = m.penalty * max(ZERO, d - z) + m.q[t] * min(z, d)
                children = enumerate_plans(y, t + 1, False)
                partial = [(a + prob * (charge + m.gamma * child_a), b + prob * m.gamma * child_b)
                           for a, b in partial for child_a, child_b in children]
            plans.extend(partial)
        return plans

    roots = enumerate_plans(ZERO, 0, True)
    starts = enumerate_plans(m.x0, m.t0, False)
    root_value = min(a / (1 - b) for a, b in roots)
    start_value = min(a + b * root_value for a, b in starts)
    require(len(roots) == 15 and root_value == v == F(177, 20), 'Fresh benchmark enumeration failed')
    compare(initial, start_value, 'enumerated initial benchmark value')
    crossing = F(7, 15)
    for x in m.levels:
        compare(values[1][x], min(v + x / 2, F(41, 8) + v / 2 - x), 'analytic age-one branches')
    tied = v + crossing / 2
    require(tied == F(41, 8) + v / 2 - crossing == F(109, 12), 'Analytic crossing failed')
    compare(block, {'analytic_fresh_value': F(177, 20), 'enumerated_fresh_value': root_value,
                    'enumerated_initial_value': start_value, 'fresh_trees_enumerated': len(roots),
                    'initial_trees_enumerated': len(starts),
                    'age_one_crossing': {'x': crossing, 'keep_cost': tied, 'reset_cost': tied}}, 'benchmark')
    cases = [('age_one_empty', ZERO, 1, (1, ONE, ONE)), ('age_one_full', ONE, 1, (0, ZERO, ONE)),
             ('age_one_partial', F(3, 4), 1, (0, F(1, 4), ONE)),
             ('action_after_two_zeros', ONE, 2, (1, ONE, ONE))]
    records = {}
    for name, x, t, expected_action in cases:
        compare(actions[t, x], expected_action, name + ' analytic action')
        records[name] = verify_decision(m, values, x, t, actions[t, x], values[t][x], block[name], name)
    compare(values[1][F(3, 4)], F(44, 5), 'analytic partial-inventory value')
    compare(fresh_record['u'], ONE, 'benchmark fresh purchase')
    first = fresh_record['outcomes'][0]
    second = records['age_one_full']['outcomes'][0]
    compare(first, {'demand': ZERO, 'next_x': ONE, 'next_t': 1}, 'first zero demand')
    compare(second, {'demand': ZERO, 'next_x': ONE, 'next_t': 2}, 'second zero demand')
    mass = first['prob'] * second['prob']
    require(mass == F(1, 4) and records['action_after_two_zeros']['purge_cost'] == F(1, 2),
            'Two-zero path probability or compulsory purge cost disagrees')
    compare(block['two_zero_demands_probability'], mass, 'two-zero path probability')
    checks.append({'check': 'Benchmark enumeration, analytic age-one branches and forced-purge path',
                   'fresh_plans': len(roots), 'initial_plans': len(starts), 'fresh_value': root_value,
                   'initial_value': start_value, 'crossing_inventory': crossing, 'tied_cost': tied,
                   'two_zero_probability': mass, 'terminal_purge_cost': records['action_after_two_zeros']['purge_cost']})


def _verify_reachable(m,sol,v,initial,root_z,values,prices,daily,checks):
    # A pre-demand policy must specify every reachable state. Recompute the
    # full value envelope independently, then close its submitted support
    # under every positive-probability outcome using exact rationals.
    cert=sol['certificate']
    compare(sol,{'objective':initial,'fresh_value':v,'daily_flush_zero_purchase_initial_bound':daily,
                 'initial_bounds':{'lower':initial,'upper':initial},'fresh_bounds':{'lower':v,'upper':v}},'solution')
    final=sol['cycle_iteration_trace'][-1]
    compare(cert,{'A':rational(final['A']),'B':rational(final['B']),'F_v':v,
                  'residual':ZERO,'grid_step':m.step},'renewal certificate')
    rows={}
    for row in cert['policy']:
        x=rational(row['x']);t=natural(row['t'],'age')
        require((t,x) not in rows and t<=m.k and x>=0,'Duplicate or out-of-domain policy state')
        r,u,z=controls(m,x,t,row['r'],row['u'],row['z'],'reachable action')
        optimum=m.cr*x+v if x>m.capacity else values[t][x]
        if r:require(z==root_z,'Inconsistent fresh purchase after reset')
        actual=m.cr*x+prices[0][z] if r else prices[t][z]-m.cu*x
        compare(row['value'],optimum,'reachable value')
        require(actual==optimum,'Action cost differs from independent Bellman minimum')
        rows[t,x]=(r,u,z)
    todo=[(0,ZERO),(m.t0,m.x0)];seen=set()
    while todo:
        key=todo.pop()
        if key in seen:continue
        require(key in rows,f'Missing reachable policy state {key}')
        seen.add(key)
        t,x=key;r,u,z=rows[key]
        todo.extend(((1-r)*t+1,max(ZERO,z-d)) for d,prob in m.law if prob>0)
    require(seen==set(rows),'Unreachable rows in declared reachable support')
    for key,label in (((0,ZERO),'fresh_decision'),((m.t0,m.x0),'initial_decision')):
        r,u,z=rows[key];compare(sol[label],dict(r=r,u=u,z=z),label)
    compare(sol['dimensions'],{'k':m.k,'demand_support':len(m.law),'grid_step':m.step,
                               'grid_points':len(m.grid),'reachable_states':len(seen)},'dimensions')
    special_cases(m,v,initial,checks)
    checks.append({'check':'Exact closed reachable policy against full Bellman envelope',
                   'states':len(seen),'objective':initial,'fresh_value':v,
                   'initial_lower_and_upper':[initial, initial]})


def verify(data, solution, checks):
    if 'paper' in data:
        compare(data['paper'], 29, 'paper')
    compare(solution, {'instance_id': data['instance_id'], 'status': 'optimal'}, 'solution')
    m = WaterModel(data)
    checks.append({'check': 'Exact input law, age domain and monotone health costs',
                   'capacity': m.capacity, 'k': m.k, 'gamma': m.gamma, 'x0': m.x0, 't0': m.t0,
                   'c_u': m.cu, 'c_r': m.cr, 'p': m.penalty, 'q': m.q, 'demand_and_probability': m.law,
                   'total_probability': sum(prob for d, prob in m.law), 'mean_demand': m.mean})
    v, root_z, values, prices, iterations = verify_renewal(m, solution['cycle_iteration_trace'])
    initial = m.cr * m.x0 + v if m.x0 > m.capacity else values[m.t0][m.x0]
    daily = m.cr * m.x0 + m.penalty * m.mean / (1 - m.gamma)
    require(0 <= initial <= daily, 'Initial optimum violates the feasible daily-flush bound')
    if (not m.benchmark and solution.get('certificate',{}).get('method')=='exact_rational_cycle_fixed_point'
            and 's' in solution['cycle_iteration_trace'][0]):
        return _verify_reachable(m,solution,v,initial,root_z,values,prices,daily,checks)
    compare(solution, {'objective': initial, 'initial_bounds': [initial, initial], 'fresh_value': v,
                       'fresh_bounds': [v, v], 'daily_flush_zero_purchase_initial_bound': daily}, 'solution')
    checks.append({'check': 'Exact renewal closure and initial stopped-plan minimum',
                   'iterations': iterations, 'fresh_lower_and_upper': [v, v],
                   'initial_lower_and_upper': [initial, initial], 'feasible_daily_flush_bound': daily})
    n, atoms = len(m.levels), len(m.law)
    dims = {'capacity': m.capacity, 'k': m.k, 'demand_atoms': atoms, 'q_entries': len(m.q),
            'mesh_spacing': m.step, 'regular_mesh_endpoints': len(m.grid), 'inventory_levels': n,
            'off_mesh_levels_within_capacity': n - len(m.grid), 'age_layers': m.k + 1,
            'states_in_table': n * (m.k + 1), 'initial_state_above_capacity': m.x0 > m.capacity,
            'compulsory_reset_rows': n, 'target_costs_per_sweep': m.k * n,
            'target_demand_branches_per_sweep': m.k * n * atoms, 'cycle_iterations': iterations}
    compare(solution['dimensions'], dims, 'dimensions')
    checks.append({'check': 'Instance dimensions and trace length', 'measurements': dims})
    actions = verify_table(m, solution['certificate'], v, root_z, values, prices, checks)
    fresh_record = verify_decision(m, values, ZERO, 0, (0, root_z, root_z), v,
                                   solution['fresh_decision'], 'fresh_decision')
    initial_action = (1, root_z, root_z) if m.x0 > m.capacity else actions[m.t0, m.x0]
    initial_record = verify_decision(m, values, m.x0, m.t0, initial_action, initial,
                                     solution['initial_decision'], 'initial_decision')
    checks.append({'check': 'Pre-demand actions, costs and all atom-specific successors',
                   'branches_checked': 2 * atoms, 'fresh_purchase': fresh_record['u'],
                   'initial_reset': initial_record['r'], 'initial_purchase': initial_record['u'],
                   'initial_expected_stage_cost': initial_record['expected_stage_cost'],
                   'initial_discounted_continuation': initial_record['discounted_expected_next_value']})
    special_cases(m, v, initial, checks)
    if m.benchmark:
        verify_benchmark(m, v, initial, values, actions, fresh_record, solution['benchmark_validation'], checks)
    else:
        require('benchmark_validation' not in solution, 'Benchmark evidence attached to a different model')


def encode(value):
    if type(value) is F:
        return str(value)
    raise TypeError('Unexpected measurement type')


def mesh_inventory(data):
    """The exact lot mesh plus the starting inventory's half-lot coset."""
    import numpy as np
    from math import lcm, gcd
    from functools import reduce
    F = __import__("fractions").Fraction
    cap, initial = F(data["capacity"]), F(data["x0"])
    demand = [F(a["d"]) for a in data["demand"]]
    mass = [F(a["prob"]) for a in data["demand"]]
    k = data["k"]
    age = data["t0"]
    q = list(map(F,data["q"]))
    gamma, cu, cr, penalty = map(F,(data["gamma"],data["c_u"],data["c_r"],data["p"]))
    if not (type(k) is int and k>=1 and type(age) is int and 0<=age<=k and
            len(q)==k and q==sorted(q) and min(q)>=0 and 0<=gamma<1 and
            min(cu,cr,penalty)>=0 and 0<=initial<=cap and cap>0 and
            demand==sorted(set(demand)) and min(demand)>=0 and min(mass)>0 and sum(mass)==1):
        raise ValueError("Invalid finite reset-inventory input")
    basis=[cap]+[d for d in demand if 0<d<cap]
    den=lcm(*(x.denominator for x in basis))
    step=F(reduce(gcd,(int(x*den) for x in basis)),den)
    half=step/2
    if any((x/half).denominator!=1 for x in demand+[initial]):
        raise ValueError("This packed backend requires the initial state and atoms on the half-lot mesh")
    n=int(cap/half)+1
    indices=np.arange(n,dtype=np.int64)
    current=int(initial/half)
    mask=((indices%2)==0) | (((current%2)==1) & (indices<=current))
    endpoints=np.flatnonzero(mask)
    slots=indices.astype(object)
    atoms=[int(x/half) for x in demand]
    weights_den=lcm(*(w.denominator for w in mass))
    weights=[int(w*weights_den) for w in mass]
    children=[np.maximum(0,indices-d) for d in atoms]
    if any(not np.all(mask[child[endpoints]]) for child in children):
        raise ValueError("The marked inventory mesh must contain every positive-mass successor")
    mean=sum(w*d for w,d in zip(mass,demand))
    return dict(np=np,F=F,half=half,q=q,gamma=gamma,cu=cu,cr=cr,penalty=penalty,
                atoms=atoms,weights=weights,wd=weights_den,children=children,x=slots,
                indices=indices,endpoints=endpoints,current=current,age=age,k=k,n=n,mean=mean)


def inventory_layer(g,t,next_values,next_den):
    """Integer numerators of order, keep, and purge costs with a single denominator."""
    from math import lcm
    x=g["x"];half=g["half"];gamma=g["gamma"];wp=g["wd"];q=g["q"][t]
    coeffs=[half*g["cu"],half*g["cr"],half*g["penalty"]/wp,half*q/wp,gamma/(next_den*wp)]
    den=lcm(*(v.denominator for v in coeffs))
    buy,discard,short,hold,discount=(int(v*den) for v in coeffs)
    base=x*buy
    h=base.copy()
    for d,w,child in zip(g["atoms"],g["weights"],g["children"]):
        lost=g["np"].maximum(d-g["indices"],0).astype(object)
        consumed=g["np"].minimum(g["indices"],d).astype(object)
        h+=w*(short*lost+hold*consumed+discount*next_values[child])
    return den,h,base,x*discard


def inventory_terminal(g,trial):
    from math import lcm
    unit=g["cr"]*g["half"]
    den=lcm(unit.denominator,trial.denominator)
    return g["x"]*int(unit*den)+int(trial*den),den




def verify_inventory_mesh(data,solution,checks):
    """Revalue the submitted policy and test each action against the Bellman inequalities."""
    import base64
    import zlib
    from math import lcm
    g=mesh_inventory(data)
    np=g['np']; F=g['F']; points=g['endpoints']
    n=len(points); count=(g['k']+1)*n
    if solution.get('instance_id')!=data['instance_id'] or solution.get('status')!='optimal':
        raise ValueError('Incorrect instance or claim')
    if len(solution['actions_by_age'])!=g['k'] or solution['dimensions']['value_coordinates']!=count or solution['dimensions']['bellman_rows']!=count:
        raise ValueError('Incomplete Bellman table')
    trial=F(solution['fresh_value']);values,den=inventory_terminal(g,trial)
    if g['age']==g['k']:initial=F(int(values[g['current']]),den)
    for t in reversed(range(g['k'])):
        raw=base64.b64decode(solution['actions_by_age'][t],validate=True)
        dec=zlib.decompressobj(); decoded=dec.decompress(raw,4*n+1)
        if len(decoded)!=4*n or not dec.eof or dec.unused_data:raise ValueError('Wrong action row length')
        actions=np.frombuffer(decoded,dtype='<i4')
        reset=actions==-1
        admissible=reset | ((actions>=points)&(actions<g['n'])&((actions==points)|(actions%2==0)))
        if not np.all(admissible):raise ValueError('Submitted purchase or purge violates the inventory range')
        dh,h,buy,discard=inventory_layer(g,t,values,den)
        den=lcm(dh,trial.denominator);scale=den//dh
        h*=scale;buy*=scale;cost_reset=discard[points]*scale+int(trial*den)
        # A purchase can reach its current off-grid point or a grid boundary above it.
        lower=np.minimum.accumulate(h[::2][::-1])[::-1][(points+1)//2]
        least_keep=np.minimum(h[points],lower)-buy[points]
        chosen=np.where(reset,cost_reset,h[np.maximum(actions,0)]-buy[points])
        if np.any(chosen>least_keep) or np.any(chosen>cost_reset):raise ValueError('A cheaper admissible action exists')
        # All positive-mass successors of a valid point belong to this same mesh.
        values=np.zeros(g['n'],dtype=object);values[points]=chosen
        if t==g['age']:initial=F(int(values[g['current']]),den)
        if t==0:
            root=solution['fresh_target_half_lots']
            if type(root) is not int or not 0<=root<g['n'] or root%2 or h[root]!=min(h[::2]) or F(int(h[root]),den)!=trial:
                raise ValueError('The renewal value or fresh order violates its Bellman equation')
    if initial!=F(solution['objective']):raise ValueError('The claimed initial value differs from the submitted policy')
    checks.append(dict(check='Exact policy value, purchase, purge and renewal inequalities on every inventory-age state',states_checked=count,objective=str(initial),fresh_value=str(trial)))


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--solution', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    report = {'instance_id': None, 'passed': False, 'checks': [], 'limitations': [
        'Values are conditional on the supplied finite rational i.i.d. demand law.',
        'No approved historical tier or iteration threshold was supplied.'
    ]}
    try:
        data = read_json(args.instance)
        require(type(data) is dict and type(data.get('instance_id')) is str and data['instance_id'],
                'Expected an instance object with a nonempty string identifier')
        report['instance_id'] = data['instance_id']
        if data.get('mesh_encoding')=='integer_half_lots_v1':
            verify_inventory_mesh(data,read_json(args.solution),report['checks'])
        else:
            verify(data,read_json(args.solution),report['checks'])
        report['passed'] = True
    except (OSError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, RecursionError) as exc:
        report['checks'].append({'check': 'Verification failed', 'error': type(exc).__name__, 'detail': str(exc)})
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(report, stream, default=encode, allow_nan=False, indent=2)
        stream.write('\n')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
