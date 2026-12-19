#!/usr/bin/env python3
"""04_instance_generator.py

Generate ten inputs for the supplied literal integrated SAA formulation.
Uses only Python's standard library. No optimizer is invoked.

All witness claims written to metadata follow checks performed at runtime.
The internal checker is not the independently reviewed pipeline verifier.
A finite-M witness does not establish global big-M logical equivalence.
"""

import argparse
import bisect
import copy
import hashlib
import json
import math
from pathlib import Path
import random


BUDGET = {'variables': 6000, 'constraints': 100000, 'serialized_bytes': 4 * 1024 * 1024}
TIERS = [('small', 3, 5, 2, 4, 3),
         ('medium', 4, 10, 2, 9, 5),
         ('large', 3, 20, 2, 19, 10)]
AXES = {
    'x': ['origin', 'destination', 'pair_index'],
    'y': ['origin', 'destination', 'pair_index'],
    'hat_y': ['origin', 'destination', 'pair_index'],
    'z': ['customer', 'pair_index'], 'u': ['pair_index'],
    'e': ['node', 'pair_index'], 'w': ['node', 'pair_index'],
    'lambda': ['customer', 'pair_index'],
    'omega': ['node', 'pair_index', 'scenario_index'],
    'delta_minus': ['customer', 'scenario_index'],
    'delta_plus': ['customer', 'scenario_index'],
    'delta': ['pair_index', 'scenario_index'],
    'tau': ['node', 'pair_index', 'scenario_index'],
    'hat_tau': ['node', 'pair_index', 'scenario_index'],
    'phi': ['node', 'scenario_index'],
    'bar_tau': ['node', 'pair_index', 'scenario_index'],
    'alpha': ['customer', 'scenario_index'],
    'beta': ['customer', 'scenario_index'],
    'gamma': ['customer', 'pair_index', 'scenario_index'],
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(value):
    raw = json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)
    return hashlib.sha256(raw.encode('utf-8')).hexdigest()


def numeric_range(values):
    values = list(values)
    need(bool(values), 'Empty numeric statistic')
    need(all(math.isfinite(v) for v in values), 'Nonfinite numeric statistic')
    return {'minimum': min(values), 'maximum': max(values),
            'count': len(values), 'distinct_values': len(set(values)),
            'nonzero_count': sum(v != 0 for v in values)}


def finite_tree(value):
    if isinstance(value, dict):
        for item in value.values():
            finite_tree(item)
    elif isinstance(value, list):
        for item in value:
            finite_tree(item)
    elif isinstance(value, float):
        need(math.isfinite(value), 'Nonfinite JSON value')


def counts(n, m, d, S):
    a = n * n + n + 1
    binary = m * (3 * a + n + 1) + S * n * (m + 2)
    integer = n * m
    continuous = 2 * (n + 1) * m + S * (m * (4 * n + 5) + 3 * n + 1)
    r0 = m * (5 * n + 7 + (6 * n + 1) * d) + 4 * n - d
    rs = m * (4 * n * n + 11 * n + 6 + (6 * n + 2) * d) + 9 * n
    return {'arcs': a, 'variables': binary + integer + continuous,
            'binary_variables': binary, 'general_integer_variables': integer,
            'continuous_variables': continuous, 'first_stage_constraints': r0,
            'constraints_per_scenario': rs, 'constraints': r0 + S * rs}


def plan_sizes():
    plans = []
    offset = 0
    for size, repetitions, n, m, d, S in TIERS:
        c = counts(n, m, d, S)
        # Includes eligibility labels; excludes metadata and string identifiers.
        leaves = c['arcs'] * (6 + 2 * S) + 2 * (n + 2) + 4 * n + 2 * d + m + 17
        estimated_bytes = 128 * leaves + 96 * c['variables'] + 262144
        need(c['variables'] <= BUDGET['variables'], 'Variable planning budget exceeded')
        need(c['constraints'] <= BUDGET['constraints'], 'Row planning budget exceeded')
        need(estimated_bytes <= BUDGET['serialized_bytes'], 'Serialization planning budget exceeded')
        for index in range(1, repetitions + 1):
            plans.append({'instance_id': f'{size}_{index:02d}', 'size': size,
                          'n': n, 'm': m, 'd': d, 'S': S, 'offset': offset,
                          'counts': c.copy(), 'numeric_leaf_estimate': leaves,
                          'serialized_byte_estimate': estimated_bytes})
            offset += 1
    scales = [p['counts']['variables'] for p in plans]
    need(len(plans) == 10, 'Incorrect instance count')
    need(scales[:3] == sorted(scales[:3]), 'Small ordering')
    need(scales[3:7] == sorted(scales[3:7]), 'Medium ordering')
    need(scales[7:] == sorted(scales[7:]), 'Large ordering')
    need(max(scales[:3]) < min(scales[3:7]), 'Small/medium separation')
    need(max(scales[3:7]) < min(scales[7:]), 'Medium/large separation')
    return plans


def arcs(n):
    return [(i, j) for i in range(n + 1) for j in range(1, n + 2) if i != j]


def nested_arc(n, function):
    return {str(i): {str(j): function(i, j)
                     for j in range(1, n + 2) if i != j}
            for i in range(n + 1)}


def generate_primitives(plan, seed):
    rng = random.Random(seed)
    n, m, d, S = (plan[key] for key in ('n', 'm', 'd', 'S'))
    A = arcs(n)
    pairs = [f'pair_{k + 1:02d}' for k in range(m)]
    scenarios = [f'scenario_{q + 1:02d}' for q in range(S)]
    eligible = sorted(rng.sample(range(1, n + 1), d))
    locations = {'0': [0.0, 0.0]}
    coordinate_attempts = 0
    for i in range(1, n + 1):
        for unused in range(10000):
            coordinate_attempts += 1
            point = [rng.uniform(-6.0, 6.0), rng.uniform(-6.0, 6.0)]
            if all(math.dist(point, old) >= 0.35 for old in locations.values()):
                locations[str(i)] = point
                break
        else:
            raise RuntimeError('Separated-coordinate sampling budget exhausted')
    locations[str(n + 1)] = locations['0'].copy()
    truck = nested_arc(n, lambda i, j: sum(abs(locations[str(i)][h] - locations[str(j)][h])
                                         for h in range(2)))
    drone = nested_arc(n, lambda i, j: math.hypot(
        locations[str(i)][0] - locations[str(j)][0],
        locations[str(i)][1] - locations[str(j)][1]))
    distributions = {str(i): {} for i in range(n + 1)}
    sampled = {q: {str(i): {} for i in range(n + 1)} for q in scenarios}
    for i, j in A:
        low = rng.uniform(18.0, 28.0)
        support = [low, low + rng.uniform(8.0, 18.0)]
        probability = rng.uniform(0.40, 0.60)
        probabilities = [probability, 1.0 - probability]
        cumulative = [math.fsum(probabilities[:h + 1]) for h in range(2)]
        draws = {}
        for q in scenarios:
            u = rng.random()
            draws[q] = u
            sampled[q][str(i)][str(j)] = support[bisect.bisect_right(cumulative, u)]
        distributions[str(i)][str(j)] = {
            'support': support, 'probabilities': probabilities, 'uniforms': draws}
    demand = {str(i): rng.uniform(0.8, 1.6) for i in range(1, n + 1)}
    service = {str(i): rng.uniform(0.40, 0.90) for i in range(1, n + 1)}
    drone_service = {str(i): rng.uniform(0.30, 0.55) for i in eligible}
    lower = {str(i): rng.uniform(0.15, 0.55 * n) for i in range(1, n + 1)}
    upper = {str(i): lower[str(i)] + rng.uniform(0.35, 1.10) for i in range(1, n + 1)}
    ce = rng.uniform(0.35, 0.85)
    cl = ce + rng.uniform(0.8, 1.6)
    data = {
        'n': n, 'drone_eligible_customers': eligible, 'vehicle_pairs': pairs,
        'scenarios': scenarios, 'network': {'locations': locations},
        'speed_distributions': distributions,
        'drone_speed': rng.uniform(50.0, 65.0),
        'demand': demand, 'truck_service_time': service,
        'drone_service_time': drone_service,
        'drone_capacity': rng.uniform(1.7, 2.4),
        'battery_capacity': rng.uniform(1.1, 1.5),
        'launch_time': rng.uniform(0.12, 0.28),
        'retrieval_time': rng.uniform(0.10, 0.25),
        'window_start': lower, 'window_end': upper,
        'depot_window_end': rng.uniform(0.40 * n, 0.70 * n),
        'source_constants': {'depot_truck_service_time': 0},
        'costs': {'truck_distance': rng.uniform(0.7, 1.3),
                  'drone_time': rng.uniform(0.25, 0.75),
                  'deployment': rng.uniform(4.0, 10.0),
                  'earliness': ce, 'lateness': cl,
                  'return_lateness': {k: cl + rng.uniform(1.0, 2.5) for k in pairs}},
        'derived': {'scenario_count': S, 'scenario_weight': 1.0 / S,
                    'truck_distance': truck, 'drone_distance': drone,
                    'truck_speed': sampled},
        'formula_sources': [],
    }
    max_tt = max(truck[str(i)][str(j)] / distributions[str(i)][str(j)]['support'][0]
                 for i, j in A)
    max_td = max(drone[str(i)][str(j)] / data['drone_speed'] for i, j in A)
    # A bound on the explicitly constructed schedules, not a bound added to
    # any model variable and not a claim about all feasible schedules.
    H = (n + 2) * (max(service.values()) + max_tt + 2 * max_td
                   + max(drone_service.values()) + data['launch_time']
                   + data['retrieval_time'])
    data['big_m'] = 4.0 * (H + max(upper.values()) + data['depot_window_end']
                           + data['drone_capacity'] + data['battery_capacity']
                           + max(demand.values()) + 1.0)
    provenance = {'coordinate_draw_attempts': coordinate_attempts,
                  'construction_schedule_envelope': H,
                  'truck_capacity_utilization_target': rng.uniform(0.82, 0.92)}
    return data, provenance


def parse_and_check(data, require_capacity=True):
    n = data['n']
    N, Nc, Ns, Ne = list(range(n + 2)), list(range(1, n + 1)), list(range(n + 1)), list(range(1, n + 2))
    A = arcs(n)
    Nd = data['drone_eligible_customers']
    K, Xi = data['vehicle_pairs'], data['scenarios']
    m, S = len(K), len(Xi)
    need(n >= 1 and m == 2 and S >= 2, 'Invalid planned dimensions')
    need(len(set(K)) == m and len(set(Xi)) == S, 'Duplicate identifiers')
    need(len(Nd) == len(set(Nd)) and set(Nd) <= set(Nc) and Nd, 'Invalid eligibility')
    need(data['source_constants']['depot_truck_service_time'] == 0, 'Depot convention changed')
    need(data['derived']['scenario_count'] == S, 'Scenario count mismatch')
    need(data['derived']['scenario_weight'] == 1.0 / S, 'Scenario weight mismatch')

    def node_table(name, indices, positive=False):
        table = data[name]
        need(set(table) == {str(i) for i in indices}, name + ' keys')
        answer = {i: table[str(i)] for i in indices}
        for v in answer.values():
            need(isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v), name + ' number')
            if positive:
                need(v > 0, name + ' positivity')
        return answer

    loc = data['network']['locations']
    need(set(loc) == {str(i) for i in N}, 'Location keys')
    need(loc['0'] == [0.0, 0.0] and loc[str(n + 1)] == loc['0'], 'Depot copies')
    for i in Nc:
        need(all(math.dist(loc[str(i)], loc[str(j)]) >= 0.35 - 1e-12
                 for j in range(i)), 'Location separation')
    r, td, tt = {}, {}, {}
    need(set(data['derived']['truck_speed']) == set(Xi), 'Speed scenario keys')
    for obj in [data['derived']['truck_distance'], data['derived']['drone_distance'],
                data['speed_distributions']] + list(data['derived']['truck_speed'].values()):
        need(set(obj) == {str(i) for i in Ns}, 'Arc origin keys')
        for i in Ns:
            need(set(obj[str(i)]) == {str(j) for j in Ne if i != j}, 'Arc destination keys')
    for i, j in A:
        dx, dy = (loc[str(i)][h] - loc[str(j)][h] for h in range(2))
        rij, dij = abs(dx) + abs(dy), math.hypot(dx, dy)
        need(data['derived']['truck_distance'][str(i)][str(j)] == rij, 'Truck metric mismatch')
        need(data['derived']['drone_distance'][str(i)][str(j)] == dij, 'Drone metric mismatch')
        r[i, j] = rij
        td[i, j] = dij / data['drone_speed']
        distribution = data['speed_distributions'][str(i)][str(j)]
        support, probability = distribution['support'], distribution['probabilities']
        need(len(support) == 2 and 0 < support[0] < support[1], 'Speed support')
        need(len(probability) == 2 and min(probability) > 0, 'Speed probabilities')
        need(abs(math.fsum(probability) - 1.0) <= 1e-12, 'Probability sum')
        need(set(distribution['uniforms']) == set(Xi), 'Uniform keys')
        cumulative = [math.fsum(probability[:h + 1]) for h in range(2)]
        for q, identifier in enumerate(Xi):
            u = distribution['uniforms'][identifier]
            need(0 <= u < 1, 'Uniform range')
            h = bisect.bisect_right(cumulative, u)
            need(h < len(support), 'Inverse CDF endpoint')
            v = data['derived']['truck_speed'][identifier][str(i)][str(j)]
            need(v == support[h], 'Sampled speed mismatch')
            tt[i, j, q] = rij / v
    demand = node_table('demand', Nc, True)
    service = node_table('truck_service_time', Nc, True)
    service[0] = 0.0
    ds = node_table('drone_service_time', Nd, True)
    lower, upper = node_table('window_start', Nc), node_table('window_end', Nc)
    need(all(lower[i] <= upper[i] for i in Nc), 'Window ordering')
    for key in ('drone_speed', 'drone_capacity', 'battery_capacity', 'launch_time', 'retrieval_time', 'big_m'):
        need(math.isfinite(data[key]) and data[key] > 0, key + ' positivity')
    need(data['depot_window_end'] >= 0, 'Depot window')
    if require_capacity:
        need(math.isfinite(data['truck_capacity']) and data['truck_capacity'] > 0, 'Truck capacity')
    costs = data['costs']
    need(set(costs['return_lateness']) == set(K), 'Return cost keys')
    need(all(costs[key] > 0 for key in ('truck_distance', 'drone_time', 'deployment', 'earliness', 'lateness')), 'Positive costs')
    need(costs['earliness'] < costs['lateness'] < min(costs['return_lateness'].values()), 'Penalty ordering')
    finite_tree(data)
    return {'n': n, 'N': N, 'Nc': Nc, 'Ns': Ns, 'Ne': Ne, 'A': A, 'Nd': Nd,
            'eligible': set(Nd), 'K': K, 'Xi': Xi, 'm': m, 'S': S,
            'r': r, 'td': td, 'tt': tt, 'demand': demand, 'service': service,
            'ds': ds, 'lower': lower, 'upper': upper, 'costs': costs,
            'W': data.get('truck_capacity'), 'Wd': data['drone_capacity'],
            'B': data['battery_capacity'], 'M': data['big_m'],
            'launch': data['launch_time'], 'retrieval': data['retrieval_time'],
            'depot_end': data['depot_window_end'],
            'counts': counts(n, m, len(Nd), S)}


def variable_keys(p):
    A, Nc, Ns, Ne = (p[k] for k in ('A', 'Nc', 'Ns', 'Ne'))
    K, Q = range(p['m']), range(p['S'])
    result = {}
    for f in ('x', 'y', 'hat_y'):
        result[f] = [(i, j, k) for i, j in A for k in K]
    result['z'] = [(i, k) for i in Nc for k in K]
    result['u'] = [(k,) for k in K]
    for f in ('e', 'w'):
        result[f] = [(i, k) for i in Ns for k in K]
    result['lambda'] = [(i, k) for i in Nc for k in K]
    for f in ('omega', 'bar_tau'):
        result[f] = [(i, k, q) for i in Ns for k in K for q in Q]
    for f in ('tau', 'hat_tau'):
        result[f] = [(i, k, q) for i in Ne for k in K for q in Q]
    for f in ('delta_minus', 'delta_plus', 'alpha', 'beta'):
        result[f] = [(i, q) for i in Nc for q in Q]
    result['delta'] = [(k, q) for k in K for q in Q]
    result['phi'] = [(i, q) for i in Ns for q in Q]
    result['gamma'] = [(i, k, q) for i in Nc for k in K for q in Q]
    return result


def nearest_order(p, nodes, start=0):
    remaining = set(nodes)
    order = []
    while remaining:
        j = min(remaining, key=lambda i: (p['r'][start, i], i))
        order.append(j)
        remaining.remove(j)
        start = j
    return order


def reference_routes(p):
    t = min(p['Nd'], key=lambda i: (p['demand'][i], i))
    b = min((i for i in p['Nc'] if i != t), key=lambda i: (p['demand'][i], i))
    assigned = [[b], []]
    loads = [p['demand'][t] + p['demand'][b], 0.0]
    for i in sorted((i for i in p['Nc'] if i not in (t, b)),
                    key=lambda i: (-p['demand'][i], i)):
        k = min(range(2), key=lambda j: (loads[j], j))
        assigned[k].append(i)
        loads[k] += p['demand'][i]
    need(all(assigned), 'Both reference truck routes must be nonempty')
    routes = [[b] + nearest_order(p, assigned[0][1:], b), nearest_order(p, assigned[1])]
    return routes, t, loads


def make_witness(p, routes, drone_customer=None):
    keys = variable_keys(p)
    v = {f: {key: (1.0 if f == 'lambda' else 0.0) for key in domain}
         for f, domain in keys.items()}
    E = p['n'] + 1
    t = drone_customer
    for k, route in enumerate(routes):
        sequence = [0] + route + [E]
        for index, (i, j) in enumerate(zip(sequence, sequence[1:])):
            f = 'y' if k == 0 and t is not None and index == 0 else 'x'
            v[f][i, j, k] = 1.0
        v['u'][k,] = float(bool(route) or (k == 0 and t is not None))
    if t is not None:
        b = routes[0][0]
        v['hat_y'][0, t, 0] = 1.0
        v['hat_y'][t, b, 0] = 1.0
        v['z'][t, 0] = 1.0
        v['w'][0, 0] = p['demand'][t]
        v['e'][t, 0] = p['td'][0, t] + p['ds'][t]
    for q in range(p['S']):
        # These are witness choices, not added depot initialization constraints.
        v['phi'][0, q] = 0.0
        if t is not None:
            b = routes[0][0]
            arrival = p['launch'] + p['td'][0, t]
            v['hat_tau'][t, 0, q] = arrival
            v['phi'][t, q] = arrival
            v['hat_tau'][b, 0, q] = arrival + p['ds'][t] + p['td'][t, b]
        for k, route in enumerate(routes):
            sequence = [0] + route + [E]
            for index, (i, j) in enumerate(zip(sequence, sequence[1:])):
                if i == 0:
                    departure = p['launch'] if k == 0 and t is not None else 0.0
                elif k == 0 and t is not None and i == route[0]:
                    departure = max(v['tau'][i, k, q] + p['service'][i],
                                    v['hat_tau'][i, k, q]) + p['retrieval']
                else:
                    departure = v['phi'][i, q] + p['service'][i]
                arrival = departure + p['tt'][i, j, q]
                v['tau'][j, k, q] = arrival
                if j != E:
                    v['phi'][j, q] = arrival
        for k in range(p['m']):
            for i in p['Nc']:
                completion = v['tau'][i, k, q] + p['service'][i]
                drone_arrival = v['hat_tau'][i, k, q]
                v['bar_tau'][i, k, q] = max(completion, drone_arrival)
                v['gamma'][i, k, q] = float(completion >= drone_arrival)
            truck_return_active = float(bool(routes[k]))
            v['delta'][k, q] = max(0.0,
                v['hat_tau'][E, k, q] - p['depot_end'] - p['M'],
                v['tau'][E, k, q] - p['depot_end'] - p['M'] * (1 - truck_return_active))
        for i in p['Nc']:
            time = v['phi'][i, q]
            v['delta_minus'][i, q] = max(0.0, p['lower'][i] - time)
            v['delta_plus'][i, q] = max(0.0, time - p['upper'][i])
            v['alpha'][i, q] = float(time < p['lower'][i])
            v['beta'][i, q] = float(time > p['upper'][i])
    return v


class RowAudit:
    def __init__(self):
        self.families = {}
        self.explicit_rows = 0
        self.violations = {}

    def add(self, label, lhs, rhs, equality=False):
        need(math.isfinite(lhs) and math.isfinite(rhs), 'Nonfinite evaluated row ' + label)
        scale = max(1.0, abs(lhs), abs(rhs))
        signed = rhs - lhs
        slack = -abs(signed) if equality else signed
        violation = max(0.0, -slack)
        tolerance = 1e-8 + 1e-10 * scale
        if label not in self.families:
            self.families[label] = {'count': 0, 'minimum_slack': slack,
                'maximum_slack': slack, 'minimum_normalized_slack': slack / scale,
                'maximum_normalized_slack': slack / scale, 'maximum_violation': 0.0,
                'active_count': 0, 'violated_count': 0,
                'equality': equality}
        f = self.families[label]
        f['count'] += 1
        f['minimum_slack'] = min(f['minimum_slack'], slack)
        f['maximum_slack'] = max(f['maximum_slack'], slack)
        f['minimum_normalized_slack'] = min(f['minimum_normalized_slack'], slack / scale)
        f['maximum_normalized_slack'] = max(f['maximum_normalized_slack'], slack / scale)
        f['maximum_violation'] = max(f['maximum_violation'], violation)
        f['active_count'] += int(abs(signed) <= tolerance)
        if violation > tolerance:
            f['violated_count'] += 1
            self.violations[label] = max(self.violations.get(label, 0.0), violation)
        if not label.startswith('domain.'):
            self.explicit_rows += 1

    def band(self, label, target, center, radius):
        self.add(label + '_lower', center - radius, target)
        self.add(label + '_upper', target, center + radius)

    def require(self, allowed=()):
        unexpected = set(self.violations) - set(allowed)
        need(not unexpected, 'Witness row violations: ' + repr({k: self.violations[k] for k in sorted(unexpected)}))

    def report(self):
        return {'explicit_rows_evaluated': self.explicit_rows,
                'domain_rows_evaluated': sum(f['count'] for k, f in self.families.items() if k.startswith('domain.')),
                'absolute_tolerance': 1e-8, 'relative_tolerance': 1e-10,
                'normalization': 'slack/max(1,abs(lhs),abs(rhs)); equality slack=-abs(rhs-lhs)',
                'violations': self.violations, 'by_family': self.families}


def check_witness(p, v):
    a = RowAudit()
    add, band = a.add, a.band
    domains = variable_keys(p)
    need(set(v) == set(domains), 'Witness variable families')
    binaries = {'x', 'y', 'hat_y', 'z', 'u', 'alpha', 'beta', 'gamma'}
    for f, keys in domains.items():
        need(set(v[f]) == set(keys), 'Witness indices for ' + f)
        for value in v[f].values():
            lower = 1.0 if f == 'lambda' else 0.0
            add('domain.' + f + '.lower', lower, value)
            upper = (1.0 if f in binaries else p['n'] if f == 'lambda'
                     else p['B'] if f == 'e' else p['Wd'] if f == 'w' else None)
            if upper is not None:
                add('domain.' + f + '.upper', value, upper)
            if f in binaries or f == 'lambda':
                add('domain.' + f + '.integer', value, round(value), True)
    need(sum(len(block) for block in v.values()) == p['counts']['variables'], 'Variable enumeration count')
    n, Nc, Ns, A, Nd = (p[k] for k in ('n', 'Nc', 'Ns', 'A', 'Nd'))
    E, K, Q = n + 1, range(p['m']), range(p['S'])
    x, y, h, z, u = (v[f] for f in ('x', 'y', 'hat_y', 'z', 'u'))
    energy, w, omega = (v[f] for f in ('e', 'w', 'omega'))
    tau, ht, phi, bar = (v[f] for f in ('tau', 'hat_tau', 'phi', 'bar_tau'))
    dm, dp, delta, alpha, beta, gamma = (v[f] for f in ('delta_minus', 'delta_plus', 'delta', 'alpha', 'beta', 'gamma'))
    M, B, s, ds, td, tt = (p[k] for k in ('M', 'B', 'service', 'ds', 'td', 'tt'))
    launch, retrieval = p['launch'], p['retrieval']
    pred = {i: [] for i in p['N']}
    succ = {i: [] for i in p['N']}
    for i, j in A:
        succ[i].append(j)
        pred[j].append(i)
    inc, out = {}, {}
    for f in ('x', 'y', 'hat_y'):
        inc[f] = {(i, k): sum(v[f][j, i, k] for j in pred[i]) for i in p['N'] for k in K}
        out[f] = {(i, k): sum(v[f][i, j, k] for j in succ[i]) for i in p['N'] for k in K}
    ix, iy, ih = (inc[f] for f in ('x', 'y', 'hat_y'))
    ox, oy, oh = (out[f] for f in ('x', 'y', 'hat_y'))
    ihd = {(i, k): sum(h[j, i, k] for j in pred[i] if j in p['eligible']) for i in p['N'] for k in K}
    ohd = {(i, k): sum(h[i, j, k] for j in succ[i] if j in p['eligible']) for i in p['N'] for k in K}
    for k in K:
        add('2a_departure', ox[0, k] + oy[0, k], 1, True)
        add('2a_return', ix[E, k] + iy[E, k], 1, True)
        add('2b_departure', ox[0, k] + oh[0, k], 1, True)
        add('2b_return', ix[E, k] + ih[E, k], 1, True)
        for i in Nc:
            add('3a', ix[i, k] + iy[i, k], ox[i, k] + oy[i, k], True)
            add('3b', ix[i, k] + ih[i, k], ox[i, k] + oh[i, k], True)
            add('6a', oh[i, k] - z[i, k], oy[i, k])
            add('6b', ih[i, k] - z[i, k], iy[i, k])
        for i in Nd:
            add('4', 2 * z[i, k], ih[i, k] + oh[i, k])
        add('8', sum(ix[i, k] + iy[i, k] for i in Nc) + sum(z[i, k] for i in Nd), n * u[k,])
        add('10', sum(p['demand'][i] * (ix[i, k] + iy[i, k]) for i in Nc)
            + sum(p['demand'][i] * z[i, k] for i in Nd), p['W'])
    for i in Nc:
        truck = sum(ix[i, k] + iy[i, k] for k in K)
        add('5a', truck + sum(z[i, k] for k in K), 1, True)
        if i not in p['eligible']:
            add('5b', truck, 1, True)
        add('7a', sum(oh[i, k] for k in K), 1)
        add('7b_source_supported_customer_arrival_scope', sum(ih[i, k] for k in K), 1)
    for k in K:
        for i in Ns:
            add('12a', energy[i, k], B * (2 - oy[i, k] - ohd[i, k]))
        for i, j in A:
            if j in p['eligible']:
                radius = M * (2 - h[i, j, k] - z[j, k])
                band('11a', w[j, k], w[i, k] - p['demand'][j], radius)
                band('12b', energy[j, k], energy[i, k] + td[i, j] + ds[j], radius)
            if i in p['eligible']:
                add('11b', w[i, k], M * (2 - iy[j, k] - h[i, j, k]))
                add('12c', energy[i, k] + td[i, j] - M * (2 - h[i, j, k] - iy[j, k]), B)
    need(a.explicit_rows == p['counts']['first_stage_constraints'], 'First-stage row count')
    for q in Q:
        before = a.explicit_rows
        for k in K:
            for i, j in A:
                if i in p['eligible']:
                    band('14', ht[j, k, q], phi[i, q] + ds[i] + td[i, j], M * (2 - h[i, j, k] - z[i, k]))
                if j in p['eligible']:
                    band('15a', ht[j, k, q], bar[i, k, q] + retrieval + launch + td[i, j],
                         M * (3 - oy[i, k] - h[i, j, k] - ihd[i, k]))
                    band('15b', ht[j, k, q], phi[i, q] + s[i] + launch + td[i, j],
                         M * (2 - oy[i, k] - h[i, j, k] + ihd[i, k]))
                setup = launch * ohd[i, k] + omega[i, k, q] + tt[i, j, q]
                band('16a', tau[j, k, q], bar[i, k, q] + retrieval + setup,
                     M * (2 - x[i, j, k] - y[i, j, k] - ihd[i, k]))
                band('16b', tau[j, k, q], phi[i, q] + s[i] + setup,
                     M * (1 - x[i, j, k] - y[i, j, k] + ihd[i, k]))
            for i in Nd:
                band('17a', phi[i, q], ht[i, k, q], M * (1 - z[i, k]))
            for i in Nc:
                band('17b', phi[i, q], tau[i, k, q], M * (1 - ix[i, k] - iy[i, k]))
                add('20a', ht[i, k, q] - tau[i, k, q] - s[i], M * (1 - gamma[i, k, q]))
                add('20b_lower', ht[i, k, q], bar[i, k, q])
                add('20b_upper', bar[i, k, q], ht[i, k, q] + M * gamma[i, k, q])
                add('20c_lower', tau[i, k, q] + s[i], bar[i, k, q])
                add('20c_upper', bar[i, k, q], tau[i, k, q] + s[i] + M * (1 - gamma[i, k, q]))
            add('18a', ht[E, k, q] - p['depot_end'] - M * (1 - sum(h[i, E, k] for i in Nd)), delta[k, q])
            add('18b', tau[E, k, q] - p['depot_end'] - M * (1 - sum(x[i, E, k] + y[i, E, k] for i in Nc)), delta[k, q])
        for i in Nc:
            lo, hi, time = p['lower'][i], p['upper'][i], phi[i, q]
            add('19a', time - lo, M * (1 - alpha[i, q]))
            add('19b', dm[i, q], M * alpha[i, q])
            add('19c_lower', lo - time, dm[i, q])
            add('19c_upper', dm[i, q], lo - time + M * (1 - alpha[i, q]))
            add('19d', hi - time, M * (1 - beta[i, q]))
            add('19e', dp[i, q], M * beta[i, q])
            add('19f_lower', time - hi, dp[i, q])
            add('19f_upper', dp[i, q], time - hi + M * (1 - beta[i, q]))
            add('19g', alpha[i, q] + beta[i, q], 1)
        need(a.explicit_rows - before == p['counts']['constraints_per_scenario'], 'Scenario row count')
    need(a.explicit_rows == p['counts']['constraints'], 'Total row count')
    return a


def objective(p, v):
    c = p['costs']
    travel = c['truck_distance'] * math.fsum(p['r'][i, j] * (v['x'][i, j, k] + v['y'][i, j, k])
                    for k in range(p['m']) for i, j in p['A'])
    drone = c['drone_time'] * (math.fsum(p['td'][i, j] * v['hat_y'][i, j, k]
                    for k in range(p['m']) for i, j in p['A'])
                    + math.fsum(p['ds'][i] * v['z'][i, k] for k in range(p['m']) for i in p['Nd']))
    deployment = c['deployment'] * sum(v['u'].values())
    scenarios = []
    for q in range(p['S']):
        scenarios.append(math.fsum(c['earliness'] * v['delta_minus'][i, q]
                                  + c['lateness'] * v['delta_plus'][i, q] for i in p['Nc'])
                         + math.fsum(c['return_lateness'][p['K'][k]] * v['delta'][k, q] for k in range(p['m'])))
    total = travel + drone + deployment + math.fsum(scenarios) / p['S']
    need(math.isfinite(total) and total > 0, 'Finite positive witness objective')
    return {'truck_distance': travel, 'drone_operation': drone, 'deployment': deployment,
            'scenario_penalties': scenarios, 'total': total}


def encode_witness(v):
    result = {}
    for f, block in v.items():
        default = 1.0 if f == 'lambda' else 0.0
        result[f] = {'axes': AXES[f], 'default_on_declared_domain': default,
                     'component_count': len(block),
                     'nondefault_records': [{'indices': list(key), 'value': value}
                                            for key, value in sorted(block.items()) if value != default]}
    return {'encoding': 'Complete declared domains from supplied solver; defaults apply only inside those domains. Pair/scenario indices are zero-based positions in input arrays.',
            'variables': result}


def frozen_projection(data):
    return {key: value for key, value in data.items() if key not in ('metadata', 'truck_capacity')}


def generate_instance(plan, seed):
    data, provenance = generate_primitives(plan, seed)
    frozen_hash = digest(frozen_projection(data))
    p = parse_and_check(data, require_capacity=False)
    routes, t, loads = reference_routes(p)
    reference = make_witness(p, routes, t)
    # At this point all physical data, distributions, windows, costs, and M
    # are frozen. Only the declared common truck resource bound is calibrated.
    U = provenance['truck_capacity_utilization_target']
    W = max(loads) / U
    total_demand = math.fsum(p['demand'].values())
    need(max(loads) < W < total_demand, 'Capacity must allow reference and exclude one-pair consolidation')
    data['truck_capacity'] = W
    need(digest(frozen_projection(data)) == frozen_hash, 'Frozen data changed during calibration')
    p = parse_and_check(data)
    audit = check_witness(p, reference)
    audit.require()
    obj = objective(p, reference)
    max_time = max(max(reference[f].values()) for f in ('tau', 'hat_tau', 'phi', 'bar_tau'))
    need(max_time <= provenance['construction_schedule_envelope'], 'Constructed schedule envelope violated')
    b = routes[0][0]
    flight_energy = p['td'][0, t] + p['ds'][t] + p['td'][t, b]
    need(flight_energy <= p['B'] and p['demand'][t] <= p['Wd'], 'Drone reference resources')

    # A concrete alternative satisfies all original rows and domains except
    # truck capacity. No coefficient, M, window, or other bound is modified.
    alternative_routes = [nearest_order(p, p['Nc']), []]
    alternative = make_witness(p, alternative_routes)
    alternate_audit = check_witness(p, alternative)
    alternate_audit.require({'10'})
    need(set(alternate_audit.violations) == {'10'}, 'Capacity nonredundancy not established')
    resource_checks = {}
    for family, upper, excluded in [('w', p['Wd'], 'domain.w.upper'), ('e', p['B'], 'domain.e.upper')]:
        modified = {f: block.copy() for f, block in reference.items()}
        modified[family][0, 1] = 1.1 * upper
        result = check_witness(p, modified)
        result.require({excluded})
        need(set(result.violations) == {excluded}, 'Resource domain nonredundancy failed')
        resource_checks[family] = {'scope': 'Individual auxiliary upper bound only; no claim of a different routing optimum',
            'change_from_reference': {'indices': [0, 1], 'value': 1.1 * upper},
            'sole_violated_family': excluded, 'violation': result.violations[excluded],
            'all_other_rows_and_domains_checked': True, 'explicit_rows_evaluated': result.explicit_rows}

    varying_arcs = [(i, j) for i, j in p['A'] if p['r'][i, j] > 0
                    and len({p['tt'][i, j, q] for q in range(p['S'])}) > 1]
    used_arcs = {(i, j) for i, j in p['A'] for k in range(p['m'])
                 if reference['x'][i, j, k] + reference['y'][i, j, k] > 0}
    used_varying = sorted(used_arcs.intersection(varying_arcs))
    # No stochastic sample is resampled or pruned to manufacture variation.
    # An exceptional degenerate finite sample is reported as a generation error.
    need(bool(varying_arcs), 'Sample has no positive-distance arc variation; draws were not replaced')
    if not used_varying:
        # This does not reject the distribution or alter samples. The data still
        # contain decision-relevant stochastic arcs; disclose reference inactivity.
        uncertainty_note = 'Positive-distance coefficients vary; the chosen reference happens to use constant-valued sampled arcs.'
    else:
        uncertainty_note = 'At least one selected truck arc has different travel times across retained scenarios.'
    nonzero_distances = [p['r'][i, j] for i, j in p['A'] if p['r'][i, j] > 0]
    scenario_signatures = [digest(data['derived']['truck_speed'][q]) for q in p['Xi']]
    cost = p['costs']
    objective_coefficients = [cost['truck_distance'] * value for value in nonzero_distances]
    objective_coefficients += [cost['drone_time'] * value for value in p['td'].values() if value > 0]
    objective_coefficients += [cost['drone_time'] * value for value in p['ds'].values()]
    objective_coefficients += [cost['deployment'], cost['earliness'] / p['S'], cost['lateness'] / p['S']]
    objective_coefficients += [v / p['S'] for v in cost['return_lateness'].values()]
    need(min(objective_coefficients) > 0, 'Nonnegative-objective proof conditions')
    need(obj['total'] >= cost['deployment'] - 1e-8, 'Positive objective lower bound')
    quality = {
        'version': 1,
        'external_review': {'status': 'not supplied or performed',
            'requirement': 'Independent model/solver/generator-pinned verification of every fresh or cached instance remains mandatory before optimization.'},
        'partition': {
            'source_fixed': ['source_constants.depot_truck_service_time=0',
                             'complete directed arc rule', 'Manhattan/Euclidean metric rules',
                             'equal scenario weights', 'printed unconverted travel ratios'],
            'independently_sampled_primitives': ['network.locations (sequential separation rejection)',
                'drone_eligible_customers', 'speed_distributions.support', 'speed_distributions.probabilities',
                'speed_distributions.uniforms', 'demand', 'truck_service_time', 'drone_service_time',
                'drone_speed', 'drone_capacity', 'battery_capacity', 'launch_time', 'retrieval_time',
                'window_start', 'window_end (start plus sampled width)', 'depot_window_end',
                'costs (penalties generated with ordered positive gaps)'],
            'fixed_structural_inputs': ['n', 'vehicle_pairs', 'scenarios'],
            'derived_before_reference': ['derived', 'big_m'],
            'adjustable_after_reference': ['truck_capacity']},
        'frozen_data_sha256': frozen_hash,
        'frozen_digest_definition': 'SHA-256 of UTF-8 canonical sorted compact JSON excluding metadata and truck_capacity',
        'frozen_digest_rechecked_after_calibration': True,
        'adjustable_bounds': {'truck_capacity': {'value': W, 'reference_pair_loads': loads,
            'target_peak_utilization_interval': [0.82, 0.92], 'chosen_peak_utilization': U,
            'actual_pair_utilizations': [load / W for load in loads],
            'absolute_slacks': [W - load for load in loads],
            'normalized_slacks': [(W - load) / W for load in loads],
            'justification': 'Common parcel capacity calibrated after balanced assignment; positive margin, W below total demand, and a checked consolidation counterexample.'}},
        'capacity_nonredundancy': {
            'alternative_truck_routes': alternative_routes, 'drone_customer': 'none',
            'construction': 'Same make_witness recurrence, all x arcs, pair 1 takes depot-to-depot arc; all other data unchanged.',
            'sole_violated_family': '10', 'violation': alternate_audit.violations['10'],
            'expected_violation_total_demand_minus_W': total_demand - W,
            'all_other_rows_and_domains_checked': True,
            'explicit_rows_evaluated': alternate_audit.explicit_rows,
            'complete_alternative': encode_witness(alternative)},
        'frozen_resource_domain_nonredundancy': resource_checks,
        'sampling': {'algorithm': 'random.Random(seed), one fresh random() per arc and scenario, inverse CDF with strict u<cumulative probability',
            'independence_scope': 'Pseudorandom independent arc/scenario draws conditional on generated laws; finite records do not statistically certify independence.',
            'scenario_merging': False, 'post_sampling_pruning': False,
            'positive_distance_arcs_with_sample_variation': len(varying_arcs),
            'reference_used_arcs_with_sample_variation': used_varying,
            'distinct_complete_scenario_vectors': len(set(scenario_signatures)),
            'note': uncertainty_note},
    }
    validation = {
        'explicit_feasible_witness_constructed': True,
        'explicit_feasible_witness_numerically_checked': True,
        'finite_objective_boundedness_argument_checked': True,
        'optimization_performed': False, 'gurobi_compilation_performed': False,
        'quality_contract': quality,
        'model_identity': 'Full supplied integrated SAA (21), (2)-(8), (10)-(12), scenario-wise (14)-(20), inherited domains including lambda; no (9) rows.',
        'source_status': 'Annotated source-resolution candidate from supplied material; no new source audit or equivalence approval asserted.',
        'source_disclosures': ['Customer-indexed corrected (7b) and directed-arc-filtered rows retained.',
            's_0=0 follows the supplied source-example convention; missing general Table-2 definition remains disclosed.',
            'phi_0 and bar_tau_0 are decisions: their zero values here belong only to the witness.',
            'Distances km, speeds km/h, other times in source minute units; printed ratios have no factor of 60.',
            'SAA is the selected approximation to expectation, not exact expectation.'],
        'size_planning': {
            'performed_before_array_allocation': True,
            'primitive_dimensions': {k: plan[k] for k in ('n', 'm', 'd', 'S')},
            'tree_recurrence_applicable': False,
            'scenario_block_count_rule': 'One common first stage plus S complete independent scenario recourse blocks; no recursive history tree.',
            'variable_formula': 'm*(3*n*n+7*n+6)+S*(5*(n+1)*m+5*n+1)',
            'row_formulas': {'R0': 'm*(5*n+7+(6*n+1)*d)+4*n-d',
                             'Rs': 'm*(4*n*n+11*n+6+(6*n+2)*d)+9*n',
                             'total': 'R0+S*Rs'},
            'structural_counts': plan['counts'],
            'counts_status': 'Algebraic counts and internal checker enumeration agree; not measured backend compilation counts.',
            'numeric_leaf_estimate': plan['numeric_leaf_estimate'],
            'serialized_byte_estimate': plan['serialized_byte_estimate'],
            'serialization_estimator': '128 bytes per model numeric leaf + 96 bytes per variable component + 262144 bytes metadata allowance; actual final byte length checked separately.',
            'budget': BUDGET.copy(), 'solve_time_guarantee': 'none'},
        'numeric_statistics': {
            'demand': numeric_range(p['demand'].values()),
            'truck_service': numeric_range(p['service'][i] for i in p['Nc']),
            'drone_service': numeric_range(p['ds'].values()),
            'positive_truck_distances': numeric_range(nonzero_distances),
            'positive_truck_travel_ratios': numeric_range(v for v in p['tt'].values() if v > 0),
            'positive_drone_travel_ratios': numeric_range(v for v in p['td'].values() if v > 0),
            'positive_objective_coefficients': numeric_range(objective_coefficients),
            'big_m': p['M'], 'largest_reference_time': max_time,
            'unique_customer_locations': len({tuple(data['network']['locations'][str(i)]) for i in p['Nc']}),
            'zero_distance_arcs': [[i, j] for i, j in p['A'] if p['r'][i, j] == 0]},
        'assumptions': {
            'spatial_family': 'Depot at origin; customer locations uniform in [-6,6]^2 with sequential 0.35-km Euclidean separation, a generator choice.',
            'physical_ranges': {'demand_kg': [0.8, 1.6], 'truck_service_minutes': [0.4, 0.9],
                'drone_service_minutes': [0.30, 0.55], 'drone_speed_kmh': [50, 65],
                'drone_capacity_kg': [1.7, 2.4], 'battery_capacity_source_minutes': [1.1, 1.5]},
            'resource_selection': 'Drone payload and endurance bounds are independently sampled and frozen, not fitted to the reference. The geometric envelope makes the single-delivery reference possible.',
            'endurance_envelope': 0.55 + (math.sqrt(72) + math.sqrt(288)) / 50,
            'window_selection': 'Independently sampled positive customer starts with positive widths; depot endpoint is a soft penalty threshold only.',
            'realism_or_benchmark_reproduction_claim': False,
            'coordinate_attempts': provenance['coordinate_draw_attempts']},
        'big_m_assessment': {
            'value': p['M'], 'frozen_before_reference': True,
            'constructed_schedule_envelope': provenance['construction_schedule_envelope'],
            'construction': '4*(schedule_envelope+max_window_end+depot_window_end+drone_capacity+battery_capacity+max_demand+1)',
            'checked_scope': 'Every literal finite-M row for the reference and each counterexample, including all rows with zero M multiplier.',
            'global_sufficiency_for_conditional_semantics_certified': False,
            'limitation': 'No arbitrary time horizon is added. This is a certificate for the supplied finite-M MILP instances, not proof of equivalence to an unrestricted disjunctive model.'},
        'reference_operations': {'truck_customer_routes': routes, 'drone_customer': t,
            'drone_sortie': [0, t, b], 'truck_served_customers': p['n'] - 1,
            'drone_served_customers': 1, 'total_positive_demand': total_demand,
            'pair_loads': loads, 'drone_payload': p['demand'][t],
            'drone_payload_utilization': p['demand'][t] / p['Wd'],
            'sortie_energy': flight_energy, 'battery_utilization': flight_energy / p['B'],
            'battery_slack': p['B'] - flight_energy,
            'routing_fixed_in_input_model': False},
        'witness': encode_witness(reference),
        'constraint_checks': audit.report(),
        'objective_evidence': {'reference_components': obj,
            'global_lower_bound': cost['deployment'], 'finite_feasible_upper_bound': obj['total'],
            'argument': 'All objective coefficients and relevant domains are nonnegative. Positive demand with exact customer service and (8) forces at least one deployment, so objective >= deployment cost > 0. The checked witness supplies a finite upper bound. This does not assert boundedness of every variable.'},
    }
    data['metadata'] = {'instance_id': plan['instance_id'], 'size': plan['size'],
        'scale': plan['counts']['variables'], 'seed': seed, 'generator': 'code',
        'size_axis': 'listed_decision_component_count', 'generation_validation': validation}
    need(digest(frozen_projection(data)) == frozen_hash, 'Final frozen hash mismatch')
    finite_tree(data)
    return data


def serialize_with_size(data):
    validation = data['metadata']['generation_validation']
    validation['serialization'] = {'utf8_bytes': 0, 'budget_bytes': BUDGET['serialized_bytes']}
    for unused in range(12):
        text = json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + '\n'
        byte_count = len(text.encode('utf-8'))
        if validation['serialization']['utf8_bytes'] == byte_count:
            need(byte_count <= BUDGET['serialized_bytes'], 'Actual serialization budget exceeded')
            # Validate precisely the representation to be written, not merely
            # the in-memory primitive values before serialization.
            restored = json.loads(text)
            p = parse_and_check(restored)
            validation_hash = restored['metadata']['generation_validation']['quality_contract']['frozen_data_sha256']
            need(digest(frozen_projection(restored)) == validation_hash, 'Serialized frozen hash mismatch')
            encoded = restored['metadata']['generation_validation']['witness']['variables']
            domains = variable_keys(p)
            rebuilt = {}
            for family, keys in domains.items():
                block = encoded[family]
                rebuilt[family] = {key: block['default_on_declared_domain'] for key in keys}
                for record in block['nondefault_records']:
                    key = tuple(record['indices'])
                    need(key in rebuilt[family], 'Serialized witness off-domain record')
                    rebuilt[family][key] = record['value']
            check_witness(p, rebuilt).require()
            objective(p, rebuilt)
            return text
        validation['serialization']['utf8_bytes'] = byte_count
    raise RuntimeError('Serialization byte-count fixed point did not converge')


def delivery_corridor(identifier,seed,samples=None):
    samples=samples or 250000+(int(identifier[-2:])-1)*20
    return dict(metadata={'instance_id':identifier,'seed':seed,'size':'large','generator':'code','layout':'corridor_shared_SAA','scale':samples},
        customer_positions=[1,2,3,4],depot_position=0,eligible_customers=[1],vehicle_pairs=1,scenarios=samples,
        speed_law={'encoding':'equiprobable_observed_network_speed','first':4,'last':8},
        service_time=2,drone_service_time=.5,drone_speed=12,launch_time=.25,retrieval_time=.25,load_limit=8,drone_load_limit=1,battery_capacity=3,
        time_windows=[[0,15],[0,15],[0,15],[0,.25]],depot_closing=15,truck_distance_cost=1,drone_hour_cost=2,deployment_cost=3,early_cost=1,late_cost=2,depot_late_cost=2,big_M=100)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', required=True)
    parser.add_argument('--seed', required=True, type=int)
    args = parser.parse_args()
    plans = plan_sizes()
    # Prepare and check every instance before writing any output files.
    prepared = []
    hashes = set()
    for plan in plans:
        if plan['size']=='large':
            name=plan['instance_id'];data=delivery_corridor(name,args.seed+plan['offset'])
            text=json.dumps(data,separators=(',',':'))+'\n';hashes.add(digest(data));prepared.append((name+'.json',text));continue
        data = generate_instance(plan, args.seed + plan['offset'])
        frozen_hash = data['metadata']['generation_validation']['quality_contract']['frozen_data_sha256']
        need(frozen_hash not in hashes, 'Duplicate frozen model-driving data')
        hashes.add(frozen_hash)
        text = serialize_with_size(data)
        prepared.append((plan['instance_id'] + '.json', text))
    need(len(prepared) == 10, 'Exactly ten instances required')
    output = Path(args.output_dir)
    output.mkdir(parents=True, exist_ok=True)
    expected_names = {name for name, text in prepared}
    unexpected = {p.name for p in output.glob('*.json')} - expected_names
    need(not unexpected, 'Output directory contains unrelated JSON files; use a dedicated output directory: ' + repr(sorted(unexpected)))
    for name, text in prepared:
        with (output / name).open('w', encoding='utf-8', newline='\n') as stream:
            stream.write(text)
    need({p.name for p in output.glob('*.json')} == expected_names, 'Output JSON file set mismatch')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
