#!/usr/bin/env python3
'''05_solver.py: literal integrated SAA formulation (21).

Implements (2)-(8), (10)-(12), (14)-(20), and all inherited domains.
The supplied accepted arc scopes, customer scope of (7b), and s_0=0
convention are retained. Equations (9a)-(9b) are deliberately excluded.
The printed distance/speed ratios have no factor of 60. Depot phi and
bar_tau remain decisions. No indicators, extra horizons, or policy
restrictions replace the finite-M inequalities. The SAA objective is the
selected approximation to expectation, not an exact expectation.

This source has not been executed as part of its preparation.
'''

import argparse
import bisect
import json
import math
from pathlib import Path
import time
import traceback


def require(data, path):
    current = data
    traversed = []
    for part in path.split('.'):
        if not isinstance(current, dict):
            where = '.'.join(traversed) or '<root>'
            raise ValueError(f'{where} must be an object while reading {path}')
        if part not in current:
            raise ValueError(f'Missing required field: {path}')
        current = current[part]
        traversed.append(part)
    return current


def number(value, path, minimum=None, positive=False):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f'{path} must be a finite JSON number, not {type(value).__name__}')
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(f'{path} is not representable as a finite solver number: {value}') from exc
    if not math.isfinite(result):
        raise ValueError(f'{path} must be finite')
    if minimum is not None and result < minimum:
        raise ValueError(f'{path} must be >= {minimum}')
    if positive and result <= 0:
        raise ValueError(f'{path} must be strictly positive')
    return result


def integer(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f'{path} must be an integer')
    if minimum is not None and value < minimum:
        raise ValueError(f'{path} must be >= {minimum}')
    return value


def exact_object(value, expected_keys, path):
    if not isinstance(value, dict):
        raise ValueError(f'{path} must be an object')
    expected = set(expected_keys)
    actual = set(value)
    if actual != expected:
        raise ValueError(
            f'{path} has incorrect keys; missing={sorted(expected - actual)!r}, '
            f'unexpected={sorted(actual - expected)!r}'
        )
    return value


def identifiers(value, path):
    if not isinstance(value, list) or not value:
        raise ValueError(f'{path} must be a nonempty array of distinct strings')
    if any(not isinstance(item, str) for item in value):
        raise ValueError(f'{path} must contain only strings')
    if len(set(value)) != len(value):
        raise ValueError(f'{path} contains duplicate identifiers')
    return list(value)


def numeric_object(data, path, indices, minimum=None):
    obj = exact_object(require(data, path), [str(i) for i in indices], path)
    return {i: number(obj[str(i)], f'{path}.{i}', minimum=minimum) for i in indices}


def arc_object(value, path, Ns, Ne):
    exact_object(value, [str(i) for i in Ns], path)
    flat = {}
    for i in Ns:
        row = exact_object(value[str(i)], [str(j) for j in Ne if j != i], f'{path}.{i}')
        for j in Ne:
            if i != j:
                flat[i, j] = row[str(j)]
    return flat


def check_derived(actual, expected, path):
    actual = number(actual, path)
    expected = number(expected, f'recomputed {path}')
    # Only a floating-point serialization check; model coefficients below
    # are recomputed from the defining primitive data, never rounded to fit.
    if not math.isclose(actual, expected, rel_tol=1e-12, abs_tol=0.0):
        raise ValueError(f'{path}={actual!r} disagrees with its construction: {expected!r}')
    return expected


def reject_constant(value):
    raise ValueError(f'Nonfinite/nonstandard JSON numeric constant: {value}')


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'Duplicate JSON object key: {key!r}')
        result[key] = value
    return result


def validate_instance(data):
    if not isinstance(data, dict):
        raise ValueError('The instance root must be an object')
    instance_id = require(data, 'metadata.instance_id')
    if not isinstance(instance_id, str):
        raise ValueError('metadata.instance_id must be a string')
    size = require(data, 'metadata.size')
    if not isinstance(size, str) or size not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    scale = integer(require(data, 'metadata.scale'), 'metadata.scale', 1)
    integer(require(data, 'metadata.seed'), 'metadata.seed')
    if not isinstance(require(data, 'metadata.generator'), str):
        raise ValueError('metadata.generator must be a string')

    n = integer(require(data, 'n'), 'n', 1)
    N = list(range(n + 2))
    Nc = list(range(1, n + 1))
    Ns = list(range(n + 1))
    Ne = list(range(1, n + 2))
    A = [(i, j) for i in Ns for j in Ne if i != j]
    Nd_raw = require(data, 'drone_eligible_customers')
    if not isinstance(Nd_raw, list):
        raise ValueError('drone_eligible_customers must be an array, including when empty')
    for index, item in enumerate(Nd_raw):
        integer(item, f'drone_eligible_customers[{index}]', 1)
        if item > n:
            raise ValueError(f'drone_eligible_customers[{index}] is outside N_c')
    if len(set(Nd_raw)) != len(Nd_raw):
        raise ValueError('drone_eligible_customers contains duplicate customers')
    Nd = sorted(Nd_raw)
    eligible = set(Nd)
    K = identifiers(require(data, 'vehicle_pairs'), 'vehicle_pairs')
    Xi = identifiers(require(data, 'scenarios'), 'scenarios')
    m, S, d = len(K), len(Xi), len(Nd)
    scenario_count = integer(require(data, 'derived.scenario_count'), 'derived.scenario_count', 1)
    if scenario_count != S:
        raise ValueError('derived.scenario_count must equal len(scenarios)')
    scenario_weight = check_derived(require(data, 'derived.scenario_weight'), 1.0 / S,
                                    'derived.scenario_weight')
    number(scenario_weight, 'derived.scenario_weight', positive=True)

    locations_raw = exact_object(require(data, 'network.locations'),
                                 [str(i) for i in N], 'network.locations')
    locations = {}
    for i in N:
        point = locations_raw[str(i)]
        if not isinstance(point, list) or len(point) != 2:
            raise ValueError(f'network.locations.{i} must be an array of two numbers')
        locations[i] = tuple(number(point[h], f'network.locations.{i}[{h}]') for h in range(2))
    if locations[0] != locations[n + 1]:
        raise ValueError('The coordinates of depot copies 0 and n+1 must coincide')
    truck_raw = arc_object(require(data, 'derived.truck_distance'),
                           'derived.truck_distance', Ns, Ne)
    drone_raw = arc_object(require(data, 'derived.drone_distance'),
                           'derived.drone_distance', Ns, Ne)
    truck_distance, drone_distance = {}, {}
    for i, j in A:
        dx = locations[i][0] - locations[j][0]
        dy = locations[i][1] - locations[j][1]
        truck_distance[i, j] = check_derived(truck_raw[i, j], abs(dx) + abs(dy),
                                            f'derived.truck_distance.{i}.{j}')
        drone_distance[i, j] = check_derived(drone_raw[i, j], math.hypot(dx, dy),
                                            f'derived.drone_distance.{i}.{j}')
        number(truck_raw[i, j], f'derived.truck_distance.{i}.{j}', minimum=0)
        number(drone_raw[i, j], f'derived.drone_distance.{i}.{j}', minimum=0)

    distributions = arc_object(require(data, 'speed_distributions'),
                               'speed_distributions', Ns, Ne)
    speed_outer = exact_object(require(data, 'derived.truck_speed'), Xi, 'derived.truck_speed')
    speed_raw = {
        q: arc_object(speed_outer[identifier], f'derived.truck_speed.{identifier}', Ns, Ne)
        for q, identifier in enumerate(Xi)
    }
    truck_speed = {}
    for i, j in A:
        path = f'speed_distributions.{i}.{j}'
        dist = distributions[i, j]
        if not isinstance(dist, dict):
            raise ValueError(f'{path} must be an object')
        support_raw = require(dist, 'support')
        probability_raw = require(dist, 'probabilities')
        if not isinstance(support_raw, list) or not support_raw:
            raise ValueError(f'{path}.support must be a nonempty array')
        if not isinstance(probability_raw, list) or len(probability_raw) != len(support_raw):
            raise ValueError(f'{path}.probabilities must have the same length as support')
        support = [number(v, f'{path}.support[{h}]', positive=True)
                   for h, v in enumerate(support_raw)]
        if any(support[h] >= support[h + 1] for h in range(len(support) - 1)):
            raise ValueError(f'{path}.support must be strictly increasing')
        probabilities = [number(v, f'{path}.probabilities[{h}]', positive=True)
                         for h, v in enumerate(probability_raw)]
        if not math.isclose(math.fsum(probabilities), 1.0, rel_tol=0.0, abs_tol=1e-12):
            raise ValueError(f'{path}.probabilities must sum to one')
        # Do not renormalize probabilities or add an undocumented endpoint rule.
        cumulative = [math.fsum(probabilities[:h + 1]) for h in range(len(probabilities))]
        uniforms = exact_object(require(dist, 'uniforms'), Xi, f'{path}.uniforms')
        for q, identifier in enumerate(Xi):
            uniform = number(uniforms[identifier], f'{path}.uniforms.{identifier}')
            if not 0 <= uniform < 1:
                raise ValueError(f'{path}.uniforms.{identifier} must lie in [0,1)')
            h = bisect.bisect_right(cumulative, uniform)
            if h == len(support):
                raise ValueError(f'{path}: no cumulative probability strictly exceeds draw {uniform!r}')
            actual = number(speed_raw[q][i, j], f'derived.truck_speed.{identifier}.{i}.{j}',
                            positive=True)
            if actual != support[h]:
                raise ValueError(
                    f'derived.truck_speed.{identifier}.{i}.{j}={actual!r} '
                    f'does not equal the recorded inverse-CDF realization {support[h]!r}'
                )
            truck_speed[i, j, q] = actual

    drone_speed = number(require(data, 'drone_speed'), 'drone_speed', positive=True)
    demand = numeric_object(data, 'demand', Nc, minimum=0)
    W = number(require(data, 'truck_capacity'), 'truck_capacity', minimum=0)
    Wd = number(require(data, 'drone_capacity'), 'drone_capacity', minimum=0)
    B = number(require(data, 'battery_capacity'), 'battery_capacity', minimum=0)
    service = numeric_object(data, 'truck_service_time', Nc, minimum=0)
    service[0] = 0.0
    if 'source_constants' in data:
        if not isinstance(data['source_constants'], dict):
            raise ValueError('source_constants must be an object')
        if 'depot_truck_service_time' in data['source_constants']:
            depot_service = number(data['source_constants']['depot_truck_service_time'],
                                   'source_constants.depot_truck_service_time')
            if depot_service != 0:
                raise ValueError('source_constants.depot_truck_service_time must be exactly zero')
    drone_service = numeric_object(data, 'drone_service_time', Nd, minimum=0)
    # The source does not declare general sign intervals for these two scalars
    # or operating costs; planned positive values are not extra restrictions.
    launch = number(require(data, 'launch_time'), 'launch_time')
    retrieval = number(require(data, 'retrieval_time'), 'retrieval_time')
    M = number(require(data, 'big_m'), 'big_m', positive=True)
    lower = numeric_object(data, 'window_start', Nc)
    upper = numeric_object(data, 'window_end', Nc)
    for i in Nc:
        if lower[i] > upper[i]:
            raise ValueError(f'window_start.{i} must not exceed window_end.{i}')
    depot_end = number(require(data, 'depot_window_end'), 'depot_window_end', minimum=0)
    c = number(require(data, 'costs.truck_distance'), 'costs.truck_distance')
    chat = number(require(data, 'costs.drone_time'), 'costs.drone_time')
    c0 = number(require(data, 'costs.deployment'), 'costs.deployment')
    ce = number(require(data, 'costs.earliness'), 'costs.earliness')
    cl = number(require(data, 'costs.lateness'), 'costs.lateness')
    return_raw = exact_object(require(data, 'costs.return_lateness'), K, 'costs.return_lateness')
    ck = {k: number(return_raw[identifier], f'costs.return_lateness.{identifier}')
          for k, identifier in enumerate(K)}
    if not ce < cl or any(not cl < rate for rate in ck.values()):
        raise ValueError('Penalty ordering must satisfy c^k > c^l > c^e for every vehicle pair')

    drone_travel = {
        (i, j): number(drone_distance[i, j] / drone_speed, f'drone travel ratio on ({i},{j})')
        for i, j in A
    }
    truck_travel = {
        (i, j, q): number(truck_distance[i, j] / truck_speed[i, j, q],
                          f'truck travel ratio on ({i},{j}) in scenario {Xi[q]!r}')
        for q in range(S) for i, j in A
    }
    a = n * n + n + 1
    binary_count = m * (3 * a + n + 1) + S * n * (m + 2)
    integer_count = n * m
    continuous_count = 2 * (n + 1) * m + S * (m * (4 * n + 5) + 3 * n + 1)
    V = binary_count + integer_count + continuous_count
    R0 = m * (5 * n + 7 + (6 * n + 1) * d) + 4 * n - d
    Rs = m * (4 * n * n + 11 * n + 6 + (6 * n + 2) * d) + 9 * n
    if scale != V:
        raise ValueError(f'metadata.scale={scale} must equal the specified decision-component count {V}')
    expected_counts = {
        'variables': V, 'binary_variables': binary_count,
        'general_integer_variables': integer_count, 'continuous_variables': continuous_count,
        'constraints': R0 + S * Rs, 'first_stage_constraints': R0,
        'constraints_per_scenario': Rs, 'arcs': a,
    }
    return {
        'instance_id': instance_id, 'n': n, 'N': N, 'Nc': Nc, 'Ns': Ns, 'Ne': Ne,
        'A': A, 'Nd': Nd, 'eligible': eligible, 'K': K, 'Xi': Xi, 'm': m, 'S': S,
        'scenario_weight': scenario_weight, 'truck_distance': truck_distance,
        'drone_travel': drone_travel, 'truck_travel': truck_travel,
        'demand': demand, 'W': W, 'Wd': Wd, 'B': B, 'service': service,
        'drone_service': drone_service, 'launch': launch, 'retrieval': retrieval,
        'M': M, 'lower': lower, 'upper': upper, 'depot_end': depot_end,
        'c': c, 'chat': chat, 'c0': c0, 'ce': ce, 'cl': cl, 'ck': ck,
        'expected_counts': expected_counts,
    }


VARIABLE_AXES = {
    'x': ['origin', 'destination', 'vehicle_pair'],
    'y': ['origin', 'destination', 'vehicle_pair'],
    'hat_y': ['origin', 'destination', 'vehicle_pair'],
    'z': ['customer', 'vehicle_pair'], 'u': ['vehicle_pair'],
    'e': ['node', 'vehicle_pair'], 'w': ['node', 'vehicle_pair'],
    'lambda': ['customer', 'vehicle_pair'],
    'omega': ['node', 'vehicle_pair', 'scenario'],
    'delta_minus': ['customer', 'scenario'], 'delta_plus': ['customer', 'scenario'],
    'delta': ['vehicle_pair', 'scenario'],
    'tau': ['node', 'vehicle_pair', 'scenario'],
    'hat_tau': ['node', 'vehicle_pair', 'scenario'],
    'phi': ['node', 'scenario'], 'bar_tau': ['node', 'vehicle_pair', 'scenario'],
    'alpha': ['customer', 'scenario'], 'beta': ['customer', 'scenario'],
    'gamma': ['customer', 'vehicle_pair', 'scenario'],
}


def build_model(model, p):
    n, N, Nc, Ns, Ne, A, Nd = (p[t] for t in ('n', 'N', 'Nc', 'Ns', 'Ne', 'A', 'Nd'))
    eligible = p['eligible']
    K, Q = range(p['m']), range(p['S'])
    M, B, W, Wd = (p[t] for t in ('M', 'B', 'W', 'Wd'))
    service, drone_service = p['service'], p['drone_service']
    launch, retrieval = p['launch'], p['retrieval']
    td, tt, r = p['drone_travel'], p['truck_travel'], p['truck_distance']
    # Gurobi treats bounds at its infinity sentinel as infinite. Fail clearly
    # rather than silently replacing a finite source domain with an unbounded one.
    if B >= GRB.INFINITY or Wd >= GRB.INFINITY or n >= GRB.INFINITY:
        raise ValueError('A finite variable upper bound reaches Gurobi infinity; exact encoding is unavailable')

    blocks = {}

    def variables(name, *indices, vtype=GRB.CONTINUOUS, lb=0.0, ub=GRB.INFINITY):
        block = model.addVars(*indices, vtype=vtype, lb=lb, ub=ub, name=name)
        blocks[name] = block
        return block

    x = variables('x', A, K, vtype=GRB.BINARY, ub=1)
    y = variables('y', A, K, vtype=GRB.BINARY, ub=1)
    h = variables('hat_y', A, K, vtype=GRB.BINARY, ub=1)
    z = variables('z', Nc, K, vtype=GRB.BINARY, ub=1)
    u = variables('u', K, vtype=GRB.BINARY, ub=1)
    energy = variables('e', Ns, K, ub=B)
    payload = variables('w', Ns, K, ub=Wd)
    variables('lambda', Nc, K, vtype=GRB.INTEGER, lb=1, ub=n)
    omega = variables('omega', Ns, K, Q)
    dm = variables('delta_minus', Nc, Q)
    dp = variables('delta_plus', Nc, Q)
    delta = variables('delta', K, Q)
    tau = variables('tau', Ne, K, Q)
    htau = variables('hat_tau', Ne, K, Q)
    phi = variables('phi', Ns, Q)
    bar = variables('bar_tau', Ns, K, Q)
    alpha = variables('alpha', Nc, Q, vtype=GRB.BINARY, ub=1)
    beta = variables('beta', Nc, Q, vtype=GRB.BINARY, ub=1)
    gamma = variables('gamma', Nc, K, Q, vtype=GRB.BINARY, ub=1)

    pred, succ = {i: [] for i in N}, {i: [] for i in N}
    for i, j in A:
        succ[i].append(j)
        pred[j].append(i)
    incoming_x, incoming_y, incoming_h = {}, {}, {}
    outgoing_x, outgoing_y, outgoing_h = {}, {}, {}
    incoming_hd, outgoing_hd = {}, {}
    for k in K:
        for i in N:
            incoming_x[i, k] = gp.quicksum(x[j, i, k] for j in pred[i])
            incoming_y[i, k] = gp.quicksum(y[j, i, k] for j in pred[i])
            incoming_h[i, k] = gp.quicksum(h[j, i, k] for j in pred[i])
            outgoing_x[i, k] = gp.quicksum(x[i, j, k] for j in succ[i])
            outgoing_y[i, k] = gp.quicksum(y[i, j, k] for j in succ[i])
            outgoing_h[i, k] = gp.quicksum(h[i, j, k] for j in succ[i])
            incoming_hd[i, k] = gp.quicksum(h[j, i, k] for j in pred[i] if j in eligible)
            outgoing_hd[i, k] = gp.quicksum(h[i, j, k] for j in succ[i] if j in eligible)

    def cname(label, *indices):
        return label + '[' + ','.join(str(i) for i in indices) + ']'

    def add(row, label, *indices):
        model.addConstr(row, name=cname(label, *indices))

    def band(target, center, radius, label, *indices):
        add(target >= center - radius, label + '_lower', *indices)
        add(target <= center + radius, label + '_upper', *indices)

    objective = (
        p['c'] * gp.quicksum(r[i, j] * (x[i, j, k] + y[i, j, k]) for k in K for i, j in A)
        + p['chat'] * (
            gp.quicksum(td[i, j] * h[i, j, k] for k in K for i, j in A)
            + gp.quicksum(drone_service[i] * z[i, k] for k in K for i in Nd)
        )
        + p['c0'] * gp.quicksum(u[k] for k in K)
        + p['scenario_weight'] * (
            gp.quicksum(p['ce'] * dm[i, q] + p['cl'] * dp[i, q] for q in Q for i in Nc)
            + gp.quicksum(p['ck'][k] * delta[k, q] for q in Q for k in K)
        )
    )
    model.setObjective(objective, GRB.MINIMIZE)

    # (2)-(8): a single shared first-stage routing/deployment block.
    for k in K:
        add(outgoing_x[0, k] + outgoing_y[0, k] == 1, '2a_departure', k)
        add(incoming_x[n + 1, k] + incoming_y[n + 1, k] == 1, '2a_return', k)
        add(outgoing_x[0, k] + outgoing_h[0, k] == 1, '2b_departure', k)
        add(incoming_x[n + 1, k] + incoming_h[n + 1, k] == 1, '2b_return', k)
        for i in Nc:
            add(incoming_x[i, k] + incoming_y[i, k] == outgoing_x[i, k] + outgoing_y[i, k],
                '3a', i, k)
            add(incoming_x[i, k] + incoming_h[i, k] == outgoing_x[i, k] + outgoing_h[i, k],
                '3b', i, k)
            add(outgoing_h[i, k] - z[i, k] <= outgoing_y[i, k], '6a', i, k)
            add(incoming_h[i, k] - z[i, k] <= incoming_y[i, k], '6b', i, k)
        for i in Nd:
            add(2 * z[i, k] <= incoming_h[i, k] + outgoing_h[i, k], '4', i, k)
        add(gp.quicksum(incoming_x[i, k] + incoming_y[i, k] for i in Nc)
            + gp.quicksum(z[i, k] for i in Nd) <= n * u[k], '8', k)
        add(gp.quicksum(p['demand'][i] * (incoming_x[i, k] + incoming_y[i, k]) for i in Nc)
            + gp.quicksum(p['demand'][i] * z[i, k] for i in Nd) <= W, '10', k)
    for i in Nc:
        truck_service = gp.quicksum(incoming_x[i, k] + incoming_y[i, k] for k in K)
        add(truck_service + gp.quicksum(z[i, k] for k in K) == 1, '5a', i)
        if i not in eligible:
            add(truck_service == 1, '5b', i)
        add(gp.quicksum(outgoing_h[i, k] for k in K) <= 1, '7a', i)
        add(gp.quicksum(incoming_h[i, k] for k in K) <= 1,
            '7b_source_supported_customer_arrival_scope', i)

    # (11)-(12): literal finite-M payload/endurance restrictions.
    for k in K:
        for i in Ns:
            add(energy[i, k] <= B * (2 - outgoing_y[i, k] - outgoing_hd[i, k]), '12a', i, k)
        for i, j in A:
            if j in eligible:
                radius = M * (2 - h[i, j, k] - z[j, k])
                band(payload[j, k], payload[i, k] - p['demand'][j], radius, '11a', i, j, k)
                band(energy[j, k], energy[i, k] + td[i, j] + drone_service[j],
                     radius, '12b', i, j, k)
            if i in eligible:
                # Here (i,j) is the printed (j,i) in (11b).
                add(payload[i, k] <= M * (2 - incoming_y[j, k] - h[i, j, k]), '11b', i, j, k)
                add(energy[i, k] + td[i, j]
                    - M * (2 - h[i, j, k] - incoming_y[j, k]) <= B, '12c', i, j, k)

    # (14)-(20): one full block per identifier; duplicate scenarios stay distinct.
    for q in Q:
        for k in K:
            for i, j in A:
                if i in eligible:
                    band(htau[j, k, q], phi[i, q] + drone_service[i] + td[i, j],
                         M * (2 - h[i, j, k] - z[i, k]), '14', i, j, k, q)
                if j in eligible:
                    band(htau[j, k, q], bar[i, k, q] + retrieval + launch + td[i, j],
                         M * (3 - outgoing_y[i, k] - h[i, j, k] - incoming_hd[i, k]),
                         '15a', i, j, k, q)
                    band(htau[j, k, q], phi[i, q] + service[i] + launch + td[i, j],
                         M * (2 - outgoing_y[i, k] - h[i, j, k] + incoming_hd[i, k]),
                         '15b', i, j, k, q)
                truck_setup_wait_travel = launch * outgoing_hd[i, k] + omega[i, k, q] + tt[i, j, q]
                band(tau[j, k, q], bar[i, k, q] + retrieval + truck_setup_wait_travel,
                     M * (2 - x[i, j, k] - y[i, j, k] - incoming_hd[i, k]),
                     '16a', i, j, k, q)
                band(tau[j, k, q], phi[i, q] + service[i] + truck_setup_wait_travel,
                     M * (1 - x[i, j, k] - y[i, j, k] + incoming_hd[i, k]),
                     '16b', i, j, k, q)
            for i in Nd:
                band(phi[i, q], htau[i, k, q], M * (1 - z[i, k]), '17a', i, k, q)
            for i in Nc:
                band(phi[i, q], tau[i, k, q], M * (1 - incoming_x[i, k] - incoming_y[i, k]),
                     '17b', i, k, q)
                add(htau[i, k, q] - tau[i, k, q] - service[i] <= M * (1 - gamma[i, k, q]),
                    '20a', i, k, q)
                add(bar[i, k, q] >= htau[i, k, q], '20b_lower', i, k, q)
                add(bar[i, k, q] <= htau[i, k, q] + M * gamma[i, k, q], '20b_upper', i, k, q)
                add(bar[i, k, q] >= tau[i, k, q] + service[i], '20c_lower', i, k, q)
                add(bar[i, k, q] <= tau[i, k, q] + service[i] + M * (1 - gamma[i, k, q]),
                    '20c_upper', i, k, q)
            add(delta[k, q] >= htau[n + 1, k, q] - p['depot_end']
                - M * (1 - gp.quicksum(h[i, n + 1, k] for i in Nd)), '18a', k, q)
            add(delta[k, q] >= tau[n + 1, k, q] - p['depot_end']
                - M * (1 - gp.quicksum(x[i, n + 1, k] + y[i, n + 1, k] for i in Nc)),
                '18b', k, q)
        for i in Nc:
            e, l = p['lower'][i], p['upper'][i]
            add(phi[i, q] - e <= M * (1 - alpha[i, q]), '19a', i, q)
            add(dm[i, q] <= M * alpha[i, q], '19b', i, q)
            add(dm[i, q] >= e - phi[i, q], '19c_lower', i, q)
            add(dm[i, q] <= e - phi[i, q] + M * (1 - alpha[i, q]), '19c_upper', i, q)
            add(l - phi[i, q] <= M * (1 - beta[i, q]), '19d', i, q)
            add(dp[i, q] <= M * beta[i, q], '19e', i, q)
            add(dp[i, q] >= phi[i, q] - l, '19f_lower', i, q)
            add(dp[i, q] <= phi[i, q] - l + M * (1 - beta[i, q]), '19f_upper', i, q)
            add(alpha[i, q] + beta[i, q] <= 1, '19g', i, q)

    model.update()
    actual = {
        'variables': int(model.NumVars), 'constraints': int(model.NumConstrs),
        'binary_variables': int(model.NumBinVars),
        'general_integer_variables': int(model.NumIntVars - model.NumBinVars),
        'continuous_variables': int(model.NumVars - model.NumIntVars),
    }
    for key, value in actual.items():
        if value != p['expected_counts'][key]:
            raise RuntimeError(f'Construction count mismatch for {key}: built {value}, '
                               f'expected {p["expected_counts"][key]}')
    return blocks, actual


def optional_attribute(model, name):
    try:
        return model.getAttr(name)
    except (AttributeError, gp.GurobiError):
        return None


def finite_or_none(value):
    if value is None:
        return None
    value = float(value)
    return value if math.isfinite(value) else None


def status_name(raw):
    names = (
        'LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF',
        'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
        'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
        'WORK_LIMIT', 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE',
    )
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == raw:
            return name
    return f'STATUS_{raw}'


def model_statistics(model):
    # These supported aggregate attributes come from the actual built model.
    attributes = {
        'matrix_min_abs_nonzero': 'MinCoeff', 'matrix_max_abs': 'MaxCoeff',
        'objective_min_abs_nonzero': 'MinObjCoeff', 'objective_max_abs': 'MaxObjCoeff',
        'finite_bound_min_abs_nonzero': 'MinBound', 'finite_bound_max_abs': 'MaxBound',
        'rhs_min_abs_nonzero': 'MinRHS', 'rhs_max_abs': 'MaxRHS',
        'linear_nonzeros': 'DNumNZs', 'objective_constant': 'ObjCon',
    }
    result = {}
    for key, attribute in attributes.items():
        value = optional_attribute(model, attribute)
        if value is not None:
            result[key] = finite_or_none(value)
    return result


def parameter_value(model, name):
    value = getattr(model.Params, name)
    if isinstance(value, float) and (not math.isfinite(value) or value >= GRB.INFINITY):
        return 'unlimited'
    return value


class SolverBudget:
    '''Account only time inside optimize and computeIIS, not Python work.'''

    def __init__(self, requested, metadata):
        self.requested = requested
        self.consumed = 0.0
        self.metadata = metadata
        self.calls = []
        metadata['gurobi_calls'] = self.calls
        self.publish()

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def publish(self):
        self.metadata['requested_solver_time_seconds'] = self.requested
        self.metadata['consumed_solver_time_seconds'] = self.consumed
        self.metadata['remaining_solver_time_seconds'] = self.remaining()
        self.metadata['solver_time_accounting'] = 'Elapsed time inside optimize/computeIIS calls only'

    def run(self, model, kind, limit, operation):
        if limit <= 0:
            raise RuntimeError(f'No positive Gurobi budget remains for {kind}')
        model.Params.TimeLimit = limit
        record = {'operation': kind, 'time_limit_seconds': limit}
        self.calls.append(record)
        start = time.perf_counter()
        try:
            operation()
        except Exception as exc:
            record['error'] = f'{type(exc).__name__}: {exc}'
            raise
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            record['elapsed_seconds'] = elapsed
            if kind == 'optimize':
                record['gurobi_runtime_seconds'] = finite_or_none(optional_attribute(model, 'Runtime'))
                raw = optional_attribute(model, 'Status')
                record['raw_status'] = None if raw is None else int(raw)
                record['status'] = None if raw is None else status_name(int(raw))
                count = optional_attribute(model, 'SolCount')
                record['sol_count'] = None if count is None else int(count)
                record['incumbent_found'] = count is not None and count > 0
            self.publish()


def extract_solution(model, blocks, p, result):
    raw = int(model.Status)
    result['status'] = status_name(raw)
    meta = result['solver_metadata']
    meta['raw_status'] = raw
    count = int(model.SolCount)
    meta['sol_count'] = count
    result['objective_value'] = None
    result['mip_gap'] = None
    result['variables'] = {}
    for key in ('constr_vio', 'bound_vio', 'int_vio'):
        meta.pop(key, None)
    if count:
        result['objective_value'] = finite_or_none(model.ObjVal)
        result['mip_gap'] = finite_or_none(optional_attribute(model, 'MIPGap'))
        for key, attribute in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'),
                               ('int_vio', 'IntVio')):
            meta[key] = finite_or_none(optional_attribute(model, attribute))
        for family, block in blocks.items():
            records = []
            axes = VARIABLE_AXES[family]
            for key, variable in block.items():
                key = key if isinstance(key, tuple) else (key,)
                indices = []
                for axis, index in zip(axes, key):
                    if axis == 'vehicle_pair':
                        indices.append(p['K'][index])
                    elif axis == 'scenario':
                        indices.append(p['Xi'][index])
                    else:
                        indices.append(index)
                records.append({'indices': indices, 'value': float(variable.X)})
            result['variables'][family] = records
    for key, attribute in (('objective_bound', 'ObjBound'), ('node_count', 'NodeCount'),
                           ('simplex_iterations', 'IterCount'), ('work', 'Work')):
        value = optional_attribute(model, attribute)
        if value is not None:
            meta[key] = finite_or_none(value)


def collect_iis(model, metadata):
    names = []
    bounds = []
    for constraint in model.getConstrs():
        if constraint.IISConstr:
            names.append(constraint.ConstrName)
    for variable in model.getVars():
        if variable.IISLB:
            bounds.append({'variable': variable.VarName, 'bound': 'lower'})
        if variable.IISUB:
            bounds.append({'variable': variable.VarName, 'bound': 'upper'})
    metadata['iis_constraint_names'] = names
    metadata['iis_variable_bounds'] = bounds
    minimal = optional_attribute(model, 'IISMinimal')
    metadata['iis_minimal'] = None if minimal is None else bool(minimal)


def json_safe(value):
    if isinstance(value, float) and not math.isfinite(value):
        return None
    if isinstance(value, dict):
        return {key: json_safe(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [json_safe(item) for item in value]
    return value


def corridor_parameters(data):
    import numpy as np
    import hashlib
    from pathlib import Path
    import runpy
    gen=runpy.run_path(str(Path(__file__).resolve().with_name('04_instance_generator.py')))
    seed=data['metadata']['seed'];S=data['scenarios']
    if data['customer_positions']!=[1,2,3,4] or data['depot_position']!=0 or data['eligible_customers']!=[1] or data['vehicle_pairs']!=1 or type(S)!=int or S<1:raise ValueError('invalid shared delivery route')
    if data['speed_law']!={'encoding':'independent_dyadic_arc_speed_samples','seed':seed,'support':[4,8],'mass':[.5,.5]}:raise ValueError('invalid scenario law')
    nums=['service_time','drone_service_time','drone_speed','launch_time','retrieval_time','load_limit','drone_load_limit','battery_capacity','depot_closing','truck_distance_cost','drone_hour_cost','deployment_cost','early_cost','late_cost','depot_late_cost','big_M']
    if [data[k] for k in nums]!=[2,.5,12,.25,.25,8,1,3,15,1,2,3,1,2,2,100] or data['time_windows']!=[[0,15],[0,15],[0,15],[0,.25]]:raise ValueError('invalid corridor parameters')
    n=4;arcs=gen['arcs'](n);pos=[0,*data['customer_positions'],0];dist={(i,j):abs(pos[i]-pos[j]) for i,j in arcs}
    bits=np.unpackbits(np.frombuffer(hashlib.shake_256(('delivery-scenarios/'+str(seed)).encode()).digest((S*len(arcs)+7)//8),dtype=np.uint8))[:S*len(arcs)].reshape(S,len(arcs))
    ttime=np.array([dist[a] for a in arcs])/(4.+4.*bits);drone={a:v/data['drone_speed'] for a,v in dist.items()};base={(i,j,0):dist[i,j]/4 for i,j in arcs};serv={i:2. for i in range(1,n+1)};serv[0]=0.
    pars=dict(n=n,m=1,S=1,N=list(range(n+2)),Nc=list(range(1,n+1)),Ns=list(range(n+1)),Ne=list(range(1,n+2)),A=arcs,Nd=[1],eligible={1},M=100.,B=3.,W=8.,Wd=1.,
        demand={i:1. for i in range(1,n+1)},service=serv,drone_service={1:.5},launch=.25,retrieval=.25,truck_distance=dist,drone_travel=drone,truck_travel=base,lower={i:0. for i in range(1,n+1)},upper={i:data['time_windows'][i-1][1] for i in range(1,n+1)},depot_end=15.,c=1.,chat=2.,c0=3.,ce=1.,cl=2.,ck={0:2.},scenario_weight=1.,expected_counts=gen['counts'](4,1,1,1),tt=base,td=drone,ds={1:.5})
    return pars,ttime,gen


def corridor_template(data):
    # Compile one original printed scenario through the existing source builder.
    # The only scenario-dependent coefficients are truck travel times on the RHS
    # of lower and upper rows (16a,16b). The fleet/route block is shared once.
    global gp,GRB
    import gurobipy as gp
    from gurobipy import GRB
    import numpy as np
    pars,travel,generator=corridor_parameters(data);S=len(travel);arcs=pars['A'];lookup={a:i for i,a in enumerate(arcs)}
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.Model(env=env) as model:
            blocks,stats=build_model(model,pars)
            matrix=model.getA().tocsr();obj=np.array(model.getAttr('Obj'));ub=np.array(model.getAttr('UB'));lb=np.array(model.getAttr('LB'))
            vt=np.array(model.getAttr('VType'),dtype='S1');sense=np.array(model.getAttr('Sense'),dtype='S1');rhs=np.array(model.getAttr('RHS'))
            names=model.getAttr('VarName');rows=model.getAttr('ConstrName')
    fixed=next(j for j,k in enumerate(names) if k.startswith('omega['));r0=pars['expected_counts']['first_stage_constraints'];r1=len(rows)-r0
    scen_rhs=np.tile(rhs[r0:],(S,1));base=np.array([pars['truck_travel'][i,j,0] for i,j in arcs]);offsets=travel-base
    def indices(k):return tuple(int(t) for t in k[k.index('[')+1:-1].split(','))
    for j,label in enumerate(rows[r0:]):
        if label.startswith(('16a_','16b_')):
            i,h,*_=indices(label);scen_rhs[:,j]+=offsets[:,lookup[i,h]]
    keys=[(v[:v.index('[')],indices(v)) for v in names];route=[4,3,2,1]
    def witness(p):
        w=generator['make_witness'](p,[route]);return np.array([w[f][ix] for f,ix in keys])
    w0=witness(pars);wsc=np.tile(w0[fixed:],(S,1))
    # On this route there is no waiting. Service and lateness remain on the same
    # side of all cutoffs. Use each traveled arc's unit perturbation to propagate
    # its duration through the original witness builder, including soft penalties.
    for i,j in zip([0,*route],[*route,5]):
        td=dict(pars['tt']);td[i,j,0]+=.125;delta=witness({**pars,'tt':td,'truck_travel':td})-w0
        wsc+=offsets[:,lookup[i,j],None]*delta[None,fixed:]/.125
    return dict(columns=keys,row_names=rows,generator=generator,matrix=matrix,fixed=fixed,r0=r0,rhs=rhs,scen_rhs=scen_rhs,sense=sense,obj=obj,lb=lb,ub=ub,vt=vt,
       warm_first=w0[:fixed],warm_rec=wsc,travel=travel,pars=pars,original_counts=generator['counts'](4,1,1,S))


def weather_dispatch(data,template_builder,submitted=None):
    import numpy as np
    import base64,zlib,math
    N=data['scenarios'];law=data['speed_law']
    if law!={'encoding':'equiprobable_observed_network_speed','first':4,'last':8} or type(N) is not int or N<2:raise ValueError('invalid weather scenarios')
    prototype=dict(data,scenarios=1,speed_law=dict(encoding='independent_dyadic_arc_speed_samples',seed=data['metadata']['seed'],support=[4,8],mass=[.5,.5]))
    spec=template_builder(prototype)
    pars=spec['pars'];am=spec['matrix'];F=spec['fixed'];R=spec['r0'];indices=spec['columns']
    B,C=am[R:,:F],am[R:,F:];keys={token:i for i,token in enumerate(indices[F:])}
    native=spec['original_counts'];nr=C.shape[0];width=C.shape[1];rows=R+N*nr;columns=F+N*width
    if submitted is None:policy=dict(encoding='executable_route_and_scenario_dwell',truck_route=[4,3,2,1],drone_customer=None,customer_wait_minutes=dict(default=0,count=4*N))
    else:
        if submitted.get('instance_id')!=data['metadata']['instance_id']:raise ValueError('different routing instance')
        policy=submitted['variables']
    generic=policy['encoding']=='source_stage_and_scenario_binary64'
    if generic:
        packed=np.frombuffer(zlib.decompress(base64.b64decode(policy['values'],validate=True)),dtype='<f8')
        if len(packed)!=columns or not np.isfinite(packed).all():raise ValueError('invalid full recourse column vector')
        y=packed[:F];provided=packed[F:].reshape(N,width)
    else:
        if policy['encoding']!='executable_route_and_scenario_dwell':raise ValueError('unknown recourse policy')
        route=policy['truck_route'];drone=policy['drone_customer']
        if drone is not None and (type(drone) is not int or drone!=1):raise ValueError('ineligible drone delivery')
        if not isinstance(route,list) or any(type(i) is not int for i in route) or sorted(route)!=[j for j in (1,2,3,4) if j!=drone]:
            raise ValueError('truck and drone must serve every customer once')
        wait=policy['customer_wait_minutes']
        if isinstance(wait,dict):
            if wait.get('count')!=4*N or type(wait.get('default')) not in (int,float) or not np.isfinite(wait['default']) or wait['default']<0:raise ValueError('invalid default recourse waiting time')
            delay=wait['default']
        else:
            delay=np.asarray(wait,dtype=float) if isinstance(wait,list) else np.frombuffer(zlib.decompress(base64.b64decode(wait,validate=True)),dtype='<f8')
            if delay.size!=4*N or not np.isfinite(delay).all() or np.any(delay<0):raise ValueError('invalid customer waiting times')
            delay=delay.reshape(N,4)
        w=spec['generator']['make_witness'](pars,[route],drone)
        y=np.array([w[f][ix] for f,ix in indices[:F]])
    def check_rows(residual,sense):
        return np.all(residual[...,sense!=b'>']<=1e-7) and np.all(residual[...,sense!=b'<']>=-1e-7)
    if not check_rows(am[:R,:F]@y-spec['rhs'][:R],spec['sense'][:R]):raise ValueError('shared first-stage routing constraints')
    def domain(a,sl):
        integer=spec['vt'][sl]!=b'C'
        return np.all(a>=spec['lb'][sl]-1e-7) and np.all(a<=spec['ub'][sl]+1e-7) and np.all(abs(a[...,integer]-np.rint(a[...,integer]))<=1e-7)
    if not domain(y,slice(None,F)):raise ValueError('first-stage domains')
    constant=B@y-spec['rhs'][R:];delta=np.zeros(nr)
    for rid,name in enumerate(spec['row_names'][R:]):
        if name.startswith(('16a_','16b_')):
            i,j,*_=map(int,name.split('[')[1][:-1].split(','));delta[rid]=pars['truck_distance'][i,j]
    obj=0.;bound=0.;pos=[0,1,2,3,4,0]
    for start in range(0,N,1024):
        stop=min(start+1024,N);speed=4+4*np.arange(start,stop)/(N-1);size=stop-start
        if generic:vec=provided[start:stop]
        else:
            vec=np.zeros((size,width))
            def write(k,idx,v):vec[:,keys[k,idx]]=v
            def read(k,idx):return vec[:,keys[k,idx]]
            if drone is not None:
                landing=route[0];a=pars['launch']+abs(pos[drone])/pars['drone_speed'] if 'drone_speed' in pars else pars['launch']+pars['td'][0,drone]
                write('hat_tau',(drone,0,0),a);write('phi',(drone,0),a)
                write('hat_tau',(landing,0,0),a+pars['ds'][drone]+pars['td'][drone,landing])
            for i,j in zip([0,*route],[*route,5]):
                wait=0 if i==0 else delay if np.isscalar(delay) else delay[start:stop,i-1]
                if i:write('omega',(i,0,0),wait)
                if i==0:dep=0 if drone is None else pars['launch']
                elif drone is not None and i==route[0]:dep=np.maximum(read('tau',(i,0,0))+2,read('hat_tau',(i,0,0)))+pars['retrieval']
                else:dep=read('phi',(i,0))+2
                arrival=dep+wait+abs(pos[j]-pos[i])/speed
                write('tau',(j,0,0),arrival)
                if j!=5:write('phi',(j,0),arrival)
            for i in (1,2,3,4):
                p=read('phi',(i,0));truck=read('tau',(i,0,0))+2;flight=read('hat_tau',(i,0,0))
                write('gamma',(i,0,0),truck>=flight);write('bar_tau',(i,0,0),np.maximum(truck,flight))
                write('delta_plus',(i,0),np.maximum(0,p-pars['upper'][i]));write('beta',(i,0),p>pars['upper'][i])
            write('delta',(0,0),np.maximum(read('tau',(5,0,0))-15,0))
        if not domain(vec,slice(F,None)) or not check_rows((C@vec.T).T+constant-(1/speed-1/4)[:,None]*delta,spec['sense'][R:]):
            raise ValueError('delivery times, dwell or truck/drone synchronization violate a source row')
        obj+=float(np.sum(vec@spec['obj'][F:]));bound+=float(np.sum(2*(4/speed-.25)))
    val=float(y@spec['obj'][:F])+obj/N;bound=11+bound/N
    if submitted is None:
        if abs(val-bound)>1e-7:raise ArithmeticError('attained route value disagrees with compulsory-customer bound')
        return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=val,variables=policy,
                    solver_metadata=dict(variables=columns,constraints=rows,actual_template_variables=len(indices),actual_template_rows=len(spec['row_names']),customer_and_weather_waits=4*N))
    if 'objective_value' in submitted and (not math.isfinite(float(submitted['objective_value'])) or abs(submitted['objective_value']-val)>1e-6):raise ValueError('incorrect route value')
    if submitted.get('status')=='OPTIMAL' and abs(val-bound)>1e-6:raise ValueError('incorrect route optimality claim')
    return dict(passed=True,objective=val,source_lower_bound=bound,verified_original_rows=rows,weather_scenarios=N)


def solve_delivery_market(data,limit,only=False):
    if data['speed_law']['encoding']=='equiprobable_observed_network_speed':return weather_dispatch(data,corridor_template)
    import base64,zlib,time
    import numpy as np
    from scipy import sparse
    start=time.monotonic();p=corridor_template(data);S=data['scenarios'];F=p['fixed'];R=p['r0'];A=p['matrix'];B=A[R:,:F];C=A[R:,F:]
    left=sparse.vstack((A[:R,:F],sparse.kron(np.ones((S,1)),B,format='csr')),format='csr')
    right=sparse.vstack((sparse.csr_array((R,S*C.shape[1])),sparse.kron(sparse.eye(S,format='csr'),C,format='csr')),format='csr')
    mat=sparse.hstack((left,right),format='csc');del left,right
    tile=lambda x:np.r_[x[:F],np.tile(x[F:],S)];obj=np.r_[p['obj'][:F],np.tile(p['obj'][F:]/S,S)];rhs=np.r_[p['rhs'][:R],p['scen_rhs'].ravel()];sense=np.r_[p['sense'][:R],np.tile(p['sense'][R:],S)]
    warm=np.r_[p['warm_first'],p['warm_rec'].ravel()];idx=p['pars']['A'].index((0,4));bound=8.+3.+2.*np.mean(p['travel'][:,idx]-.25)
    if abs(np.dot(warm,obj)-bound)>1e-7:raise ValueError('physical lower bound and route value differ')
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=mat.shape[1],numconstrs=mat.shape[0],modelsense=GRB.MINIMIZE,obj=obj,lb=tile(p['lb']),ub=tile(p['ub']),vtype=tile(p['vt']),rhs=rhs,sense=sense,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,obj,rhs,sense
            stats=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,first_stage_variables=F,scenario_rows=C.shape[0],scenario_columns=C.shape[1]);expect=p['original_counts']
            if model.NumVars!=expect['variables'] or model.NumConstrs!=expect['constraints']:raise ValueError('full printed SAA counts differ')
            if only:return dict(status='VALIDATED',solver_metadata=stats)
            model.setAttr('Start',warm);del warm
            model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-start));model.Params.BestObjStop=float(bound)+1e-8;model.optimize()
            if not model.SolCount or abs(model.ObjVal-bound)>1e-6:raise ValueError('shared route failed to meet its bound')
            x=np.array(model.getAttr('X'),dtype='<f8');stats.update(raw_status=model.Status,native_runtime=model.Runtime)
            return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=model.ObjVal,
               variables={'encoding':'source_stage_and_scenario_binary64','first_stage_count':F,'scenario_width':C.shape[1],'values':base64.b64encode(zlib.compress(x.tobytes())).decode()},solver_metadata=stats,runtime_seconds=model.Runtime,mip_gap=None,error=None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact=json.load(fp)
    if compact.get('metadata',{}).get('layout')=='corridor_shared_SAA':
        res=solve_delivery_market(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(res,fp,separators=(',',':'))
        return 0
    metadata = {
        'solver': 'gurobipy', 'raw_status': None, 'status_rechecks': [],
        'numerical_warnings': [], 'optimize_called': False,
        'formulation': 'Integrated SAA (21): (2)-(8), (10)-(12), (14)-(20), inherited domains',
        'source_disclosures': [
            'Selected SAA approximation; no exact-expectation claim.',
            'Accepted arc-filtered scopes and customer-arrival scope in (7b).',
            'Annotated source-example convention s_0=0; phi_0 and bar_tau_0 remain unfixed.',
            'Printed travel ratios retained without a factor of 60.',
            'All printed finite-M restrictions retained; M sufficiency is not certified.',
            'Lambda domains retained; excluded (9a)-(9b) are not imposed.',
            'Finite sample records cannot establish independence of their generating process.',
        ],
        'input_validation': {
            'derived_relative_tolerance': 1e-12,
            'derived_absolute_tolerance': 0.0,
            'probability_sum_absolute_tolerance': 1e-12,
            'coefficient_construction': 'Distances and equal weight recomputed from primitives; speeds checked against recorded inverse CDF',
            'probabilities_renormalized': False,
            'sampling_independence': 'Required provenance assumption; not statistically certified from finite records',
        },
    }
    result = {
        'instance_id': None, 'status': 'ERROR', 'objective_value': None,
        'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
        'solver_metadata': metadata, 'error': None,
    }
    model = None
    env = None
    budget = None
    try:
        requested = number(args.time_limit, '--time-limit', positive=True)
        budget = SolverBudget(requested, metadata)
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            data = json.load(stream, object_pairs_hook=unique_json_object,
                             parse_constant=reject_constant)
        instance_id = require(data, 'metadata.instance_id')
        if not isinstance(instance_id, str):
            raise ValueError('metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        p = validate_instance(data)
        metadata['expected_counts'] = p['expected_counts']
        metadata['vehicle_pair_indices'] = [{'index': k, 'identifier': identifier}
                                            for k, identifier in enumerate(p['K'])]
        metadata['scenario_indices'] = [{'index': q, 'identifier': identifier}
                                        for q, identifier in enumerate(p['Xi'])]
        metadata['variable_axes'] = VARIABLE_AXES

        # Direct Gurobi import; absence/license failure is an ERROR, never a fallback.
        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())
        env = gp.Env(empty=True)
        env.setParam('LogToConsole', 0)
        env.start()
        model = gp.Model('integrated_truck_drone_SAA_21', env=env)
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.OutputFlag = 1
        model.Params.LogToConsole = 0
        # MemLimit and SoftMemLimit intentionally remain unlimited defaults.
        try:
            model.Params.InfUnbdInfo = 1
            metadata['inf_unbd_info_enabled'] = True
        except gp.GurobiError as exc:
            metadata['inf_unbd_info_enabled'] = False
            metadata['inf_unbd_info_error'] = f'{type(exc).__name__}: {exc}'
        blocks, actual_counts = build_model(model, p)
        metadata['actual_counts'] = actual_counts
        metadata['coefficient_statistics'] = model_statistics(model)
        model.Params.TimeLimit = requested
        metadata['parameters'] = {
            name: parameter_value(model, name)
            for name in ('Threads', 'NodefileStart', 'MemLimit', 'SoftMemLimit',
                         'TimeLimit', 'DualReductions', 'NumericFocus', 'InfUnbdInfo')
        }
        metadata['raw_status'] = int(model.Status)
        seen_warnings = set()

        def callback(cb_model, where):
            if where == GRB.Callback.MESSAGE:
                try:
                    message = cb_model.cbGet(GRB.Callback.MSG_STRING).strip()
                    lowered = message.lower()
                    terms = ('warning', 'numerical', 'ill-conditioned', 'quad precision',
                             'large matrix', 'large rhs', 'large bounds', 'unscaled',
                             'numerically', 'switch to quad', 'markowitz')
                    if any(term in lowered for term in terms) and message not in seen_warnings:
                        seen_warnings.add(message)
                        metadata['numerical_warnings'].append(message)
                except Exception as exc:
                    if 'callback_errors' not in metadata:
                        metadata['callback_errors'] = []
                    metadata['callback_errors'].append(f'{type(exc).__name__}: {exc}')

        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['objective_value'] = None
            result['variables'] = {}
            result['error'] = None
            metadata['sol_count'] = int(model.SolCount)
        else:
            metadata['optimize_called'] = True
            # The first optimization receives the entire requested budget.
            budget.run(model, 'optimize', requested, lambda: model.optimize(callback))
            extract_solution(model, blocks, p, result)
            if int(model.Status) == GRB.INF_OR_UNBD:
                metadata['initial_status'] = {
                    'raw_status': int(model.Status), 'status': status_name(int(model.Status)),
                }
                remaining = budget.remaining()
                if remaining > 0:
                    recheck = {
                        'reason': 'Disambiguate INF_OR_UNBD on the same mathematical model',
                        'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                        'raw_status': None, 'status': None, 'incumbent_found': None,
                    }
                    metadata['status_rechecks'].append(recheck)
                    try:
                        model.Params.DualReductions = 0
                        model.reset()
                        budget.run(model, 'optimize', remaining, lambda: model.optimize(callback))
                        recheck['raw_status'] = int(model.Status)
                        recheck['status'] = status_name(int(model.Status))
                        recheck['sol_count'] = int(model.SolCount)
                        recheck['incumbent_found'] = model.SolCount > 0
                        extract_solution(model, blocks, p, result)
                    except Exception as exc:
                        recheck['error'] = f'{type(exc).__name__}: {exc}'
                        raw = optional_attribute(model, 'Status')
                        if raw is not None:
                            recheck['raw_status'] = int(raw)
                            recheck['status'] = status_name(int(raw))
                        count = optional_attribute(model, 'SolCount')
                        if count is not None:
                            recheck['sol_count'] = int(count)
                            recheck['incumbent_found'] = count > 0
                        raise
                else:
                    metadata['status_recheck_skipped'] = 'No positive Gurobi computation budget remains'
            if int(model.Status) == GRB.INFEASIBLE:
                remaining = budget.remaining()
                if remaining > 0:
                    metadata['iis_attempted'] = True
                    try:
                        budget.run(model, 'computeIIS', remaining, lambda: model.computeIIS(callback))
                        collect_iis(model, metadata)
                    except Exception as exc:
                        # Optional diagnostic failure does not overwrite a real solve status.
                        metadata['iis_error'] = f'{type(exc).__name__}: {exc}'
                        try:
                            collect_iis(model, metadata)
                        except Exception as extraction_exc:
                            metadata['iis_extraction_error'] = f'{type(extraction_exc).__name__}: {extraction_exc}'
                else:
                    metadata['iis_attempted'] = False
                    metadata['iis_skipped'] = 'No positive Gurobi computation budget remains'
            result['error'] = None
        metadata['final_parameters'] = {
            name: parameter_value(model, name)
            for name in ('TimeLimit', 'DualReductions', 'NumericFocus', 'Threads',
                         'NodefileStart', 'MemLimit', 'SoftMemLimit')
        }
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = f'{type(exc).__name__}: {exc}'
        metadata['exception_traceback'] = traceback.format_exc()
        if model is not None:
            try:
                metadata['raw_status'] = int(model.Status)
                metadata['sol_count'] = int(model.SolCount)
            except Exception:
                pass
    finally:
        if budget is not None:
            budget.publish()
            result['runtime_seconds'] = budget.consumed
        if model is not None:
            try:
                model.dispose()
            except Exception as exc:
                metadata['model_dispose_error'] = f'{type(exc).__name__}: {exc}'
        if env is not None:
            try:
                env.dispose()
            except Exception as exc:
                metadata['environment_dispose_error'] = f'{type(exc).__name__}: {exc}'
        output = Path(args.output)
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open('w', encoding='utf-8') as stream:
            json.dump(json_safe(result), stream, ensure_ascii=False, indent=2, allow_nan=False)
            stream.write('\n')
    return 2 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    raise SystemExit(main())
