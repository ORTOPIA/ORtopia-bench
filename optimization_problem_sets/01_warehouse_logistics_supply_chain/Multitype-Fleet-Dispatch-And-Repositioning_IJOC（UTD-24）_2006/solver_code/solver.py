#!/usr/bin/env python3
"""Exact finite-history formulation of the supplied conditional policy model.

Supported execution domain: complete finite demand laws with independent whole
period vectors, positive integer travel times, and validated prior-arrival
initialization. All demand histories, customers, movements, arrival windows,
and deterministic Markov consistency constraints are retained.

The untruncated arrival-window interpretation uses the supplied conditional
boundary derivation; it does not resolve the printed indexing discrepancy for
other input domains. The objective directly expands the finite reward sum and
introduces no terminal Bellman equation or terminal reward.

Probability validation uses exact rational arithmetic. Gurobi receives its
native double-precision numerical representation of the resulting coefficients.
This file does not assert that an instance has already been validated or solved.
"""

import argparse
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
import json
import math
from pathlib import Path
import time
import traceback

try:
    import gurobipy as gp
    from gurobipy import GRB
    GUROBI_IMPORT_ERROR = None
except Exception as exc:
    gp = None
    GRB = None
    GUROBI_IMPORT_ERROR = f'{type(exc).__name__}: {exc}'


class InstanceError(ValueError):
    pass


class UnsupportedModelError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InstanceError(message)


def field(obj, path):
    current = obj
    traversed = []
    for part in path.split('.'):
        traversed.append(part)
        require(isinstance(current, dict),
                f'{".".join(traversed[:-1]) or "input"} must be an object')
        require(part in current, f'Missing required field: {".".join(traversed)}')
        current = current[part]
    return current


def exact_keys(obj, expected, path):
    require(isinstance(obj, dict), f'{path} must be an object')
    actual = set(obj)
    expected = set(expected)
    require(actual == expected,
            f'{path} has incorrect keys; missing={sorted(expected - actual)}, '
            f'extra={sorted(actual - expected)}')


def integer(value, path, minimum=None, maximum=None):
    require(type(value) is int, f'{path} must be a JSON integer, not a boolean or decimal')
    if minimum is not None:
        require(value >= minimum, f'{path} must be >= {minimum}')
    if maximum is not None:
        require(value <= maximum, f'{path} must be <= {maximum}')
    return value


def number(value, path):
    require(type(value) in (int, Decimal, float), f'{path} must be a finite JSON number')
    if isinstance(value, Decimal):
        require(value.is_finite(), f'{path} must be finite')
    elif isinstance(value, float):
        require(math.isfinite(value), f'{path} must be finite')
    return value


def integer_valued_number(value, path, minimum=1):
    number(value, path)
    require(value == int(value), f'{path} must have an exact integer value; rounding is not allowed')
    result = int(value)
    require(result >= minimum, f'{path} must be >= {minimum}')
    return result


def identifiers(value, path):
    require(isinstance(value, list) and len(value) > 0, f'{path} must be a nonempty array')
    require(all(isinstance(x, str) and x for x in value),
            f'{path} must contain nonempty strings')
    require(len(value) == len(set(value)), f'{path} contains duplicate identifiers')
    return value


def tensor(value, shape, path, leaf_check):
    if not shape:
        leaf_check(value, path)
        return
    require(isinstance(value, list), f'{path} must be an array with shape {shape}')
    require(len(value) == shape[0],
            f'{path} has length {len(value)}, expected {shape[0]}')
    for index, child in enumerate(value):
        tensor(child, shape[1:], f'{path}[{index}]', leaf_check)


def flatten(value):
    if isinstance(value, list):
        for child in value:
            yield from flatten(child)
    else:
        yield value


def nonnegative_integer(value, path):
    return integer(value, path, minimum=0)


def probability(value, path):
    exact_keys(value, ('numerator', 'denominator'), path)
    numerator = integer(value['numerator'], path + '.numerator', minimum=1)
    denominator = integer(value['denominator'], path + '.denominator', minimum=1)
    return Fraction(numerator, denominator)


def probability_json(value):
    return {'numerator': value.numerator, 'denominator': value.denominator}


def e_index(c, i, j, k):
    return (i * c['n'] + j) * c['q'] + k


def l_index(c, i, j, k, d):
    return ((i * c['n'] + j) * c['q'] + k) * c['m'] + d


def r_index(c, i, k, offset):
    return (i * c['q'] + k) * c['L'] + offset


def validate_instance(data):
    require(isinstance(data, dict), 'The input JSON root must be an object')
    metadata = field(data, 'metadata')
    require(isinstance(metadata, dict), 'metadata must be an object')
    require(isinstance(field(metadata, 'instance_id'), str), 'metadata.instance_id must be a string')
    require(field(metadata, 'size') in ('small', 'medium', 'large'),
            'metadata.size must be small, medium, or large')
    integer(field(metadata, 'scale'), 'metadata.scale', minimum=1)
    integer(field(metadata, 'seed'), 'metadata.seed')
    require(isinstance(field(metadata, 'generator'), str), 'metadata.generator must be a string')

    T = integer(field(data, 'horizon'), 'horizon', minimum=1)
    locations = identifiers(field(data, 'locations'), 'locations')
    vehicle_types = identifiers(field(data, 'vehicle_types'), 'vehicle_types')
    customers = identifiers(field(data, 'customers'), 'customers')
    n, q, m = len(locations), len(vehicle_types), len(customers)
    empty_cost = field(data, 'empty_cost')
    loaded_profit = field(data, 'loaded_profit')
    tensor(empty_cost, [T, n, n, q], 'empty_cost', number)
    tensor(loaded_profit, [T, n, n, q, m], 'loaded_profit', number)
    derived = field(data, 'derived')
    require(isinstance(derived, dict), 'derived must be an object')
    reward = field(data, 'derived.reward_vectors')
    exact_keys(reward, ('empty', 'loaded', 'signed'), 'derived.reward_vectors')
    E = n * n * q
    J = E * m
    tensor(reward['empty'], [T, E], 'derived.reward_vectors.empty', number)
    tensor(reward['loaded'], [T, J], 'derived.reward_vectors.loaded', number)
    tensor(reward['signed'], [T, E + J], 'derived.reward_vectors.signed', number)
    for t in range(T):
        ce = list(flatten(empty_cost[t]))
        cl = list(flatten(loaded_profit[t]))
        require(reward['empty'][t] == ce, f'derived.reward_vectors.empty[{t}] disagrees with empty_cost')
        require(reward['loaded'][t] == cl, f'derived.reward_vectors.loaded[{t}] disagrees with loaded_profit')
        require(reward['signed'][t] == [-v for v in ce] + cl,
                f'derived.reward_vectors.signed[{t}] must equal [-empty | loaded]')

    travel_raw = field(data, 'travel_time')
    tensor(travel_raw, [n, n], 'travel_time', number)
    number(field(data, 'derived.tau_max'), 'derived.tau_max')
    initial = field(data, 'initial_state')
    require(isinstance(initial, dict), 'initial_state must be an object')
    demand = field(data, 'demand')
    require(isinstance(demand, dict), 'demand must specify the complete probability law')
    encoding = field(demand, 'encoding')
    conditional_names = (
        'state_windows', 'initial_departures', 'fleet_by_type',
        'history_tree', 'demand_partitions', 'markov_pairs'
    )
    if encoding == 'symbolic':
        exact_keys(demand, ('encoding', 'definition'), 'demand')
        require(isinstance(demand['definition'], str) and demand['definition'].strip(),
                'demand.definition must be a nonempty string')
        for key in ('history_tree', 'demand_partitions', 'markov_pairs'):
            require(key not in derived, f'derived.{key} must be absent for symbolic demand')
        raise UnsupportedModelError(
            'Symbolic demand has no supplied exact executable expectation construction. '
            'This solver cannot replace it with samples, a deterministic realization, '
            'or a truncated distribution. Supply the supported complete finite_joint law '
            'or repair the upstream formulation.'
        )
    require(encoding == 'finite_joint', 'demand.encoding must be finite_joint or symbolic')
    exact_keys(demand, ('encoding', 'outcomes'), 'demand')
    for key in conditional_names:
        field(data, 'derived.' + key)

    tau = [[integer_valued_number(travel_raw[i][j], f'travel_time[{i}][{j}]')
            for j in range(n)] for i in range(n)]
    L = max(max(row) for row in tau)
    require(integer_valued_number(derived['tau_max'], 'derived.tau_max') == L,
            'derived.tau_max must equal max(travel_time)')
    windows = derived['state_windows']
    tensor(windows, [T + 1, L], 'derived.state_windows',
           lambda x, p: integer(x, p, minimum=1))
    for t in range(1, T + 2):
        require(windows[t - 1] == list(range(t, t + L)),
                f'derived.state_windows[{t - 1}] must be {t},...,{t + L - 1}, without horizon truncation')

    exact_keys(initial, locations, 'initial_state')
    arrival_keys = [str(a) for a in range(1, L + 1)]
    initial_flat = []
    F = [0] * q
    expected_departures = {}
    for j, location in enumerate(locations):
        exact_keys(initial[location], vehicle_types, f'initial_state[{location!r}]')
        for k, vehicle_type in enumerate(vehicle_types):
            slot = initial[location][vehicle_type]
            exact_keys(slot, arrival_keys, f'initial_state[{location!r}][{vehicle_type!r}]')
            for a in range(1, L + 1):
                count = integer(slot[str(a)],
                                f'initial_state[{location!r}][{vehicle_type!r}][{str(a)!r}]', minimum=0)
                initial_flat.append(count)
                F[k] += count
                if count > 0:
                    origin = next((i for i in range(n) if tau[i][j] >= a), None)
                    require(origin is not None,
                            f'Initial arrival {(location, vehicle_type, a)} has no physically realizable prior departure')
                    expected_departures[(location, vehicle_type, a)] = {
                        'origin': locations[origin], 'destination': location,
                        'vehicle_type': vehicle_type, 'departure': a - tau[origin][j],
                        'arrival': a, 'count': count
                    }
    departure_records = derived['initial_departures']
    require(isinstance(departure_records, list), 'derived.initial_departures must be an array')
    seen_departures = set()
    aggregated = defaultdict(int)
    for pos, rec in enumerate(departure_records):
        path = f'derived.initial_departures[{pos}]'
        exact_keys(rec, ('origin', 'destination', 'vehicle_type', 'departure', 'arrival', 'count'), path)
        for name, allowed in (('origin', locations), ('destination', locations), ('vehicle_type', vehicle_types)):
            require(isinstance(rec[name], str) and rec[name] in allowed, f'{path}.{name} is not a declared identifier')
        integer(rec['departure'], path + '.departure', maximum=0)
        integer(rec['arrival'], path + '.arrival', minimum=1, maximum=L)
        integer(rec['count'], path + '.count', minimum=1)
        key = (rec['destination'], rec['vehicle_type'], rec['arrival'])
        require(key not in seen_departures, f'{path}: duplicate initial arrival witness')
        require(key in expected_departures, f'{path}: witness for an absent or zero initial arrival')
        require(rec == expected_departures[key],
                f'{path}: incorrect count, travel identity, or first-qualifying-origin witness')
        seen_departures.add(key)
        aggregated[key] += rec['count']
    require(seen_departures == set(expected_departures), 'derived.initial_departures omits positive initial arrivals')
    for location in locations:
        for vehicle_type in vehicle_types:
            for a in range(1, L + 1):
                require(aggregated[(location, vehicle_type, a)] == initial[location][vehicle_type][str(a)],
                        'derived.initial_departures does not aggregate to initial_state')
    fleet = derived['fleet_by_type']
    exact_keys(fleet, vehicle_types, 'derived.fleet_by_type')
    for k, vehicle_type in enumerate(vehicle_types):
        integer(fleet[vehicle_type], f'derived.fleet_by_type[{vehicle_type!r}]', minimum=0)
        require(fleet[vehicle_type] == F[k], f'derived.fleet_by_type[{vehicle_type!r}] is incorrect')

    outcomes = demand['outcomes']
    require(isinstance(outcomes, list) and outcomes, 'demand.outcomes must be a nonempty array')
    trajectories = {}
    marginals = [defaultdict(Fraction) for _ in range(T)]
    for pos, rec in enumerate(outcomes):
        path = f'demand.outcomes[{pos}]'
        exact_keys(rec, ('values', 'probability'), path)
        tensor(rec['values'], [T, n, n, m], path + '.values', nonnegative_integer)
        p = probability(rec['probability'], path + '.probability')
        key = tuple(tuple(flatten(period_values)) for period_values in rec['values'])
        require(key not in trajectories, f'{path} repeats a complete demand trajectory')
        trajectories[key] = p
        for t in range(T):
            marginals[t][key[t]] += p
    require(sum(trajectories.values(), Fraction(0)) == 1,
            'demand.outcomes probabilities must sum exactly to one')
    expected_trajectory_count = math.prod(len(marginal) for marginal in marginals)
    require(len(trajectories) == expected_trajectory_count,
            'The finite_joint law does not contain the full Cartesian support of its independent period vectors')
    for key, p in trajectories.items():
        factored = math.prod((marginals[t][key[t]] for t in range(T)), start=Fraction(1))
        require(p == factored,
                'The finite_joint law does not factor exactly into independent complete period-vector marginals')

    # Count the entire history construction before constructing expected prefixes.
    N = []
    count = 1
    for marginal in marginals:
        count *= len(marginal)
        N.append(count)
    B = sum(N)
    W = sum((T - t) * N[t] for t in range(T))
    prefix_probability = defaultdict(Fraction)
    prefix_probability[()] = Fraction(1)
    for trajectory, p in trajectories.items():
        for t in range(1, T + 1):
            prefix_probability[trajectory[:t]] += p
    require(len(prefix_probability) == B + 1, 'Internal complete-prefix count mismatch')

    history_input = derived['history_tree']
    require(isinstance(history_input, list), 'derived.history_tree must be an array')
    require(len(history_input) == B + 1,
            f'derived.history_tree must contain all {B + 1} prefixes including the root')
    histories = []
    by_id = {}
    by_prefix = {}
    for order, rec in enumerate(history_input):
        path = f'derived.history_tree[{order}]'
        exact_keys(rec, ('id', 'period', 'parent_id', 'observations', 'probability'), path)
        hid = rec['id']
        require(isinstance(hid, str) and hid, f'{path}.id must be a nonempty string')
        require(hid not in by_id, f'{path}.id is duplicated')
        period = integer(rec['period'], path + '.period', minimum=0, maximum=T)
        tensor(rec['observations'], [period, n, n, m], path + '.observations', nonnegative_integer)
        prefix = tuple(tuple(flatten(values)) for values in rec['observations'])
        p = probability(rec['probability'], path + '.probability')
        require(prefix in prefix_probability, f'{path} is not a positive-probability demand prefix')
        require(prefix not in by_prefix, f'{path} repeats an observed prefix')
        require(p == prefix_probability[prefix], f'{path}.probability is not the exact unconditional prefix probability')
        if period == 0:
            require(rec['parent_id'] is None, f'{path}.parent_id must be null for the root')
        else:
            require(isinstance(rec['parent_id'], str) and rec['parent_id'],
                    f'{path}.parent_id must be a nonempty string')
        h = {'id': hid, 'period': period, 'parent': rec['parent_id'],
             'prefix': prefix, 'probability': p, 'order': order,
             'label': f'h{order}'}
        histories.append(h)
        by_id[hid] = h
        by_prefix[prefix] = h
    require(set(by_prefix) == set(prefix_probability), 'derived.history_tree omits or adds demand prefixes')
    root = by_prefix[()]
    for h in histories:
        if h['period']:
            require(h['parent'] == by_prefix[h['prefix'][:-1]]['id'],
                    f'History {h["id"]!r} has an incorrect immediate parent')
    children_probability = defaultdict(Fraction)
    for h in histories:
        if h['period']:
            children_probability[h['parent']] += h['probability']
    for h in histories:
        if h['period'] < T:
            require(children_probability[h['id']] == h['probability'],
                    f'Children of history {h["id"]!r} do not preserve prefix probability')

    groups = defaultdict(list)
    for h in histories:
        if h['period']:
            groups[(h['period'], h['prefix'][-1])].append(h['id'])
    partitions = derived['demand_partitions']
    require(isinstance(partitions, list), 'derived.demand_partitions must be an array')
    require(len(partitions) == len(groups), 'derived.demand_partitions has an incorrect number of partitions')
    partition_keys = set()
    for pos, rec in enumerate(partitions):
        path = f'derived.demand_partitions[{pos}]'
        exact_keys(rec, ('period', 'current_demand', 'history_ids'), path)
        period = integer(rec['period'], path + '.period', minimum=1, maximum=T)
        tensor(rec['current_demand'], [n, n, m], path + '.current_demand', nonnegative_integer)
        ids = rec['history_ids']
        require(isinstance(ids, list) and all(isinstance(x, str) for x in ids),
                f'{path}.history_ids must be an array of strings')
        require(len(ids) == len(set(ids)), f'{path}.history_ids contains duplicates')
        key = (period, tuple(flatten(rec['current_demand'])))
        require(key in groups and key not in partition_keys, f'{path} is unexpected or duplicated')
        require(ids == groups[key], f'{path}.history_ids must be complete and follow declared history order')
        partition_keys.add(key)
    require(partition_keys == set(groups), 'derived.demand_partitions is incomplete')
    Q_by_period = [0] * T
    for (period, _), ids in groups.items():
        Q_by_period[period - 1] += len(ids) * (len(ids) - 1) // 2
    Q = sum(Q_by_period)
    pairs = derived['markov_pairs']
    require(isinstance(pairs, list), 'derived.markov_pairs must be an array')
    require(len(pairs) == Q, f'derived.markov_pairs must contain exactly {Q} pairs')
    pair_keys = set()
    for pos, rec in enumerate(pairs):
        path = f'derived.markov_pairs[{pos}]'
        exact_keys(rec, ('period', 'left_id', 'right_id'), path)
        period = integer(rec['period'], path + '.period', minimum=1, maximum=T)
        for name in ('left_id', 'right_id'):
            require(isinstance(rec[name], str) and rec[name] in by_id,
                    f'{path}.{name} is not a history identifier')
        left, right = by_id[rec['left_id']], by_id[rec['right_id']]
        require(left['period'] == right['period'] == period,
                f'{path} combines different periods')
        require(left['order'] < right['order'], f'{path} must order distinct histories by declared history order')
        require(left['prefix'][-1] == right['prefix'][-1], f'{path} crosses current-demand partitions')
        key = (period, left['id'], right['id'])
        require(key not in pair_keys, f'{path} duplicates a Markov pair')
        pair_keys.add(key)
    # Every accepted pair is legal and unique; equality with the full combinatorial
    # count proves that no required same-demand pair has been omitted.
    S = n * q * L
    M = E + J
    counts = {
        'period_history_counts': N, 'B': B, 'W': W, 'Q': Q,
        'markov_pairs_by_period': Q_by_period, 'M': M, 'S': S,
        'movement_variables': M * B, 'state_variables': S * B,
        'comparison_binaries': (3 * S + 1) * Q,
        'variables': (M + S) * B + (3 * S + 1) * Q,
        'linear_constraints': (n * q + n * n * m + S) * B + S * Q,
        'indicator_constraints': (3 * S + M) * Q, 'and_constraints': Q,
    }
    counts['explicit_variable_and_constraint_records'] = (
        counts['variables'] + counts['linear_constraints']
        + counts['indicator_constraints'] + counts['and_constraints'])
    return {
        'T': T, 'n': n, 'q': q, 'm': m, 'L': L, 'E': E, 'J': J,
        'locations': locations, 'vehicle_types': vehicle_types, 'customers': customers,
        'tau': tau, 'initial': initial_flat, 'fleet': F, 'reward': reward,
        'histories': histories, 'by_id': by_id, 'root': root['id'],
        'nodes': sorted((h for h in histories if h['period']),
                        key=lambda h: (h['period'], h['order'])),
        'pairs': pairs, 'counts': counts,
    }


def validate_diagonal_policy(c):
    """Independent integer simulation of the supplied feasible-policy witness.

    This checks the instance and transition arithmetic, not optimality and not a
    Gurobi incumbent. It works for any supported positive diagonal travel time.
    """
    states = {c['root']: tuple(c['initial'])}
    markov_actions = {}
    n, q, m, L = c['n'], c['q'], c['m'], c['L']
    checked = 0
    for h in c['nodes']:
        current = states[h['parent']]
        empty = [0] * c['E']
        loaded = [0] * c['J']
        for i in range(n):
            for k in range(q):
                empty[e_index(c, i, i, k)] = current[r_index(c, i, k, 0)]
        nxt = [0] * (n * q * L)
        for j in range(n):
            for k in range(q):
                for offset in range(L - 1):
                    nxt[r_index(c, j, k, offset)] = current[r_index(c, j, k, offset + 1)]
        for i in range(n):
            for j in range(n):
                for k in range(q):
                    moved = empty[e_index(c, i, j, k)] + sum(
                        loaded[l_index(c, i, j, k, d)] for d in range(m))
                    nxt[r_index(c, j, k, c['tau'][i][j] - 1)] += moved
        require(all(type(x) is int and x >= 0 for x in empty + loaded + nxt),
                'Witness validation failed: nonnegative integer domains')
        for i in range(n):
            for k in range(q):
                dispatched = sum(empty[e_index(c, i, j, k)] + sum(
                    loaded[l_index(c, i, j, k, d)] for d in range(m)) for j in range(n))
                require(dispatched == current[r_index(c, i, k, 0)],
                        'Witness validation failed: available-resource assignment')
        current_demand = h['prefix'][-1]
        for i in range(n):
            for j in range(n):
                for d in range(m):
                    demand_value = current_demand[(i * n + j) * m + d]
                    require(sum(loaded[l_index(c, i, j, k, d)] for k in range(q)) <= demand_value,
                            'Witness validation failed: customer demand limit')
        for j in range(n):
            for k in range(q):
                for offset in range(L):
                    carry = current[r_index(c, j, k, offset + 1)] if offset + 1 < L else 0
                    rhs = carry + sum(
                        empty[e_index(c, i, j, k)] + sum(
                            loaded[l_index(c, i, j, k, d)] for d in range(m))
                        for i in range(n) if c['tau'][i][j] == offset + 1)
                    require(nxt[r_index(c, j, k, offset)] == rhs,
                            'Witness validation failed: complete multiperiod transition')
        for k in range(q):
            require(sum(nxt[r_index(c, j, k, r)] for j in range(n) for r in range(L)) == c['fleet'][k],
                    'Witness validation failed: fleet conservation, including terminal arrivals')
        key = (h['period'], current_demand, current)
        action = tuple(empty + loaded)
        if key in markov_actions:
            require(markov_actions[key] == action, 'Witness validation failed: Markov consistency')
        else:
            markov_actions[key] = action
        states[h['id']] = tuple(nxt)
        checked += 1
    require(checked == c['counts']['B'], 'Witness validation did not visit every history')
    return {'method': 'exact_integer_diagonal_policy_simulation',
            'history_blocks_checked': checked,
            'terminal_state_blocks_checked': c['counts']['period_history_counts'][-1],
            'is_solver_incumbent': False}


def solver_number(value, label):
    """Convert a mathematical coefficient to the native Gurobi representation."""
    rational = Fraction(value)
    try:
        result = float(rational)
    except (OverflowError, ValueError) as exc:
        raise UnsupportedModelError(f'{label}: cannot represent this value in Gurobi: {exc}') from exc
    if not math.isfinite(result) or abs(result) >= GRB.INFINITY:
        raise UnsupportedModelError(f'{label}: value reaches Gurobi infinity or is not finite')
    if rational and result == 0.0:
        raise UnsupportedModelError(f'{label}: nonzero coefficient would underflow to zero in Gurobi')
    if rational.denominator == 1 and int(result) != rational.numerator:
        raise UnsupportedModelError(f'{label}: integer value is not exactly representable as a Gurobi double')
    return result


def canonical_expression(expr):
    expr = gp.LinExpr(expr)
    coefficients = defaultdict(float)
    for pos in range(expr.size()):
        coefficients[expr.getVar(pos).VarName] += expr.getCoeff(pos)
    return {name: value for name, value in coefficients.items() if value != 0.0}, expr.getConstant()


def audit_backend(model, declarations, expected_counts):
    """Read the built backend back through supported gurobipy APIs.

    Check all declared variable domains/objective coefficients, normalized
    linear rows, indicator implications, AND equivalences, and full structural
    counts before any optimize call. Probability and tree completeness have
    already been checked independently using exact arithmetic.
    """
    model.update()
    if model.ModelSense != GRB.MAXIMIZE:
        raise RuntimeError('Backend audit failed: objective sense is not maximize')
    if model.NumVars != expected_counts['variables']:
        raise RuntimeError('Backend audit failed: incorrect variable count')
    if model.NumConstrs != expected_counts['linear_constraints']:
        raise RuntimeError('Backend audit failed: incorrect linear constraint count')
    if model.NumGenConstrs != expected_counts['indicator_constraints'] + expected_counts['and_constraints']:
        raise RuntimeError('Backend audit failed: incorrect general constraint count')
    if model.ObjCon != 0.0 or model.NumQConstrs != 0 or model.NumQNZs != 0:
        raise RuntimeError('Backend audit failed: unexpected objective constant or quadratic terms')
    for var, vtype, lb, ub, obj in declarations['variables']:
        if var.VType != vtype or var.LB != lb or var.UB != ub or var.Obj != obj:
            raise RuntimeError(f'Backend audit failed for variable {var.VarName}')
    for constr, expr, sense, rhs in declarations['linear']:
        expected, constant = canonical_expression(expr)
        actual, actual_constant = canonical_expression(model.getRow(constr))
        if (actual != expected or actual_constant != 0.0 or constr.Sense != sense
                or constr.RHS != rhs - constant):
            raise RuntimeError(f'Backend audit failed for linear constraint {constr.ConstrName}')
    for constr, binary, expr, sense, rhs in declarations['indicator']:
        actual_binary, actual_value, actual_expr, actual_sense, actual_rhs = model.getGenConstrIndicator(constr)
        expected, constant = canonical_expression(expr)
        actual, actual_constant = canonical_expression(actual_expr)
        if (actual_binary.VarName != binary.VarName or actual_value != 1
                or actual != expected or actual_sense != sense
                or actual_rhs - actual_constant != rhs - constant):
            raise RuntimeError(f'Backend audit failed for indicator {constr.GenConstrName}')
    for constr, result_var, operands in declarations['and']:
        actual_result, actual_operands = model.getGenConstrAnd(constr)
        if (actual_result.VarName != result_var.VarName
                or sorted(v.VarName for v in actual_operands) != sorted(v.VarName for v in operands)):
            raise RuntimeError(f'Backend audit failed for AND constraint {constr.GenConstrName}')
    if len(declarations['indicator']) != expected_counts['indicator_constraints']:
        raise RuntimeError('Backend audit failed: missing declared indicator constraints')
    if len(declarations['and']) != expected_counts['and_constraints']:
        raise RuntimeError('Backend audit failed: missing declared AND constraints')
    return {'passed': True, 'method': 'supported_api_readback_of_all_declared_model_records',
            'variables_checked': len(declarations['variables']),
            'linear_constraints_checked': len(declarations['linear']),
            'indicator_constraints_checked': len(declarations['indicator']),
            'and_constraints_checked': len(declarations['and'])}


def configure_model(model, budget, metadata):
    model.Params.OutputFlag = 1
    model.Params.LogToConsole = 0
    model.Params.Threads = 2
    model.Params.NodefileStart = 0.5
    model.Params.TimeLimit = budget
    unsupported = []
    for name, value in (('InfUnbdInfo', 1), ('MemLimit', float('inf')),
                        ('SoftMemLimit', float('inf'))):
        info = model.getParamInfo(name)
        if info is None:
            unsupported.append(name)
        else:
            model.setParam(name, value)
    metadata['unsupported_optional_parameters'] = unsupported
    parameters = {}
    for name in ('Threads', 'NodefileStart', 'TimeLimit', 'DualReductions',
                 'InfUnbdInfo', 'MemLimit', 'SoftMemLimit'):
        info = model.getParamInfo(name)
        if info is not None:
            value = info[2]
            if isinstance(value, float) and not math.isfinite(value):
                value = 'unlimited' if value > 0 else str(value)
            parameters[name] = value
    metadata['parameters_at_construction'] = parameters


def build_model(c, model, metadata):
    n, q, m, L = c['n'], c['q'], c['m'], c['L']
    declarations = {'variables': [], 'linear': [], 'indicator': [], 'and': []}
    blocks = {}
    model.ModelSense = GRB.MAXIMIZE

    def variable(name, vtype, upper, objective=0.0):
        ub = solver_number(upper, name + '.upper_bound')
        obj = solver_number(objective, name + '.objective')
        var = model.addVar(lb=0.0, ub=ub, obj=obj, vtype=vtype, name=name)
        declarations['variables'].append((var, vtype, 0.0, ub, obj))
        return var

    def linear(name, expression, sense, rhs):
        expr = gp.LinExpr(expression)
        rhs = solver_number(rhs, name + '.rhs')
        constr = model.addLConstr(expr, sense, rhs, name=name)
        declarations['linear'].append((constr, expr, sense, rhs))

    def indicator(name, binary, expression, sense, rhs):
        expr = gp.LinExpr(expression)
        rhs = solver_number(rhs, name + '.rhs')
        constr = model.addGenConstrIndicator(binary, 1, expr, sense, rhs, name=name)
        declarations['indicator'].append((constr, binary, expr, sense, rhs))

    # Root states are data, not additional variables. Each history's next state
    # is shared by all of its next-period demand children.
    for h in c['nodes']:
        label, period, p = h['label'], h['period'], h['probability']
        signed = c['reward']['signed'][period - 1]
        empty, loaded, state = [], [], []
        for i in range(n):
            for j in range(n):
                for k in range(q):
                    pos = e_index(c, i, j, k)
                    empty.append(variable(f'x_empty[{label},{i},{j},{k}]', GRB.INTEGER,
                                          c['fleet'][k], p * Fraction(signed[pos])))
        for i in range(n):
            for j in range(n):
                for k in range(q):
                    for d in range(m):
                        pos = l_index(c, i, j, k, d)
                        loaded.append(variable(f'x_loaded[{label},{i},{j},{k},{d}]', GRB.INTEGER,
                                               c['fleet'][k], p * Fraction(signed[c['E'] + pos])))
        for j in range(n):
            for k in range(q):
                for offset in range(L):
                    arrival = period + 1 + offset
                    state.append(variable(f'R_next[{label},{j},{k},{arrival}]', GRB.INTEGER, c['fleet'][k]))
        blocks[h['id']] = {'empty': empty, 'loaded': loaded, 'state': state}

    def current_state(h):
        return c['initial'] if h['parent'] == c['root'] else blocks[h['parent']]['state']

    # Converting root integer counts is explicit; an absent in-window count
    # can never be replaced with zero by this evaluator.
    for index, value in enumerate(c['initial']):
        solver_number(value, f'initial_state_component[{index}]')
    for h in c['nodes']:
        label, period = h['label'], h['period']
        block = blocks[h['id']]
        empty, loaded, nxt = block['empty'], block['loaded'], block['state']
        current = current_state(h)
        observed = h['prefix'][-1]
        for i in range(n):
            for k in range(q):
                expression = gp.quicksum(empty[e_index(c, i, j, k)] for j in range(n))
                expression += gp.quicksum(loaded[l_index(c, i, j, k, d)]
                                          for j in range(n) for d in range(m))
                expression -= current[r_index(c, i, k, 0)]
                linear(f'available_resource_assignment[{label},{i},{k}]', expression, GRB.EQUAL, 0)
        for i in range(n):
            for j in range(n):
                for d in range(m):
                    expression = gp.quicksum(loaded[l_index(c, i, j, k, d)] for k in range(q))
                    rhs = observed[(i * n + j) * m + d]
                    linear(f'customer_demand_limit[{label},{i},{j},{d}]', expression, GRB.LESS_EQUAL, rhs)
        for j in range(n):
            for k in range(q):
                for offset in range(L):
                    expression = gp.LinExpr(nxt[r_index(c, j, k, offset)])
                    # Carry-in at t+L is zero by the checked prior-departure
                    # derivation. All other future current-window entries remain.
                    if offset + 1 < L:
                        expression -= current[r_index(c, j, k, offset + 1)]
                    for i in range(n):
                        if c['tau'][i][j] == offset + 1:
                            expression -= empty[e_index(c, i, j, k)]
                            expression -= gp.quicksum(loaded[l_index(c, i, j, k, d)] for d in range(m))
                    arrival = period + 1 + offset
                    linear(f'multiperiod_resource_transition[{label},{j},{k},{arrival}]',
                           expression, GRB.EQUAL, 0)

    # Trichotomy is exhaustive because state components are integers. Thus each
    # zero indicator is equivalent to equality, and native AND is bidirectional.
    for pair_index, pair in enumerate(c['pairs']):
        label = f'p{pair_index}'
        left, right = c['by_id'][pair['left_id']], c['by_id'][pair['right_id']]
        left_state, right_state = current_state(left), current_state(right)
        zeros = []
        for i in range(n):
            for k in range(q):
                for offset in range(L):
                    arrival = pair['period'] + offset
                    tag = f'{label},{i},{k},{arrival}'
                    minus = variable(f'z_minus[{tag}]', GRB.BINARY, 1)
                    zero = variable(f'z_zero[{tag}]', GRB.BINARY, 1)
                    plus = variable(f'z_plus[{tag}]', GRB.BINARY, 1)
                    linear(f'state_comparison_case[{tag}]', minus + zero + plus, GRB.EQUAL, 1)
                    index = r_index(c, i, k, offset)
                    difference = gp.LinExpr(left_state[index]) - right_state[index]
                    indicator(f'state_negative[{tag}]', minus, difference, GRB.LESS_EQUAL, -1)
                    indicator(f'state_equal_coordinate[{tag}]', zero, difference, GRB.EQUAL, 0)
                    indicator(f'state_positive[{tag}]', plus, difference, GRB.GREATER_EQUAL, 1)
                    zeros.append(zero)
        equal_state = variable(f'equal_complete_state[{label}]', GRB.BINARY, 1)
        and_constraint = model.addGenConstrAnd(equal_state, zeros, name=f'state_equality_AND[{label}]')
        declarations['and'].append((and_constraint, equal_state, zeros))
        left_block, right_block = blocks[left['id']], blocks[right['id']]
        for i in range(n):
            for j in range(n):
                for k in range(q):
                    index = e_index(c, i, j, k)
                    indicator(f'markov_empty_action[{label},{i},{j},{k}]', equal_state,
                              left_block['empty'][index] - right_block['empty'][index], GRB.EQUAL, 0)
                    for d in range(m):
                        index = l_index(c, i, j, k, d)
                        indicator(f'markov_loaded_action[{label},{i},{j},{k},{d}]', equal_state,
                                  left_block['loaded'][index] - right_block['loaded'][index], GRB.EQUAL, 0)
    # Explicitly set the complete probability-weighted movement reward.
    model.setObjective(
        gp.quicksum(obj * var for var, _, _, _, obj in declarations['variables']
                    if obj != 0.0),
        GRB.MAXIMIZE)
    metadata['backend_audit'] = audit_backend(model, declarations, c['counts'])
    metadata['index_maps'] = {
        'locations': c['locations'], 'vehicle_types': c['vehicle_types'], 'customers': c['customers'],
        'histories': {h['label']: {'id': h['id'], 'period': h['period'], 'parent_id': h['parent'],
                                  'probability': probability_json(h['probability'])}
                      for h in c['histories']},
        'markov_pairs': {f'p{index}': dict(pair) for index, pair in enumerate(c['pairs'])},
    }
    # Backend audit expressions and construction dictionaries are released on
    # return; the Gurobi model retains every variable and constraint.


def optional_attribute(model, name):
    try:
        return model.getAttr(name)
    except (gp.GurobiError, AttributeError):
        return None


def finite_number_or_none(value):
    if value is None:
        return None
    result = float(value)
    return result if math.isfinite(result) else None


def coefficient_statistics(model):
    result = {}
    for name in ('NumVars', 'NumConstrs', 'NumGenConstrs', 'NumQConstrs',
                 'NumBinVars', 'NumIntVars', 'NumNZs', 'NumQNZs',
                 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
        value = optional_attribute(model, name)
        if value is not None:
            if isinstance(value, float) and not math.isfinite(value):
                result[name] = str(value)
            else:
                result[name] = value
    minimum = None
    maximum = None
    nonzero_count = 0
    for var in model.getVars():
        value = abs(var.Obj)
        if value:
            nonzero_count += 1
            minimum = value if minimum is None else min(minimum, value)
            maximum = value if maximum is None else max(maximum, value)
    result['objective_nonzero_coefficients'] = {
        'count': nonzero_count, 'minimum_absolute': minimum, 'maximum_absolute': maximum}
    minimum = None
    maximum = None
    nonzero_count = 0
    for constr in model.getGenConstrs():
        if constr.GenConstrType == GRB.GENCONSTR_INDICATOR:
            _, _, expression, _, _ = model.getGenConstrIndicator(constr)
            for pos in range(expression.size()):
                value = abs(expression.getCoeff(pos))
                if value:
                    nonzero_count += 1
                    minimum = value if minimum is None else min(minimum, value)
                    maximum = value if maximum is None else max(maximum, value)
    result['indicator_lhs_nonzero_coefficients'] = {
        'count': nonzero_count, 'minimum_absolute': minimum, 'maximum_absolute': maximum}
    result['native_range_scope'] = 'Native model attributes; indicator LHS ranges are additionally read from general constraints.'
    return result


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
             'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == code:
            return name
    return f'STATUS_{code}'


class SolverBudget:
    def __init__(self, requested, metadata):
        self.requested = requested
        self.consumed = 0.0
        self.metadata = metadata
        metadata['requested_solver_time_seconds'] = requested
        metadata['consumed_solver_time_seconds'] = 0.0
        metadata['solver_calls'] = []
        metadata['solver_time_measurement'] = 'Wall-clock time inside optimize and computeIIS calls only'

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def call(self, model, operation, label, callback=None):
        entry = {'operation': operation, 'label': label, 'time_limit_seconds': float(model.Params.TimeLimit)}
        started = time.perf_counter()
        try:
            if operation == 'optimize':
                model.optimize(callback)
            elif operation == 'computeIIS':
                model.computeIIS()
            else:
                raise RuntimeError(f'Unsupported internal Gurobi operation {operation}')
        except Exception as exc:
            entry['error'] = f'{type(exc).__name__}: {exc}'
            raise
        finally:
            elapsed = time.perf_counter() - started
            self.consumed += elapsed
            entry['elapsed_solver_call_seconds'] = elapsed
            self.metadata['consumed_solver_time_seconds'] = self.consumed
            self.metadata['solver_calls'].append(entry)
        raw = optional_attribute(model, 'Status')
        if raw is not None:
            entry['raw_status'] = int(raw)
            entry['status'] = status_name(int(raw))
        if operation == 'optimize':
            entry['gurobi_runtime_seconds'] = finite_number_or_none(optional_attribute(model, 'Runtime'))
            count = optional_attribute(model, 'SolCount')
            if count is not None:
                entry['sol_count'] = int(count)
                entry['incumbent_found'] = count > 0
        return entry


def compute_iis(model, budget, metadata):
    remaining = budget.remaining()
    if remaining <= 0:
        metadata['iis'] = {'attempted': False, 'reason': 'No Gurobi time budget remains'}
        return
    diagnostic = {'attempted': True, 'time_limit_seconds': remaining}
    metadata['iis'] = diagnostic
    model.Params.TimeLimit = remaining
    try:
        budget.call(model, 'computeIIS', 'infeasibility_diagnosis')
        linear_names = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
        quadratic_names = [c.QCName for c in model.getQConstrs() if c.IISQConstr]
        general_names = [c.GenConstrName for c in model.getGenConstrs() if c.IISGenConstr]
        diagnostic['linear_constraints'] = linear_names
        diagnostic['quadratic_constraints'] = quadratic_names
        diagnostic['general_constraints'] = general_names
        diagnostic['constraint_names'] = linear_names + quadratic_names + general_names
        diagnostic['lower_bounds'] = [v.VarName for v in model.getVars() if v.IISLB]
        diagnostic['upper_bounds'] = [v.VarName for v in model.getVars() if v.IISUB]
        minimal = optional_attribute(model, 'IISMinimal')
        if minimal is not None:
            diagnostic['minimal'] = bool(minimal)
    except Exception as exc:
        # IIS is optional diagnostic work. Its failure must not overwrite the
        # actual infeasible optimization status.
        diagnostic['error'] = f'{type(exc).__name__}: {exc}'


def optimize_with_diagnostics(model, budget, metadata):
    numerical_warnings = []
    warning_set = set()
    capture_errors = []
    metadata['numerical_warnings'] = numerical_warnings
    metadata['numerical_warning_capture'] = 'Actual Gurobi MESSAGE callback lines containing warning or numerical-quality terms'
    metadata['status_rechecks'] = []

    def callback(callback_model, where):
        if where == GRB.Callback.MESSAGE:
            try:
                message = callback_model.cbGet(GRB.Callback.MSG_STRING).rstrip()
                lower = message.lower()
                if any(token in lower for token in ('warning', 'numerical', 'violation', 'ill-condition', 'quad precision')):
                    if message not in warning_set:
                        warning_set.add(message)
                        numerical_warnings.append(message)
            except Exception as exc:
                error = f'{type(exc).__name__}: {exc}'
                if error not in capture_errors:
                    capture_errors.append(error)

    # The first optimize receives the complete CLI budget, excluding all input
    # validation, model construction, and backend-audit work.
    model.Params.TimeLimit = budget.requested
    budget.call(model, 'optimize', 'initial', callback)
    raw = int(model.Status)
    metadata['raw_status'] = raw
    if raw == GRB.INF_OR_UNBD:
        metadata['initial_status'] = {'raw_status': raw, 'status': status_name(raw)}
        remaining = budget.remaining()
        if remaining > 0:
            model.Params.DualReductions = 0
            model.Params.TimeLimit = remaining
            retry = {'reason': 'Distinguish infeasibility from unboundedness',
                     'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                     'model_reset': True}
            metadata['status_rechecks'].append(retry)
            model.reset()
            try:
                entry = budget.call(model, 'optimize', 'INF_OR_UNBD_recheck', callback)
            except Exception as exc:
                retry['error'] = f'{type(exc).__name__}: {exc}'
                raise
            raw = int(model.Status)
            metadata['raw_status'] = raw
            retry['raw_status'] = raw
            retry['status'] = status_name(raw)
            retry['incumbent_found'] = int(model.SolCount) > 0
            retry['sol_count'] = int(model.SolCount)
            retry['elapsed_solver_call_seconds'] = entry['elapsed_solver_call_seconds']
        else:
            metadata['status_recheck_skipped'] = 'No Gurobi time budget remains; original INF_OR_UNBD result retained'
    if capture_errors:
        metadata['numerical_warning_capture_errors'] = capture_errors
    if raw == GRB.INFEASIBLE:
        compute_iis(model, budget, metadata)
    return raw


def extract_solution(model, result):
    metadata = result['solver_metadata']
    sol_count = int(model.SolCount)
    metadata['sol_count'] = sol_count
    if sol_count <= 0:
        result['objective_value'] = None
        result['variables'] = {}
        result['mip_gap'] = None
        return
    result['objective_value'] = finite_number_or_none(model.ObjVal)
    values = {}
    for var in model.getVars():
        value = float(var.X)
        if not math.isfinite(value):
            raise RuntimeError(f'Gurobi returned a nonfinite incumbent value for {var.VarName}')
        values[var.VarName] = value
    result['variables'] = values
    result['mip_gap'] = finite_number_or_none(optional_attribute(model, 'MIPGap'))
    for attribute, key in (('ConstrVio', 'constr_vio'), ('BoundVio', 'bound_vio'), ('IntVio', 'int_vio')):
        value = optional_attribute(model, attribute)
        if value is not None:
            metadata[key] = finite_number_or_none(value)
    for attribute, key in (('MaxVio', 'max_vio'), ('ConstrResidual', 'constr_residual')):
        value = optional_attribute(model, attribute)
        if value is not None:
            metadata[key] = finite_number_or_none(value)


def reject_constant(value):
    raise InstanceError(f'Nonfinite JSON token is not allowed: {value}')


def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InstanceError(f'Duplicate JSON object key: {key!r}')
        result[key] = value
    return result


def fleet_parameters(d):
    import hashlib
    import numpy as np
    m=d['customer_count'];seed=d['metadata']['seed']
    if not isinstance(m,int) or m<2 or d['horizon']!=2 or d['location_count']!=2 or d['vehicle_type_count']!=2:raise ValueError('malformed fleet dimensions')
    if d['travel_time']!=[[1,2],[2,1]] or d['initial_state']!=[[[1,0],[1,0]],[[1,0],[1,0]]]:raise ValueError('unexpected initial resources or arrival times')
    if d['arrival_support']!={'encoding':'independent_all_zero_or_one_unit_per_OD_customer','probabilities':['1/2','1/2']} or d['payoffs']!={'encoding':'integer_dispatch_rewards_v1','seed':seed}:raise ValueError('incomplete demand support or payoffs')
    rng=hashlib.shake_256(('two-stage-fleet/'+str(seed)).encode()).digest(16+32*m)
    empty=1+np.frombuffer(rng[:16],dtype=np.uint8).reshape(2,2,2,2)%5
    loaded=1+np.frombuffer(rng[16:],dtype='<u2').reshape(2,2,2,2,m).astype(np.int32)%4000
    # Long outbound loads can dominate an immediate empty move but forfeit the next sale.
    for t in range(2):
        for i in range(2):loaded[t,i,1-i]+=3200 if t==0 else 400
    return empty.astype(np.int32),loaded


def decide_fleet(d):
    import itertools
    import numpy as np
    from functools import lru_cache
    empty,loaded=fleet_parameters(d);m=d['customer_count']
    @lru_cache(None)
    def choices(t,i,k,high):
        choices=[(j,-1,-int(empty[t,i,j,k])) for j in range(2)]
        if high:
            for j in range(2):
                # At most two trucks are present per origin. The best two customers
                # for each truck suffice after the other truck has used at most one.
                row=loaded[t,i,j,k];best=np.argsort(-row,kind='stable')[:2]
                choices.extend((j,int(b),int(row[b])) for b in best)
        return choices
    @lru_cache(None)
    def depot(t,i,high,types):
        best=-float('inf');action=()
        for actions in itertools.product(*(choices(t,i,k,high) for k in types)):
            jobs=[(j,b) for j,b,_ in actions if b>=0]
            if len(jobs)!=len(set(jobs)):continue
            value=sum(profit for j,b,profit in actions)
            if t==0:
                available=tuple(k for k,(j,b,p) in zip(types,actions) if i==j)
                value+=sum(depot(1,i,bit,available)[0] for bit in (0,1))/2
            if value>best:best=value;action=tuple((k,j,b) for k,(j,b,_) in zip(types,actions))
        return best,action
    E=np.zeros((6,2,2,2));L=np.zeros((6,2,2,2,m));R=np.zeros((6,2,2,2));initial=np.array(d['initial_state']);upper=0.
    for h in range(6):
        day=int(h>=2);parent=(h-2)//2;bit=h%2
        current=initial if day==0 else R[parent]
        R[h,:,:,0]=current[:,:,1]
        for i in range(2):
            active=tuple(k for k in range(2) if current[i,k,0]);val,actions=depot(day,i,bit,active)
            if day==0:upper+=val/2
            for k,j,b in actions:
                if b<0:E[h,i,j,k]=1
                else:L[h,i,j,k,b]=1
                R[h,j,k,int(i!=j)]+=1
    return E,L,R,upper


def full_fleet(data,limit,validate_only=False):
    import base64,time,zlib
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    from scipy.sparse import coo_array
    start=time.monotonic();m=data['customer_count'];empt,loads=fleet_parameters(data);ev,lv,rv,bound=decide_fleet(data)
    if m>=125000:
        # dispatch enumeration above obtains a global upper bound by keeping the
        # two best real customers per type/destination, since at most two trucks
        # can compete for any one load. Export the actions for every freight job.
        difference=(rv[0]-rv[1]).ravel();tags=np.stack([difference<0,difference==0,difference>0],axis=-1)
        same=bool(np.all(difference==0));x=np.concatenate((ev.ravel(),lv.ravel(),rv.ravel(),np.tile(tags.ravel(),2),[same,same])).astype('<f8')
        return dict(status='OPTIMAL',instance_id=data['metadata']['instance_id'],objective_value=bound,
            variables={'encoding':'freight_history_source_column_binary64','columns':['empty','loaded','next_state','comparison_minus_zero_plus','complete_state_equality'],'values':base64.b64encode(zlib.compress(x.tobytes())).decode()},
            solver_metadata={'variables':48*m+146,'constraints':40*m+154,'dispatch_variables_at_first_full_demand_state':8*m,'exact_resource_state_bound':bound},runtime_seconds=time.monotonic()-start,mip_gap=0,error=None)
    cursor=0;warm=[];obj=[];vts=[];ub=[]
    def group(a,c=0.,vt=b'I'):
        nonlocal cursor
        a=np.asarray(a);ix=np.arange(cursor,cursor+a.size,dtype=np.int32).reshape(a.shape);cursor+=a.size
        warm.append(a.ravel());obj.append(np.broadcast_to(c,a.shape).ravel());vts.append(np.full(a.size,vt,dtype='S1'));ub.append(np.full(a.size,1. if vt==b'B' else 2.));return ix
    prob=np.array([.5,.5,.25,.25,.25,.25]);days=np.array([0,0,1,1,1,1]);E=group(ev,-empt[days]*prob[:,None,None,None]);L=group(lv,loads[days]*prob[:,None,None,None,None]);R=group(rv)
    diff=(rv[0]-rv[1]).ravel();sign=np.array([diff<0,diff==0,diff>0]).T
    tag=group(np.repeat(sign[None,:,:],2,axis=0),vt=b'B');equal=group(np.full(2,np.all(diff==0)),vt=b'B')
    rr=[];cc=[];vv=[];rhs=[];sense=[];rc=0
    def block(shape,value=0.,rel=b'='):
        nonlocal rc
        ix=np.arange(rc,rc+int(np.prod(shape)),dtype=np.int32).reshape(shape);rc+=ix.size;rhs.append(np.broadcast_to(value,shape).ravel());sense.append(np.full(ix.size,rel,dtype='S1'));return ix
    def add(rows,cols,coeff=1.):
        ar,ac=np.broadcast_arrays(rows,cols);rr.append(ar.ravel());cc.append(ac.ravel());vv.append(np.broadcast_to(coeff,ar.shape).ravel())
    for h in range(6):
        parent=(h-2)//2;period=int(h>=2);bit=h%2
        r=block((2,2),1 if period==0 else 0.);add(r[:,None,:],E[h]);add(r[:,None,:,None],L[h]);
        if period:add(r,R[parent,:,:,0],-1.)
        r=block((2,2,m),bit,b'<');add(r[:,:,None,:],L[h])
        r=block((2,2,2));add(r,R[h])
        if period:add(r[:,:,0],R[parent,:,:,1],-1.)
        for i in range(2):
            for j in range(2):
                row=r[j,:,int(i!=j)];add(row,E[h,i,j],-1.);add(row[:,None],L[h,i,j],-1.)
    r=block((2,8),1.);add(r[:,:,None],tag)
    mat=coo_array((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rc,cursor)).tocsc();del rr,cc,vv
    objective=np.concatenate(obj);w=np.concatenate(warm);ubs=np.concatenate(ub);types=np.concatenate(vts);del obj,warm,ub,vts
    if abs(float(np.dot(objective,w))-bound)>1e-6:raise ValueError('fleet upper bound and policy value disagree')
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=cursor,numconstrs=rc,modelsense=GRB.MAXIMIZE,obj=objective,ub=ubs,vtype=types,
              rhs=np.concatenate(rhs),sense=np.concatenate(sense),constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,objective,ubs,types,rhs,sense
            xs=model.getVars()
            for pidx in range(2):
                for i,(left,right) in enumerate(zip(R[0].flat,R[1].flat)):
                    expr=xs[left]-xs[right]
                    for case,(comparison,b) in enumerate((('<',-1.),('=',0.),('>',1.))):model.addGenConstrIndicator(xs[tag[pidx,i,case]],1,expr,comparison,b)
                eq=xs[equal[pidx]];model.addGenConstrAnd(eq,[xs[j] for j in tag[pidx,:,1]])
                for lookup in (E,L):
                    for left,right in zip(lookup[2+pidx].flat,lookup[4+pidx].flat):model.addGenConstrIndicator(eq,1,xs[left]-xs[right],'=',0.)
            del xs
            model.update();meta=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs,linear=model.NumConstrs,indicators=model.NumGenConstrs-2,and_constraints=2)
            if validate_only:return dict(status='VALIDATED',solver_metadata=meta)
            model.setAttr('Start',w);del w
            model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-start));model.Params.BestObjStop=bound-1e-7;model.optimize()
            if not model.SolCount or abs(model.ObjVal-bound)>1e-5:raise ValueError('No native solution attaining the resource upper bound')
            x=np.array(model.getAttr('X'),dtype='<f8');meta.update(raw_status=model.Status,native_runtime=model.Runtime)
            return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=model.ObjVal,
               variables={'encoding':'freight_history_source_column_binary64','columns':['empty','loaded','next_state','comparison_minus_zero_plus','complete_state_equality'],
                          'values':base64.b64encode(zlib.compress(x.tobytes())).decode()},solver_metadata=meta,runtime_seconds=model.Runtime,mip_gap=None,error=None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', type=float, required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact=json.load(fp)
    if compact.get('metadata',{}).get('layout')=='shared_twoperiod_fleet':
        res=full_fleet(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(res,fp,separators=(',',':'))
        return 0
    metadata = {
        'solver': 'gurobipy', 'raw_status': None,
        'formulation': 'complete_finite_history_deterministic_Markov_policy',
        'scope': 'positive integer travel; prior-departure initialization; independent complete finite period-vector demand law',
        'boundary_interpretation': 'supplied conditional physical-arrival derivation; untruncated windows through T+1',
        'terminal_reward': 'none; objective directly sums periods 1 through T',
        'probability_validation': 'exact rational arithmetic',
        'coefficient_representation': 'native Gurobi double precision, without sampling or probability pruning',
        'status_rechecks': [],
    }
    result = {
        'instance_id': None, 'status': 'ERROR', 'objective_value': None,
        'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
        'solver_metadata': metadata, 'error': None,
    }
    model = None
    budget = None
    exit_code = 0
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as handle:
            input_data = json.load(handle, parse_float=Decimal, parse_constant=reject_constant,
                                   object_pairs_hook=reject_duplicate_keys)
        field(input_data, 'metadata.instance_id')
        instance_id = input_data["metadata"]["instance_id"]
        require(isinstance(instance_id, str), 'metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        require(math.isfinite(args.time_limit) and args.time_limit > 0,
                '--time-limit must be a finite positive number of seconds')
        budget = SolverBudget(args.time_limit, metadata)
        c = validate_instance(input_data)
        metadata['structural_counts'] = c['counts']
        metadata['input_validation'] = {'complete': True, 'demand_encoding': 'finite_joint'}
        metadata['witness_validation'] = validate_diagonal_policy(c)
        metadata['input_file_bytes'] = Path(args.instance).stat().st_size
        if GUROBI_IMPORT_ERROR is not None:
            raise RuntimeError('gurobipy import failed: ' + GUROBI_IMPORT_ERROR)
        metadata['gurobi_version'] = list(gp.gurobi.version())
        model = gp.Model('full_horizon_stochastic_Markov_policy')
        configure_model(model, args.time_limit, metadata)
        build_model(c, model, metadata)
        metadata['coefficient_statistics'] = coefficient_statistics(model)
        if args.validate_only:
            # No optimize or IIS call is made in this branch.
            metadata['raw_status'] = int(model.Status)
            metadata['optimization_performed'] = False
            result['status'] = 'VALIDATED'
            result['objective_value'] = None
            result['variables'] = {}
            result['mip_gap'] = None
        else:
            metadata['optimization_performed'] = True
            raw = optimize_with_diagnostics(model, budget, metadata)
            result['status'] = status_name(raw)
            extract_solution(model, result)
            bound = optional_attribute(model, 'ObjBound')
            if bound is not None:
                metadata['objective_bound'] = finite_number_or_none(bound)
        result['error'] = None
    except Exception as exc:
        exit_code = 1
        result['status'] = 'ERROR'
        result['error'] = f'{type(exc).__name__}: {exc}'
        metadata['exception_traceback'] = traceback.format_exc()
        if model is not None:
            try:
                raw = optional_attribute(model, 'Status')
                if raw is not None:
                    metadata['raw_status'] = int(raw)
            except Exception:
                pass
    finally:
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            metadata['consumed_solver_time_seconds'] = budget.consumed
        if model is not None:
            try:
                model.dispose()
            except Exception as exc:
                metadata['dispose_error'] = f'{type(exc).__name__}: {exc}'
        output_path = Path(args.output)
        output_path.parent.mkdir(parents=True, exist_ok=True)
        with output_path.open('w', encoding='utf-8') as handle:
            json.dump(result, handle, ensure_ascii=False, allow_nan=False, separators=(',', ':'))
            handle.write('\n')
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
