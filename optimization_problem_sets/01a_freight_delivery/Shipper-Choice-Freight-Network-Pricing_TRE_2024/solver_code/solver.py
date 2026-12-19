#!/usr/bin/env python3
'''Solve the selected deterministic CD-SNDP MILP using Gurobi.

Preserves objective (19), rows (2)-(7), (9)-(11), (20)-(35), and (56).
The supplied source evidence supports service-specific digit indices,
competitor-indexed binary indicators, and zero-inclusive integer domains.
The product auxiliaries remain integer and the multipliers nonnegative.
No equivalence to the preceding bilevel formulation is asserted.
'''

import argparse
import json
import math
import sys
import time
from decimal import Decimal
from fractions import Fraction


class InstanceValidationError(ValueError):
    pass


REQUIRED_DATA = (
    'V', 'Q', 'T_max', 't_sail', 't_port', 'c_FIX', 'c_VAR', 'D',
    'delta', 'phi', 'bar_U_O', 'beta_c', 'beta_f', 'U_h',
    'M_I', 'M_II', 'M_Ih', 'M_IIh',
)

STATUS_NAMES = {
    1: 'LOADED', 2: 'OPTIMAL', 3: 'INFEASIBLE', 4: 'INF_OR_UNBD',
    5: 'UNBOUNDED', 6: 'CUTOFF', 7: 'ITERATION_LIMIT', 8: 'NODE_LIMIT',
    9: 'TIME_LIMIT', 10: 'SOLUTION_LIMIT', 11: 'INTERRUPTED',
    12: 'NUMERIC', 13: 'SUBOPTIMAL', 14: 'INPROGRESS',
    15: 'USER_OBJ_LIMIT', 16: 'WORK_LIMIT', 17: 'MEM_LIMIT',
    18: 'LOCALLY_OPTIMAL', 19: 'LOCALLY_INFEASIBLE',
}


def status_name(raw_status):
    return STATUS_NAMES.get(raw_status, f'STATUS_{raw_status}')


def fail(path, message):
    raise InstanceValidationError(f'{path}: {message}')


def object_at(value, path):
    if not isinstance(value, dict):
        fail(path, 'expected a JSON object')
    return value


def required_fields(value, names, path):
    object_at(value, path)
    missing = [name for name in names if name not in value]
    if missing:
        fail(path, f'missing required fields {missing!r}')


def exact_keys(value, keys, path):
    object_at(value, path)
    expected, actual = set(keys), set(value)
    if expected != actual:
        fail(path, f'incorrect index keys; missing={sorted(expected - actual)!r}, '
                   f'unexpected={sorted(actual - expected)!r}')


def number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        fail(path, 'expected a finite JSON number, excluding booleans')
    try:
        converted = float(value)
    except (OverflowError, ValueError) as exc:
        fail(path, f'number is not representable as a finite solver coefficient: {exc}')
    if not math.isfinite(converted):
        fail(path, 'expected a finite solver-representable number')
    return value


def integer(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        fail(path, 'expected a JSON integer, excluding booleans')
    if minimum is not None and value < minimum:
        fail(path, f'expected an integer >= {minimum}')
    return value


def nonnegative_integer(value, path):
    integer(value, path, 0)
    number(value, path)


def binary(value, path):
    integer(value, path)
    if value not in (0, 1):
        fail(path, 'expected integer 0 or 1')


def nonnegative_number(value, path):
    number(value, path)
    if value < 0:
        fail(path, 'expected a nonnegative number')


def identifiers(value, path):
    if not isinstance(value, list):
        fail(path, 'expected an array')
    seen = set()
    for pos, item in enumerate(value):
        if not isinstance(item, str) or not item:
            fail(f'{path}[{pos}]', 'expected a nonempty string identifier')
        if item in seen:
            fail(path, f'duplicate identifier {item!r}')
        seen.add(item)
    return value


def indexed_tree(value, axes, checker, path):
    if not axes:
        checker(value, path)
        return
    exact_keys(value, axes[0], path)
    for key in axes[0]:
        indexed_tree(value[key], axes[1:], checker, f'{path}[{key!r}]')


def od_tree(value, destinations, axes, checker, path):
    exact_keys(value, destinations, path)
    for i, js in destinations.items():
        exact_keys(value[i], js, f'{path}[{i!r}]')
        for j in js:
            indexed_tree(value[i][j], axes, checker, f'{path}[{i!r}][{j!r}]')


def integer_array(value, path):
    if not isinstance(value, list):
        fail(path, 'expected an integer array')
    for pos, item in enumerate(value):
        integer(item, f'{path}[{pos}]')


def exact_ceil_log2(value):
    if value <= 0:
        raise ValueError('logarithm argument must be positive')
    numerator, denominator = value.numerator, value.denominator
    exponent = numerator.bit_length() - denominator.bit_length()
    if exponent >= 0:
        above = numerator > (denominator << exponent)
    else:
        above = (numerator << (-exponent)) > denominator
    return exponent + int(above)


def coefficient(value, path):
    try:
        converted = float(value)
    except (OverflowError, ValueError) as exc:
        fail(path, f'coefficient is not representable by Gurobi: {exc}')
    if not math.isfinite(converted):
        fail(path, 'coefficient is not finite in double precision')
    if value != 0 and converted == 0:
        fail(path, 'nonzero coefficient underflows double precision')
    return converted


def validate_route(i, j, records, incidence, path):
    '''Check supplied routing topology without selecting or replacing a route.

    Nonzero masks must describe a directed OD walk using their marked leg
    occurrences. Repeated visits and cycles are permitted. No temporal,
    shortest-path, first-visit, or contiguous-segment policy is imposed.
    An all-zero mask represents an unserved OD-service combination.
    '''
    balance, adjacency = {}, {}
    for record in records:
        if incidence[record['id']] == 0:
            continue
        u, v = record['arc']
        balance[u] = balance.get(u, 0) + 1
        balance[v] = balance.get(v, 0) - 1
        adjacency.setdefault(u, set()).add(v)
        adjacency.setdefault(v, set()).add(u)
    if not adjacency:
        return
    for node in set(balance) | {i, j}:
        expected = int(node == i) - int(node == j)
        if balance.get(node, 0) != expected:
            fail(path, 'marked leg occurrences do not have unit OD flow balance')
    visited, pending = set(), [i]
    while pending:
        node = pending.pop()
        if node in visited:
            continue
        visited.add(node)
        pending.extend(adjacency.get(node, set()) - visited)
    if visited != set(adjacency):
        fail(path, 'marked leg occurrences contain a disconnected route component')


def validate_encoding(input_data):
    required_fields(input_data, ('metadata', 'sets', 'data', 'derived'), 'input')
    metadata = input_data['metadata']
    required_fields(metadata, ('instance_id', 'size', 'scale', 'seed', 'generator'),
                    'metadata')
    if not isinstance(metadata['instance_id'], str):
        fail('metadata.instance_id', 'expected a string')
    if not isinstance(metadata['size'], str) or metadata['size'] not in (
            'small', 'medium', 'large'):
        fail('metadata.size', 'expected small, medium, or large')
    integer(metadata['scale'], 'metadata.scale', 1)
    integer(metadata['seed'], 'metadata.seed')
    if not isinstance(metadata['generator'], str):
        fail('metadata.generator', 'expected a string')

    sets, data, derived = input_data['sets'], input_data['data'], input_data['derived']
    required_fields(sets, ('N', 'A', 'S', 'K', 'H', 'L'), 'sets')
    required_fields(data, REQUIRED_DATA, 'data')
    required_fields(derived, ('W', 'B', 'digit_indices'), 'derived')
    nodes = identifiers(sets['N'], 'sets.N')
    services = identifiers(sets['S'], 'sets.S')
    types = identifiers(sets['K'], 'sets.K')
    competitors = identifiers(sets['H'], 'sets.H')
    node_set = set(nodes)
    if not isinstance(sets['A'], list):
        fail('sets.A', 'expected an array of ordered pairs')
    arcs, seen_arcs, destinations = [], set(), {}
    for pos, pair in enumerate(sets['A']):
        path = f'sets.A[{pos}]'
        if (not isinstance(pair, list) or len(pair) != 2
                or any(not isinstance(endpoint, str) for endpoint in pair)):
            fail(path, 'expected a two-element string array')
        i, j = pair
        if i not in node_set or j not in node_set or i == j:
            fail(path, 'expected two distinct members of sets.N')
        arc = (i, j)
        if arc in seen_arcs:
            fail(path, f'duplicate arc {arc!r}')
        seen_arcs.add(arc)
        arcs.append(arc)
        destinations.setdefault(i, []).append(j)
    if len(arcs) != len(nodes) * (len(nodes) - 1):
        fail('sets.A', 'must contain every ordered distinct-terminal pair exactly once')

    exact_keys(sets['L'], services, 'sets.L')
    leg_ids, service_nodes = {}, {}
    for s in services:
        path = f'sets.L[{s!r}]'
        records = sets['L'][s]
        if not isinstance(records, list) or not records:
            fail(path, 'expected a nonempty ordered closed leg sequence')
        ids, seen_ids, leg_arcs, endpoints = [], set(), [], set()
        for pos, record in enumerate(records):
            record_path = f'{path}[{pos}]'
            required_fields(record, ('id', 'arc'), record_path)
            leg_id = record['id']
            if not isinstance(leg_id, str) or not leg_id:
                fail(record_path + '.id', 'expected a nonempty string')
            if leg_id in seen_ids:
                fail(record_path + '.id', 'leg-occurrence identifiers must be unique within a service')
            pair = record['arc']
            if (not isinstance(pair, list) or len(pair) != 2
                    or any(not isinstance(endpoint, str) for endpoint in pair)):
                fail(record_path + '.arc', 'expected a two-element string array')
            if tuple(pair) not in seen_arcs:
                fail(record_path + '.arc', 'leg must belong to sets.A')
            ids.append(leg_id)
            seen_ids.add(leg_id)
            leg_arcs.append(tuple(pair))
            endpoints.update(pair)
        for pos, arc in enumerate(leg_arcs):
            if arc[1] != leg_arcs[(pos + 1) % len(leg_arcs)][0]:
                fail(path, 'consecutive legs must connect and the sequence must close')
        leg_ids[s], service_nodes[s] = ids, endpoints

    indexed_tree(data['V'], (types,), nonnegative_integer, 'data.V')
    indexed_tree(data['Q'], (types,), number, 'data.Q')
    for name in ('T_max', 'beta_c', 'beta_f'):
        number(data[name], 'data.' + name)
    if data['beta_c'] == 0:
        fail('data.beta_c', 'objective (19) is undefined when beta_c is zero')
    for name in ('t_sail', 't_port', 'c_FIX'):
        indexed_tree(data[name], (services, types), number, 'data.' + name)
    indexed_tree(derived['W'], (services, types), number, 'derived.W')
    indexed_tree(derived['B'], (services, types), nonnegative_integer, 'derived.B')
    indexed_tree(derived['digit_indices'], (services, types), integer_array,
                 'derived.digit_indices')
    for name in ('bar_U_O', 'M_I', 'M_II'):
        od_tree(data[name], destinations, (), number, 'data.' + name)
    od_tree(data['D'], destinations, (), nonnegative_number, 'data.D')
    od_tree(data['c_VAR'], destinations, (services, types), number, 'data.c_VAR')
    for name in ('U_h', 'M_Ih', 'M_IIh'):
        od_tree(data[name], destinations, (competitors,), number, 'data.' + name)
    od_tree(data['phi'], destinations, (services,), binary, 'data.phi')

    def delta_services(value, path):
        exact_keys(value, services, path)
        for s in services:
            indexed_tree(value[s], (leg_ids[s],), binary, f'{path}[{s!r}]')

    od_tree(data['delta'], destinations, (), delta_services, 'data.delta')
    for i, j in arcs:
        for s in services:
            contains = i in service_nodes[s] and j in service_nodes[s]
            if data['phi'][i][j][s] != int(contains):
                fail(f'data.phi[{i!r}][{j!r}][{s!r}]',
                     'must equal the membership test for both OD endpoints')
            incidence = data['delta'][i][j][s]
            path = f'data.delta[{i!r}][{j!r}][{s!r}]'
            if not contains and any(incidence.values()):
                fail(path, 'all incidences must be zero when an OD endpoint is absent')
            validate_route(i, j, sets['L'][s], incidence, path)

    exact_w, total_digits = {}, 0
    for s in services:
        for k in types:
            suffix = f'[{s!r}][{k!r}]'
            denominator = Fraction(data['t_sail'][s][k]) + Fraction(data['t_port'][s][k])
            if denominator == 0:
                fail('derived.W' + suffix, 'cycle-time denominator is zero')
            ratio = Fraction(data['T_max']) / denominator
            expected_w = coefficient(ratio, 'derived.W' + suffix)
            supplied_w = float(derived['W'][s][k])
            # Only W serialization is compared with a floating tolerance.
            # The logarithm ceiling uses exact original decimal-token arithmetic.
            tolerance = 8 * max(math.ulp(expected_w), math.ulp(supplied_w))
            if abs(supplied_w - expected_w) > tolerance:
                fail('derived.W' + suffix,
                     f'must equal T_max/(t_sail+t_port) without rounding; expected {expected_w!r}')
            argument = ratio * data['V'][k] + 1
            if argument <= 0:
                fail('derived.B' + suffix, 'W*V+1 must be positive')
            expected_b = exact_ceil_log2(argument)
            if expected_b < 0:
                fail('derived.B' + suffix, 'the defining formula yields a negative digit count')
            if derived['B'][s][k] != expected_b:
                fail('derived.B' + suffix,
                     f'must equal ceil(log2(W*V+1)); expected {expected_b}')
            digits = derived['digit_indices'][s][k]
            if len(digits) != expected_b or any(b != pos for pos, b in enumerate(digits)):
                fail('derived.digit_indices' + suffix, 'must be exactly [0,...,B_sk-1]')
            exact_w[s, k] = ratio
            total_digits += expected_b

    na, ns, nk, nh = len(arcs), len(services), len(types), len(competitors)
    nl, nt = sum(len(leg_ids[s]) for s in services), total_digits
    variable_count = 2*ns*nk + na*ns*nk + (na+1)*nt + 4*na + 3*na*nh
    row_count = nk + 3*ns*nk + nl*nk + na*ns*nk + 3*na*nt + 5*na + 4*na*nh
    printed_count = nk + 4*ns*nk + nl*nk + 2*na*ns*nk + 8*na + 5*na*nh + nt + 4*na*nt
    return {
        'arcs': arcs, 'services': services, 'types': types,
        'competitors': competitors, 'leg_ids': leg_ids, 'W': exact_w,
        'counts': {
            'terminals': len(nodes), 'arcs': na, 'services': ns,
            'vehicle_types': nk, 'competitors': nh, 'leg_occurrences': nl,
            'total_digits': nt, 'variables': variable_count,
            'linear_constraints': row_count, 'printed_records': printed_count,
            'scale_Xi': variable_count + printed_count,
        },
    }


def build_model(model, gp, input_data, context):
    data, derived = input_data['data'], input_data['derived']
    arcs, services = context['arcs'], context['services']
    types, competitors = context['types'], context['competitors']
    legs = context['leg_ids']
    digits = derived['digit_indices']
    families = {name: {} for name in (
        'v', 'f', 'p', 'x', 'z', 'f_bits', 'a', 'lambda',
        'y_I', 'y_II', 'y_Ih', 'y_IIh',
    )}
    v, f, p = families['v'], families['f'], families['p']
    x, z, bits = families['x'], families['z'], families['f_bits']
    a, lam = families['a'], families['lambda']
    y_i, y_ii = families['y_I'], families['y_II']
    y_ih, y_iih = families['y_Ih'], families['y_IIh']
    objective = gp.LinExpr()
    multiplier = -Fraction(1) / Fraction(data['beta_c'])
    beta_f_exact = Fraction(data['beta_f'])

    # Ordinal model names avoid collisions and non-ASCII naming restrictions.
    # Returned variable families retain the original input identifiers.
    for si, s in enumerate(services):
        for ki, k in enumerate(types):
            v[s, k] = model.addVar(lb=0, vtype=gp.GRB.INTEGER, name=f'v[{si},{ki}]')
            f[s, k] = model.addVar(lb=0, vtype=gp.GRB.INTEGER, name=f'f[{si},{ki}]')
            objective.addTerms(coefficient(-Fraction(data['c_FIX'][s][k]), 'fixed-cost coefficient'), f[s, k])
            for b in digits[s][k]:
                bits[s, k, b] = model.addVar(vtype=gp.GRB.BINARY, name=f'fb[{si},{ki},{b}]')

    for oi, (i, j) in enumerate(arcs):
        p[i, j] = model.addVar(lb=0, vtype=gp.GRB.CONTINUOUS, name=f'p[{oi}]')
        lam[i, j] = model.addVar(lb=0, vtype=gp.GRB.CONTINUOUS, name=f'lambda[{oi}]')
        y_i[i, j] = model.addVar(vtype=gp.GRB.BINARY, name=f'yI[{oi}]')
        y_ii[i, j] = model.addVar(vtype=gp.GRB.BINARY, name=f'yII[{oi}]')
        objective.addTerms(coefficient(multiplier * Fraction(data['D'][i][j]), 'lambda objective coefficient'), lam[i, j])
        for hi, h in enumerate(competitors):
            z[i, j, h] = model.addVar(lb=0, vtype=gp.GRB.CONTINUOUS, name=f'z[{oi},{hi}]')
            y_ih[i, j, h] = model.addVar(vtype=gp.GRB.BINARY, name=f'yIh[{oi},{hi}]')
            y_iih[i, j, h] = model.addVar(vtype=gp.GRB.BINARY, name=f'yIIh[{oi},{hi}]')
            objective.addTerms(coefficient(multiplier * Fraction(data['U_h'][i][j][h]), 'competitor objective coefficient'), z[i, j, h])
        for si, s in enumerate(services):
            phi = data['phi'][i][j][s]
            for ki, k in enumerate(types):
                x[i, j, s, k] = model.addVar(lb=0, vtype=gp.GRB.CONTINUOUS, name=f'x[{oi},{si},{ki}]')
                cargo_coefficient = multiplier * Fraction(data['bar_U_O'][i][j]) - Fraction(data['c_VAR'][i][j][s][k])
                objective.addTerms(coefficient(cargo_coefficient, 'operator cargo objective coefficient'), x[i, j, s, k])
                for b in digits[s][k]:
                    key = (i, j, s, k, b)
                    a[key] = model.addVar(lb=0, vtype=gp.GRB.INTEGER, name=f'a[{oi},{si},{ki},{b}]')
                    product_coefficient = multiplier * beta_f_exact * phi * (1 << b)
                    objective.addTerms(coefficient(product_coefficient, 'product objective coefficient'), a[key])
    model.setObjective(objective, gp.GRB.MAXIMIZE)

    for ki, k in enumerate(types):
        model.addConstr(gp.quicksum(v[s, k] for s in services) <= coefficient(data['V'][k], 'data.V'),
                        name=f'c2[{ki}]')
    for si, s in enumerate(services):
        for ki, k in enumerate(types):
            model.addConstr(f[s, k] <= coefficient(context['W'][s, k], 'W') * v[s, k],
                            name=f'c3[{si},{ki}]')
            model.addConstr(f[s, k] == gp.quicksum(
                coefficient(1 << b, 'frequency digit weight') * bits[s, k, b] for b in digits[s][k]),
                name=f'c20[{si},{ki}]')
            model.addConstr(f[s, k] <= 35, name=f'c56[{si},{ki}]')
            for li, leg_id in enumerate(legs[s]):
                model.addConstr(gp.quicksum(
                    x[i, j, s, k] for i, j in arcs if data['delta'][i][j][s][leg_id]
                ) <= coefficient(data['Q'][k], 'data.Q') * f[s, k],
                    name=f'c4[{si},{ki},{li}]')

    beta_c = coefficient(data['beta_c'], 'data.beta_c')
    beta_f = coefficient(data['beta_f'], 'data.beta_f')
    for oi, (i, j) in enumerate(arcs):
        demand = coefficient(data['D'][i][j], 'data.D')
        operator_cargo = gp.quicksum(x[i, j, s, k] for s in services for k in types)
        model.addConstr(operator_cargo + gp.quicksum(z[i, j, h] for h in competitors) == demand,
                        name=f'c9[{oi}]')
        utility = gp.LinExpr(coefficient(data['bar_U_O'][i][j], 'data.bar_U_O'))
        utility.addTerms(beta_c, p[i, j])
        for si, s in enumerate(services):
            applicable_demand = coefficient(
                Fraction(data['D'][i][j]) * sum(data['delta'][i][j][s].values()),
                'service applicability right-hand side')
            for ki, k in enumerate(types):
                if data['phi'][i][j][s]:
                    utility.addTerms(beta_f, f[s, k])
                cargo = x[i, j, s, k]
                model.addConstr(cargo <= applicable_demand, name=f'c5[{oi},{si},{ki}]')
                for b in digits[s][k]:
                    auxiliary, digit = a[i, j, s, k, b], bits[s, k, b]
                    model.addConstr(auxiliary <= demand * digit, name=f'c21[{oi},{si},{ki},{b}]')
                    model.addConstr(auxiliary <= cargo, name=f'c22[{oi},{si},{ki},{b}]')
                    model.addConstr(auxiliary >= cargo - demand * (1 - digit),
                                    name=f'c23[{oi},{si},{ki},{b}]')
        model.addConstr(lam[i, j] <= -utility, name=f'c24[{oi}]')
        model.addConstr(-utility - lam[i, j] <= coefficient(data['M_I'][i][j], 'data.M_I') * y_i[i, j],
                        name=f'c25[{oi}]')
        model.addConstr(operator_cargo <= coefficient(data['M_II'][i][j], 'data.M_II') * y_ii[i, j],
                        name=f'c26[{oi}]')
        model.addConstr(y_i[i, j] + y_ii[i, j] <= 1, name=f'c27[{oi}]')
        for hi, h in enumerate(competitors):
            u_h = coefficient(data['U_h'][i][j][h], 'data.U_h')
            model.addConstr(lam[i, j] <= -u_h, name=f'c28[{oi},{hi}]')
            model.addConstr(-u_h - lam[i, j] <= coefficient(data['M_Ih'][i][j][h], 'data.M_Ih') * y_ih[i, j, h],
                            name=f'c29[{oi},{hi}]')
            model.addConstr(z[i, j, h] <= coefficient(data['M_IIh'][i][j][h], 'data.M_IIh') * y_iih[i, j, h],
                            name=f'c30[{oi},{hi}]')
            model.addConstr(y_ih[i, j, h] + y_iih[i, j, h] <= 1, name=f'c31[{oi},{hi}]')

    model.update()
    expected = context['counts']
    if model.NumVars != expected['variables'] or model.NumConstrs != expected['linear_constraints']:
        raise RuntimeError('Constructed model counts disagree with complete formulation counts')
    return families


def coefficient_statistics(model, gp):
    stats = {name: {'nonzero_count': 0, 'min_abs_nonzero': None, 'max_abs': 0.0}
             for name in ('matrix', 'objective', 'rhs', 'finite_bounds')}

    def record(name, value):
        magnitude = abs(float(value))
        if magnitude == 0:
            return
        item = stats[name]
        item['nonzero_count'] += 1
        item['max_abs'] = max(item['max_abs'], magnitude)
        if item['min_abs_nonzero'] is None or magnitude < item['min_abs_nonzero']:
            item['min_abs_nonzero'] = magnitude

    for constr in model.getConstrs():
        row = model.getRow(constr)
        for position in range(row.size()):
            record('matrix', row.getCoeff(position))
        record('rhs', constr.RHS)
    for var in model.getVars():
        record('objective', var.Obj)
        for bound in (var.LB, var.UB):
            if abs(bound) < gp.GRB.INFINITY:
                record('finite_bounds', bound)
    return stats


def timed_gurobi_call(model, metadata, kind, limit):
    model.Params.TimeLimit = limit
    entry = {'kind': kind, 'allocated_time_seconds': limit}
    started = time.perf_counter()
    try:
        if kind == 'iis':
            model.computeIIS()
        else:
            model.optimize()
    except Exception as exc:
        entry['error'] = f'{type(exc).__name__}: {exc}'
        raise
    finally:
        elapsed = time.perf_counter() - started
        metadata['consumed_solver_time_seconds'] += elapsed
        entry['consumed_time_seconds'] = elapsed
        entry['raw_status'] = int(model.Status)
        entry['status'] = status_name(entry['raw_status'])
        metadata['solver_calls'].append(entry)
        if kind == 'inf_or_unbd_recheck':
            metadata['status_rechecks'].append(dict(entry))


def optimize_with_budget(model, gp, metadata, requested):
    metadata['optimization_attempted'] = True
    # The first optimization receives the entire CLI budget.
    timed_gurobi_call(model, metadata, 'optimize', requested)
    if model.Status == gp.GRB.INF_OR_UNBD and model.SolCount == 0:
        remaining = requested - metadata['consumed_solver_time_seconds']
        if remaining > 0:
            model.Params.DualReductions = 0
            try:
                timed_gurobi_call(model, metadata, 'inf_or_unbd_recheck', remaining)
            except Exception as exc:
                metadata['recheck_error'] = f'{type(exc).__name__}: {exc}'
        else:
            metadata['status_recheck_skipped'] = 'No Gurobi budget remains'
    if model.Status == gp.GRB.INFEASIBLE:
        remaining = requested - metadata['consumed_solver_time_seconds']
        if remaining > 0:
            try:
                timed_gurobi_call(model, metadata, 'iis', remaining)
                metadata['iis'] = {
                    'minimal': bool(model.IISMinimal),
                    'constraints': [c.ConstrName for c in model.getConstrs() if c.IISConstr],
                    'lower_bounds': [v.VarName for v in model.getVars() if v.IISLB],
                    'upper_bounds': [v.VarName for v in model.getVars() if v.IISUB],
                }
            except Exception as exc:
                metadata['iis_error'] = f'{type(exc).__name__}: {exc}'
        else:
            metadata['iis_skipped'] = 'No Gurobi budget remains'


def finite_or_none(value):
    value = float(value)
    return value if math.isfinite(value) else None


def extract_variables(families):
    output = {}
    for name, indexed_variables in families.items():
        root = {}
        for indices, var in indexed_variables.items():
            node = root
            for index in indices[:-1]:
                node = node.setdefault(str(index), {})
            value = float(var.X)
            if not math.isfinite(value):
                raise RuntimeError(f'Nonfinite incumbent value for {var.VarName}')
            node[str(indices[-1])] = value
        output[name] = root
    return output


def collect_result(model, gp, families, result):
    metadata = result['solver_metadata']
    raw_status = int(model.Status)
    metadata['raw_status'] = raw_status
    if not metadata['optimization_attempted']:
        if metadata['model_constructed'] and result['error'] is None:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
        return
    result['status'] = status_name(raw_status)
    result['runtime_seconds'] = metadata['consumed_solver_time_seconds']
    metadata['solution_count'] = int(model.SolCount)
    metadata['has_incumbent'] = model.SolCount > 0
    if model.SolCount > 0:
        result['objective_value'] = finite_or_none(model.ObjVal)
        result['variables'] = extract_variables(families)
        if model.IsMIP:
            result['mip_gap'] = finite_or_none(model.MIPGap)
        quality = {}
        for name in ('MaxVio', 'ConstrVio', 'BoundVio', 'IntVio'):
            try:
                quality[name] = finite_or_none(model.getAttr(name))
            except (gp.GurobiError, AttributeError):
                pass
        metadata['solution_quality'] = quality
    else:
        result['objective_value'] = None
        result['variables'] = {}
        result['mip_gap'] = None
    for name in ('ObjBound', 'NodeCount', 'IterCount'):
        try:
            metadata[name] = finite_or_none(model.getAttr(name))
        except (gp.GurobiError, AttributeError):
            pass


def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InstanceValidationError(f'duplicate JSON object key {key!r}')
        result[key] = value
    return result


def reject_nonfinite_constant(token):
    raise InstanceValidationError(f'invalid nonfinite JSON numeric token {token!r}')


def freight_values(data):
    import random
    import numpy as np
    n=data['terminals'];s=n-1
    if n<3 or sorted(data['service_chain'])!=list(range(n)) or data['fleet']!=8 or not 24<=data['capacity']<=31:raise ValueError('invalid transport network')
    if data['competitors']!=3 or not (-150<=data['beta_cost_cents']<=-75 and 2<=data['beta_frequency_cents']<=9):raise ValueError('invalid utility scale')
    if len(data['fixed_cost_cents'])!=s or not all(200<=x<=800 for x in data['fixed_cost_cents']):raise ValueError('invalid service costs')
    if data['OD_data']!={'encoding':'seeded_positive_OD_parameters_v1','seed':data['metadata']['seed']}:raise ValueError('invalid OD parameters')
    N=n*(n-1);rng=random.Random('OD_parameters/'+str(data['metadata']['seed']))
    D=np.array(rng.sample(range(90,90+max(91,N)),N));bar=np.array([-rng.randint(100,200) for _ in range(N)])
    comp=np.array([[-x for x in rng.sample(range(550,951),3)] for _ in range(N)])
    # Independently seeded bytes avoid allocating a Python dictionary for all OD-service pairs.
    import hashlib
    costs=10+np.frombuffer(hashlib.shake_256(('lane_costs/'+str(data['metadata']['seed'])).encode()).digest(N*s),dtype=np.uint8).reshape(N,s)%91
    directions=np.array([(u*(n-1)+v-int(v>u),v*(n-1)+u-int(u>v)) for u,v in zip(data['service_chain'],data['service_chain'][1:])],dtype=np.int32)
    digits=np.array([5 if j%2==0 else 6 for j in range(s)],dtype=np.int32)
    return D,bar,comp,costs,directions,digits


def loop_parameters(data):
    import hashlib,numpy as np
    n=data['terminals'];seed=data['metadata']['seed']
    if n<3 or data['vessel_cycle']!='0,1,...,n-1,0' or data['fleet']!=8 or data['beta_cost_cents']!=-100 or data['competitors']!=3:raise ValueError('invalid round service')
    def field(key,a,b):
        raw=hashlib.shake_256(('freight-loop/'+str(seed)+'/'+key).encode()).digest(n*(n-1))
        return a+np.frombuffer(raw,dtype=np.uint8).astype(np.int16).reshape(n,n-1)%(b-a+1)
    demand=field('demand',1,5);bar=-field('operator-utility',100,200)
    best=-field('best-competing-utility',550,750);cost=field('lane-cost',10,90)
    # Other competitive offers are strictly below the best one.
    # Their finite costs are recovered from the two published gaps in each OD.
    if data['other_competitor_gaps_cents']!=[42,126]:raise ValueError('missing competitor utilities')
    return demand,bar,best,cost

def loop_capacity(cargo):
    import numpy as np
    n,width=cargo.shape
    leg_ids=(np.arange(n,dtype=np.int32)[:,None]+np.arange(1,n,dtype=np.int32)[None,:])
    out=cargo.sum(axis=1,dtype=np.int64)
    arrivals=np.bincount((leg_ids%n).ravel(),weights=cargo.ravel(),minlength=n)
    before_first=cargo[leg_ids>=n].sum(dtype=np.int64)
    return before_first+np.cumsum(out-arrivals)

def make_loop_market(identifier,seed,n=None):
    n=n or 1001+int(identifier[-2:])-1;N=n*(n-1)
    data=dict(metadata=dict(instance_id=identifier,size='large',seed=seed,generator='code',
                            layout='single_circular_vessel_service',scale=19*N+7,size_axis='full source decision columns'),
              terminals=n,vessel_cycle='0,1,...,n-1,0',fleet=8,beta_cost_cents=-100,
              beta_frequency_cents=3+seed%6,fixed_cost_cents=200+seed%401,competitors=3,
              other_competitor_gaps_cents=[42,126],OD_parameter_encoding='independent SHAKE256 fields in clockwise leg-count order')
    dem,*_=loop_parameters(data)
    peak=int(max(loop_capacity(dem)));data['capacity']=(peak+27)//28
    return data

def solve_loop_market(data,submitted=None):
    import base64,zlib,math,numpy as np
    n=data['terminals'];D,bar,other,cost=loop_parameters(data);q=data['capacity']
    gain=data['beta_frequency_cents'];overhead=data['fixed_cost_cents']
    if data['OD_parameter_encoding']!='independent SHAKE256 fields in clockwise leg-count order' or q<1 or gain<=0 or overhead<=0:
        raise ValueError('invalid OD law or economics')
    def encode(a):return base64.b64encode(zlib.compress(a.tobytes())).decode('ascii')
    def decode(v,dtype):
        if isinstance(v,list):a=np.asarray(v,dtype=np.float64)
        else:a=np.frombuffer(zlib.decompress(base64.b64decode(v,validate=True)),dtype=dtype)
        if a.size!=D.size or not np.isfinite(a).all():raise ValueError('missing or nonfinite OD decisions')
        return a.reshape(D.shape)
    if submitted is None:
        f=28;v=8;cargo=D;price=bar+gain*f-other
    else:
        policy=submitted['variables'];f=policy['weekly_sailings'];v=policy['allocated_vessels']
        if submitted.get('instance_id')!=data['metadata']['instance_id'] or type(f) is not int or type(v) is not int or not (0<=f<=35 and 0<=v<=8 and 2*f<=7*v):
            raise ValueError('invalid fleet or frequency')
        cargo=decode(policy['assigned_cargo'],'|u1');price=decode(policy['price_cents'],'<i2')
    if np.any(cargo<0) or np.any(cargo>D) or np.any(price<0) or (not f and np.any(cargo)) or (f and np.any(cargo!=np.rint(cargo))) or np.max(loop_capacity(cargo))>q*f+1e-8:
        raise ValueError('shipment, original integer frequency-product or shared onboard capacity')
    operator=bar+gain*f-price
    if np.any((cargo>0)&(operator<other-1e-8)) or np.any((cargo<D)&(operator>other+1e-8)) or np.any(np.maximum(operator,other)>1e-8) or np.any(np.maximum(operator,other)-operator>2000+1e-8):
        raise ValueError('shipper utility-maximizing choice or original complementarity')
    value=(np.sum((price.astype(np.float64)-cost)*cargo)-f*overhead)/100
    # Even if all OD demand could be carried without vessel capacity bounds,
    # its feasible price on a served lane cannot exceed its indifference fare.
    # This bounds each frequency. All unit margins in this instance are positive.
    total_d=int(D.sum());base=int(np.sum((bar-other-cost).astype(np.int64)*D))
    if np.min(bar-other-cost)<0:raise ValueError('negative initial margin unsupported by this bound')
    upper=max((base+h*(gain*total_d-overhead))/100 for h in range(29))
    if submitted is None:
        if abs(value-upper)>1e-7:raise ArithmeticError('joint dispatch does not meet the every-frequency bound')
        return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=value,
                    variables=dict(weekly_sailings=f,allocated_vessels=v,price_cents=encode(price.astype('<i2')),assigned_cargo=encode(cargo.astype('u1'))),
                    solver_metadata=dict(objective_upper_bound=upper,variables=19*D.size+7,constraints=33*D.size+n+4))
    if 'objective_value' in submitted and (not math.isfinite(float(submitted['objective_value'])) or abs(float(submitted['objective_value'])-value)>1e-6):raise ValueError('incorrect aggregate profit')
    if submitted.get('status')=='OPTIMAL' and abs(value-upper)>1e-6:raise ValueError('suboptimal circular service plan')
    return dict(passed=True,objective=value,upper_bound=upper,origin_destination_markets=D.size)


def solve_freight(data,limit,validate_only=False):
    if data.get('metadata',{}).get('layout')=='single_circular_vessel_service':return solve_loop_market(data)
    import time,zlib,base64,math
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_array
    from gurobipy import GRB
    start=time.monotonic();D,bar,C,cost,dirs,nb=freight_values(data)
    A,S=cost.shape;H=3;K=int(nb.sum());Q=data['capacity'];bc=data['beta_cost_cents'];bf=data['beta_frequency_cents'];best=C.max(axis=1);mult=-100/bc
    # For a fixed frequency, each direction has just one applicable service.
    # Competition bounds its price, and attainable cargo is min(D,Q*f).
    # The eight-vehicle fleet is the coupling resource across service decisions.
    dp=np.zeros(9);choices=[]
    for s,od in enumerate(dirs):
        take=np.zeros(9,dtype=int);new=np.copy(dp)
        for f in range(1,min(35,28 if s%2==0 else 56)+1):
            used=(2*f+6)//7 if s%2==0 else (f+6)//7
            gain=float(np.dot(np.maximum(0.,(bar[od]+bf*f-best[od])/(-bc)-cost[od,s]/100.),np.minimum(D[od],Q*f)))-data['fixed_cost_cents'][s]*f/100.
            for w in range(used,9):
                if gain+dp[w-used]>new[w]:new[w]=gain+dp[w-used];take[w]=f
        dp=new;choices.append(take)
    fs=np.zeros(S,dtype=int);vs=np.zeros(S,dtype=int);available=8
    for s in reversed(range(S)):
        fs[s]=choices[s][available];vs[s]=(2*fs[s]+6)//7 if s%2==0 else (fs[s]+6)//7;available-=vs[s]
    pos=0;primal=[];objective=[];types=[]
    def group(a,coeff=0,vt=b'C'):
        nonlocal pos
        a=np.asarray(a);shape=a.shape;idx=np.arange(pos,pos+a.size,dtype=np.int32).reshape(shape);pos+=a.size
        primal.append(a.ravel());objective.append(np.broadcast_to(coeff,shape).ravel());types.append(np.full(a.size,vt,dtype='S1'));return idx
    digit_s=np.repeat(np.arange(S),nb);bit=np.concatenate([np.arange(k) for k in nb]);wt=(1<<bit)
    v=group(vs,vt=b'I');f=group(fs,-np.array(data['fixed_cost_cents'])/100.,b'I');bits=group((fs[digit_s]>>bit)&1,vt=b'B')
    si=np.full(A,-1,dtype=np.int32);si[dirs.ravel()]=np.repeat(np.arange(S),2);active=si>=0;ai=np.arange(A);safe_si=np.maximum(si,0)
    price=(best-bar-bf*np.where(active,fs[safe_si],0))/bc
    flows=np.zeros((A,S));flows[ai[active],si[active]]=np.where(price[active]>=cost[ai[active],si[active]]/100.,np.minimum(D[active],Q*fs[si[active]]),0.)
    total=flows.sum(axis=1);comp=np.zeros((A,H));comp[ai,C.argmax(axis=1)]=D-total
    p=group(price);lam=group(-best/100.,mult*D);yi=group(np.zeros(A),vt=b'B');yii=group(total>0,vt=b'B')
    z=group(comp,mult*C/100.);yh=group(C<best[:,None],vt=b'B');yhh=group(comp>0,vt=b'B')
    x=group(flows,mult*bar[:,None]/100.-cost/100.);flag=si[:,None]==digit_s
    aux=group(flows[:,digit_s]*((fs[digit_s]>>bit)&1),mult*bf/100.*flag*wt,b'I')
    rows=[];cols=[];coeff=[];right=[];sign=[];rc=0
    def block(shape,rhs,sense):
        nonlocal rc
        row=np.arange(rc,rc+int(np.prod(shape)),dtype=np.int32).reshape(shape);rc+=row.size
        right.append(np.broadcast_to(rhs,shape).ravel());sign.append(np.full(row.size,sense,dtype='S1'));return row
    def terms(r,c,val=1.):
        rr,cc=np.broadcast_arrays(r,c);rows.append(rr.ravel());cols.append(cc.ravel());coeff.append(np.broadcast_to(val,rr.shape).ravel())
    terms(block((1,),8,b'<'),v)
    r=block((S,),0,b'<');terms(r,f);terms(r,v,-np.where(np.arange(S)%2,7.,3.5))
    r=block((S,),0,b'=');terms(r,f);terms(r[digit_s],bits,-wt)
    terms(block((S,),35,b'<'),f)
    r=block((S,2),0,b'<');terms(r,x[dirs,np.arange(S)[:,None]]);terms(r,f[:,None],-Q)
    r=block((A,),D,b'=');terms(r[:,None],x);terms(r[:,None],z)
    terms(block((A,S),(np.arange(S)==si[:,None])*D[:,None],b'<'),x)
    r=block((A,K),0,b'<');terms(r,aux);terms(r,bits[None,:],-D[:,None])
    r=block((A,K),0,b'<');terms(r,aux);terms(r,x[:,digit_s],-1.)
    r=block((A,K),-D[:,None],b'>');terms(r,aux);terms(r,x[:,digit_s],-1.);terms(r,bits[None,:],-D[:,None])
    # All original big-Ms are positive valid parameters for this data family.
    r=block((A,),-bar/100.,b'<');terms(r,lam);terms(r,p,bc/100.);terms(r[active],f[si[active]],bf/100.)
    r=block((A,),-bar/100.,b'>');terms(r,lam);terms(r,p,bc/100.);terms(r[active],f[si[active]],bf/100.);terms(r,yi,20.)
    r=block((A,),0,b'<');terms(r[:,None],x);terms(r,yii,-D)
    r=block((A,),1,b'<');terms(r,yi);terms(r,yii)
    terms(block((A,H),-C/100.,b'<'),lam[:,None]);r=block((A,H),-C/100.,b'>');terms(r,lam[:,None]);terms(r,yh,-C/100.+1.)
    r=block((A,H),0,b'<');terms(r,z);terms(r,yhh,-D[:,None]);r=block((A,H),1,b'<');terms(r,yh);terms(r,yhh)
    mat=coo_array((np.concatenate(coeff),(np.concatenate(rows),np.concatenate(cols))),shape=(rc,pos)).tocsc()
    del rows,cols,coeff
    warm=np.concatenate(primal);obj=np.concatenate(objective);vt=np.concatenate(types);rhs=np.concatenate(right);sense=np.concatenate(sign)
    del primal,objective,types,right,sign
    if abs(np.dot(obj,warm)-dp[8])>1e-5:raise ValueError('independent fleet optimum and full model objective differ')
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=pos,numconstrs=rc,modelsense=GRB.MAXIMIZE,obj=obj,vtype=vt,rhs=rhs,sense=sense,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,vt,rhs,sense,obj
            stats={'variables':model.NumVars,'constraints':model.NumConstrs,'integer_variables':model.NumIntVars,'nonzeros':model.NumNZs}
            if validate_only:return {'status':'VALIDATED','solver_metadata':stats}
            model.setAttr('Start',warm);del warm
            model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-start));model.Params.BestObjStop=float(dp[8])-1e-7;model.optimize()
            if not model.SolCount:raise ValueError('No freight incumbent')
            if abs(model.ObjVal-dp[8])>1e-5:raise ValueError('Freight incumbent differs from fleet-allocation bound')
            native=np.array(model.getAttr('X'),dtype='<f8');stats.update(raw_status=model.Status,upper_bound_dp=float(dp[8]))
            return {'instance_id':data['metadata']['instance_id'],'status':'OPTIMAL','objective_value':model.ObjVal,'variables':{'encoding':'freight_source_families_little_endian_binary64','families':['v','f','f_bits','p','lambda','y_I','y_II','z','y_Ih','y_IIh','x','a'],'values':base64.b64encode(zlib.compress(native.tobytes())).decode()},'runtime_seconds':model.Runtime,'solver_metadata':stats,'mip_gap':None,'error':None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact=json.load(fp)
    if compact.get('metadata',{}).get('layout') in ('shared_freight_chain','single_circular_vessel_service'):
        res=solve_freight(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(res,fp,separators=(',',':'))
        return 0
    result = {
        'instance_id': None, 'status': 'ERROR', 'objective_value': None,
        'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
        'solver_metadata': {
            'raw_status': None, 'solver': 'gurobipy',
            'requested_solver_time_seconds': None,
            'consumed_solver_time_seconds': 0.0,
            'solver_calls': [], 'status_rechecks': [],
            'validate_only': args.validate_only,
            'model_constructed': False, 'optimization_attempted': False,
            'input_encoding_checks_passed': False,
            'canonical_definition_blocker': None,
        },
        'error': None,
    }
    metadata = result['solver_metadata']
    model, gp, families = None, None, {}
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            input_data = json.load(
                stream, object_pairs_hook=reject_duplicate_keys,
                parse_float=Decimal, parse_constant=reject_nonfinite_constant,
            )
        required_fields(input_data, ('metadata',), 'input')
        required_fields(input_data['metadata'], ('instance_id',), 'metadata')
        instance_id = input_data["metadata"]["instance_id"]
        if not isinstance(instance_id, str):
            fail('metadata.instance_id', 'expected a string')
        result['instance_id'] = instance_id
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            fail('--time-limit', 'must be a finite positive number of seconds')
        metadata['requested_solver_time_seconds'] = args.time_limit
        context = validate_encoding(input_data)
        metadata['input_encoding_checks_passed'] = True
        metadata['expected_counts'] = context['counts']
        metadata['formulation'] = 'Literal deterministic MILP (19)-(35), inherited rows, and cap (56)'
        metadata['source_interpretations'] = {
            'natural_numbers': 'Nonnegative integers, using supplied Table 4 zero-frequency evidence and the shared domain symbol',
            'digit_scope': 'Each service-type expansion uses exactly its validated derived.digit_indices[s][k]',
            'competitor_indicators': 'Binary for every OD-competitor pair, as declared in the supplied source evidence',
        }
        metadata['derived_arithmetic'] = {
            'digit_count': 'Exact rational arithmetic on original JSON decimal tokens and the primitive time ratio',
            'W_serialization_tolerance_ulps': 8,
            'model_W': 'Primitive time ratio converted once to double precision without integer rounding',
        }
        import gurobipy as gp
        metadata['gurobi_version'] = list(gp.gurobi.version())
        model = gp.Model('deterministic_CD_SNDP')
        model.Params.OutputFlag = 0
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.MemLimit = gp.GRB.INFINITY
        model.Params.SoftMemLimit = gp.GRB.INFINITY
        model.Params.TimeLimit = args.time_limit
        metadata['initial_parameters'] = {
            'TimeLimit': args.time_limit, 'Threads': 2,
            'NodefileStart': 0.5, 'MemLimit': 'unlimited',
            'SoftMemLimit': 'unlimited', 'OutputFlag': 0,
        }
        families = build_model(model, gp, input_data, context)
        metadata['model_constructed'] = True
        metadata['model_counts'] = {
            'variables': int(model.NumVars),
            'linear_constraints': int(model.NumConstrs),
            'linear_nonzeros': int(model.DNumNZs),
            'integer_variables': int(model.NumIntVars),
            'binary_variables': int(model.NumBinVars),
        }
        metadata['coefficient_statistics'] = coefficient_statistics(model, gp)
        metadata['variable_encoding'] = {
            'v': '[s][k]', 'f': '[s][k]', 'p': '[i][j]',
            'x': '[i][j][s][k]', 'z': '[i][j][h]',
            'f_bits': '[s][k][decimal digit index]',
            'a': '[i][j][s][k][decimal digit index]',
            'lambda': '[i][j]', 'y_I': '[i][j]', 'y_II': '[i][j]',
            'y_Ih': '[i][j][h]', 'y_IIh': '[i][j][h]',
        }
        metadata['model_name_indices'] = {
            'OD': [list(arc) for arc in context['arcs']],
            'service': list(context['services']),
            'vehicle_type': list(context['types']),
            'competitor': list(context['competitors']),
            'leg_occurrences_by_service': context['leg_ids'],
        }
        if not args.validate_only:
            optimize_with_budget(model, gp, metadata, args.time_limit)
    except Exception as exc:
        result['error'] = f'{type(exc).__name__}: {exc}'
    finally:
        if model is not None:
            try:
                collect_result(model, gp, families, result)
            except Exception as exc:
                message = f'{type(exc).__name__}: {exc}'
                metadata['result_extraction_error'] = message
                if result['error'] is None:
                    result['error'] = message
                try:
                    metadata['raw_status'] = int(model.Status)
                    if metadata['optimization_attempted']:
                        result['status'] = status_name(metadata['raw_status'])
                except Exception:
                    pass
            if metadata['optimization_attempted']:
                result['runtime_seconds'] = metadata['consumed_solver_time_seconds']
            try:
                model.dispose()
            except Exception as exc:
                metadata['disposal_error'] = f'{type(exc).__name__}: {exc}'

    with open(args.output, 'w', encoding='utf-8') as stream:
        json.dump(result, stream, ensure_ascii=True, allow_nan=False, indent=2)
        stream.write('\n')
    return 2 if result['error'] is not None else 0


if __name__ == '__main__':
    sys.exit(main())
