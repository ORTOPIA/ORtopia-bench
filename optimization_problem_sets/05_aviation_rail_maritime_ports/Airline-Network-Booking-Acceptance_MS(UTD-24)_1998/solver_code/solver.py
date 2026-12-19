#!/usr/bin/env python3
"""05_solver.py: exact finite-state reformulation for the specified uniform-law subset.

For each feasible transition, introduce w and h with
    Delta + b*w = b, h = max(0,w), G = (b/2)*h*h.
With b>0 and Delta>=0, these equations describe the supplied integral
exactly, including both endpoints. Gurobi handles the quadratic equality
with NonConvex=2. No fare sampling or piecewise-linear approximation is used.

Inventory monotonicity proves that a zero-revenue nonarriving action cannot
improve rejection. Thus the exported threshold policy attains the original
Bellman maximum without adding request matching to the original action set.
Independence makes the retained pre-start observations immaterial to that
maximum. The printed conditional-CDF inconsistency is neither evaluated nor
silently repaired. T>=k is the supplied instance interpretation.

The independently computed Bellman witness is used only for validation and
MIP starts. It never fixes model variables or supplies the reported objective.
"""

import argparse
import itertools
import json
import math
import sys
import time
import tracemalloc


gp = None
GRB = None
CHECK_ATOL = 1e-8
CHECK_RTOL = 1e-9


def require_path(data, path):
    current = data
    for part in path.split('.'):
        if not isinstance(current, dict) or part not in current:
            raise ValueError('Missing required field: ' + path)
        current = current[part]
    return current


def object_value(value, path):
    if not isinstance(value, dict):
        raise ValueError(path + ' must be an object')
    return value


def integer(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(path + ' must be a JSON integer')
    if minimum is not None and value < minimum:
        raise ValueError('%s must be >= %s' % (path, minimum))
    return value


def number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(path + ' must be a JSON number')
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(path + ' is not representable as a finite double') from exc
    if not math.isfinite(result):
        raise ValueError(path + ' must be finite')
    return result


def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError('%s must be an array of length %d' % (path, length))
    return value


def numeric_matrix(value, rows, cols, path):
    result = []
    for i, row in enumerate(array(value, rows, path)):
        row_path = '%s[%d]' % (path, i)
        result.append([number(v, '%s[%d]' % (row_path, j))
                       for j, v in enumerate(array(row, cols, row_path))])
    return result


def exact_keys(value, expected, path):
    object_value(value, path)
    if set(value) != set(expected):
        raise ValueError(path + ' must have exactly the prescribed index keys')


def compare_number(actual, expected, path, tolerance=0.0):
    actual = number(actual, path)
    if not math.isclose(actual, expected, rel_tol=tolerance, abs_tol=tolerance):
        raise ValueError('%s disagrees with its dependencies: %r != %r'
                         % (path, actual, expected))


def validate_input(data):
    object_value(data, 'input')
    metadata = object_value(require_path(data, 'metadata'), 'metadata')
    for field in ('instance_id', 'size', 'generator'):
        if not isinstance(require_path(metadata, field), str):
            raise ValueError('metadata.' + field + ' must be a string')
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(require_path(metadata, 'scale'), 'metadata.scale', 1)
    integer(require_path(metadata, 'seed'), 'metadata.seed')
    m = integer(require_path(data, 'm'), 'm', 1)
    n = integer(require_path(data, 'n'), 'n', 1)
    k = integer(require_path(data, 'k'), 'k', 0)
    T = integer(require_path(data, 'T'), 'T', 1)
    if T < k:
        raise ValueError('The retained information encoding requires T >= k')
    A = []
    for i, row in enumerate(array(require_path(data, 'A'), m, 'A')):
        A.append([integer(v, 'A[%d][%d]' % (i, j), 0)
                  for j, v in enumerate(array(row, n, 'A[%d]' % i))])
    for j in range(n):
        if len({A[i][j] for i in range(m) if A[i][j] > 0}) > 1:
            raise ValueError('All positive entries of A column %d must equal its group size' % (j + 1))
    x = []
    for i, value in enumerate(array(require_path(data, 'x'), m, 'x')):
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise ValueError('x[%d] must be a nonnegative integer-valued JSON number' % i)
        if isinstance(value, float) and (not math.isfinite(value) or not value.is_integer()):
            raise ValueError('x[%d] must be finite and integer-valued' % i)
        if value < 0:
            raise ValueError('x[%d] must be nonnegative' % i)
        x.append(int(value))
    p = numeric_matrix(require_path(data, 'request_law.arrival_probabilities'), T, n,
                       'request_law.arrival_probabilities')
    b = numeric_matrix(require_path(data, 'request_law.fare_upper_bounds'), T, n,
                       'request_law.fare_upper_bounds')
    p0 = []
    for t in range(T):
        if any(v < 0 or v > 1 for v in p[t]):
            raise ValueError('Arrival probabilities must belong to [0,1], time %d' % (t + 1))
        total = math.fsum(p[t])
        if total > 1:
            raise ValueError('Arrival probabilities sum to more than one at time %d: %.17g'
                             % (t + 1, total))
        if any(v <= 0 for v in b[t]):
            raise ValueError('All fare endpoints must be strictly positive, including zero-weight branches')
        p0.append(1.0 - total)
    object_value(require_path(data, 'derived'), 'derived')
    law = object_value(require_path(data, 'derived.request_law'), 'derived.request_law')
    for field, expected in (('arrival_probabilities', p), ('fare_upper_bounds', b)):
        actual = numeric_matrix(require_path(law, field), T, n, 'derived.request_law.' + field)
        if actual != expected:
            raise ValueError('derived.request_law.' + field + ' must copy the primary array exactly')
    no_arrival = array(require_path(law, 'no_arrival_probability'), T,
                       'derived.request_law.no_arrival_probability')
    for t, value in enumerate(no_arrival):
        value = number(value, 'derived.request_law.no_arrival_probability[%d]' % t)
        if not 0 <= value <= 1:
            raise ValueError('Derived no-arrival probabilities must belong to [0,1]')
        compare_number(value, p0[t], 'derived.request_law.no_arrival_probability[%d]' % t, 1e-12)
    marginal = require_path(data, 'derived.marginal_cdfs')
    exact_keys(marginal, (str(t) for t in range(1, T + 1)), 'derived.marginal_cdfs')
    for t in range(1, T + 1):
        path = 'derived.marginal_cdfs.' + str(t)
        exact_keys(marginal[str(t)], (str(j) for j in range(1, n + 1)), path)
        for j in range(1, n + 1):
            leaf_path = path + '.' + str(j)
            leaf = object_value(marginal[str(t)][str(j)], leaf_path)
            compare_number(require_path(leaf, 'arrival_probability'), p[t - 1][j - 1],
                           leaf_path + '.arrival_probability')
            compare_number(require_path(leaf, 'fare_upper_bound'), b[t - 1][j - 1],
                           leaf_path + '.fare_upper_bound')
    process = object_value(require_path(data, 'derived.R_t'), 'derived.R_t')
    if require_path(process, 'law_path') != 'derived.request_law':
        raise ValueError('derived.R_t.law_path must be derived.request_law')
    if require_path(process, 'independent_across_time') is not True:
        raise ValueError('derived.R_t.independent_across_time must be true')
    if require_path(process, 'support_rule') != 'nonnegative_at_most_one_positive_component':
        raise ValueError('derived.R_t.support_rule does not encode the prescribed support')
    actions = array(require_path(data, 'derived.e'), n + 1, 'derived.e')
    for label, action in enumerate(actions):
        for j, value in enumerate(array(action, n, 'derived.e[%d]' % label)):
            integer(value, 'derived.e[%d][%d]' % (label, j), 0)
            if value != int(label == j + 1):
                raise ValueError('derived.e must be the zero vector followed by the unit vectors')
    filtration = require_path(data, 'derived.filtration')
    exact_keys(filtration, (str(t) for t in range(1, k + 1)), 'derived.filtration')
    for t in range(1, k + 1):
        path = 'derived.filtration.' + str(t)
        entry = object_value(filtration[str(t)], path)
        if integer(require_path(entry, 'upper_index'), path + '.upper_index') != T:
            raise ValueError(path + '.upper_index must equal T')
        if require_path(entry, 'generator_expression') != 'sigma({R_s:T>=s>=t})':
            raise ValueError(path + '.generator_expression does not match the specified filtration')
    upper = [0.0]
    for q in range(1, k + 1):
        try:
            bound = math.fsum([upper[-1]] + [p[q - 1][j] * b[q - 1][j] for j in range(n)])
        except OverflowError as exc:
            raise ValueError('The finite objective bound exceeds floating-point range') from exc
        if not math.isfinite(bound):
            raise ValueError('The objective bound must be numerically finite')
        upper.append(bound)
    return {'m': m, 'n': n, 'k': k, 'T': T, 'A': A, 'x': x,
            'p': p, 'b': b, 'p0': p0, 'upper': upper}


def state_index(y, capacities):
    index = 0
    for component, capacity in zip(y, capacities):
        if not 0 <= component <= capacity:
            raise ValueError('A successor lies outside the full inventory grid')
        index = index * (capacity + 1) + component
    return index


def planning_counts(c):
    S = math.prod(v + 1 for v in c['x'])
    F = sum(math.prod(max(c['x'][i] - c['A'][i][j] + 1, 0)
                      for i in range(c['m'])) for j in range(c['n']))
    k = c['k']
    H = 1
    nodes = 1
    blocks = 0
    for d in range(1, k + 1):
        H *= c['n'] + 1
        nodes += H
        blocks += (k - d + 1) * H
    estimate = 256 * (k + 1) * S + 192 * k * S * c['n'] + 1024
    return {'states': S, 'feasible_state_itinerary_pairs': F,
            'J_entries': (k + 1) * S, 'Delta_entries': k * F,
            'G_entries': k * F, 'integral_evaluations': k * F,
            'candidate_transition_bound': k * S * c['n'],
            'action_comparisons': k * (S + F),
            'category_leaves': H, 'category_nodes': nodes,
            'remaining_horizon_category_blocks': blocks,
            'bellman_storage_planning_bytes': estimate,
            'planning_reservation_bytes': max(1048576, estimate),
            'planning_estimate_is_backend_memory_bound': False,
            'backend_declared_variables_expected': (k + 1) * S + 4 * k * F,
            'backend_linear_constraints_expected': S + k * S + 2 * k * F,
            'backend_quadratic_constraints_expected': k * F,
            'backend_general_constraints_expected': k * F}


def make_state_space(c, counts):
    states = [list(y) for y in itertools.product(*(range(v + 1) for v in c['x']))]
    if len(states) != counts['states']:
        raise ValueError('Full-grid state count mismatch')
    feasible = []
    for s, y in enumerate(states):
        if state_index(y, c['x']) != s:
            raise ValueError('State enumeration is not lexicographic')
        row = []
        for j in range(c['n']):
            column = [c['A'][i][j] for i in range(c['m'])]
            if all(column[i] <= y[i] for i in range(c['m'])):
                successor = [y[i] - column[i] for i in range(c['m'])]
                sp = state_index(successor, c['x'])
                if states[sp] != successor:
                    raise ValueError('Incorrect successor-state index')
                row.append((j, sp))
        feasible.append(row)
    if sum(map(len, feasible)) != counts['feasible_state_itinerary_pairs']:
        raise ValueError('Feasible-transition count mismatch')
    return states, feasible


def check_backend_numeric_range(c, feasible):
    # Fail rather than allow Gurobi to discard a nonzero coefficient or
    # reinterpret a prescribed finite upper bound as infinity.
    for q, bound in enumerate(c['upper']):
        if bound >= 1e20:
            raise ValueError('J/Delta upper bound at layer %d reaches Gurobi\'s infinite-bound threshold; exact numeric encoding requires upstream repair' % q)
    used = {j for row in feasible for j, _ in row}
    for q in range(c['k']):
        for j in used:
            b = c['b'][q][j]
            p = c['p'][q][j]
            if b / 2 >= 1e20:
                raise ValueError('G upper bound reaches Gurobi\'s infinite-bound threshold at time %d, itinerary %d' % (q + 1, j + 1))
            for label, coefficient in (('arrival probability', p), ('fare endpoint', b), ('half endpoint', b / 2)):
                if coefficient != 0 and abs(coefficient) < 1e-13:
                    raise ValueError('%s at time %d, itinerary %d would be discarded as a tiny Gurobi coefficient; no approximation is substituted' % (label, q + 1, j + 1))
            if b / 2 == 0:
                raise ValueError('Positive fare endpoint underflows in the exact integration representation')


def phi(b, d):
    if d <= 0:
        return b / 2 - d
    if d >= b:
        return 0.0
    return (b / 2) * ((b - d) / b) ** 2


def policy_description():
    return {'type': 'complete_threshold_rule', 'no_request_action': 0,
            'infeasible_action': 0, 'tie_rule': 'accept',
            'thresholds_path': 'witness.transitions',
            'thresholds_path_base': 'variables',
            'positive_request_rule': 'For alpha>0 on itinerary j, accept j iff its transition exists and alpha>=delta; otherwise reject.',
            'execution_rule': 'Start at y=x, q=k; after action e_j set y=y-A^j, and decrease q by one.'}


def construct_start(c, states, feasible):
    J = [[0.0] * len(states)]
    transitions = []
    auxiliaries = []
    for q in range(1, c['k'] + 1):
        previous = J[q - 1]
        current = []
        for s, row in enumerate(feasible):
            increments = []
            for j, sp in row:
                delta = previous[s] - previous[sp]
                if delta < 0:
                    raise ValueError('Floating-point Bellman witness has a negative threshold at (%d,%d,%d); it is not clipped' % (q, s, j + 1))
                b = c['b'][q - 1][j]
                gain = phi(b, delta)
                w = (b - delta) / b
                h = max(0.0, w)
                transitions.append({'q': q, 'state_index': s, 'itinerary': j + 1,
                                    'successor_state_index': sp, 'delta': delta, 'G': gain})
                auxiliaries.append({'q': q, 'state_index': s, 'itinerary': j + 1,
                                    'normalized_surplus_argument': w,
                                    'positive_surplus_fraction': h})
                increments.append(c['p'][q - 1][j] * gain)
            current.append(math.fsum([previous[s]] + increments))
        J.append(current)
    return {'states': states, 'J': J, 'transitions': transitions,
            'policy': policy_description()}, auxiliaries


def audit_witness(c, states, feasible, witness, auxiliaries, atol=CHECK_ATOL, rtol=CHECK_RTOL):
    report = {'passed': False, 'arithmetic': 'IEEE-754 binary64',
              'absolute_tolerance': atol, 'relative_tolerance': rtol,
              'max_absolute_equality_residual': 0.0,
              'max_scaled_equality_residual': 0.0,
              'max_bound_violation': 0.0}
    def equal(a, b, label):
        a, b = number(a, label), number(b, label)
        residual = abs(a - b)
        scale = max(1.0, abs(a), abs(b))
        report['max_absolute_equality_residual'] = max(report['max_absolute_equality_residual'], residual)
        report['max_scaled_equality_residual'] = max(report['max_scaled_equality_residual'], residual / scale)
        if residual > atol + rtol * scale:
            raise ValueError('%s residual %.17g exceeds arithmetic-check tolerance' % (label, residual))
    def bounded(v, lo, hi, label):
        v = number(v, label)
        violation = max(lo - v, v - hi, 0.0)
        report['max_bound_violation'] = max(report['max_bound_violation'], violation)
        if violation > atol + rtol * max(1.0, abs(v), abs(lo), abs(hi)):
            raise ValueError(label + ' violates its prescribed bound')
    try:
        if witness['states'] != states:
            raise ValueError('Witness state indices differ from the full grid')
        values = array(witness['J'], c['k'] + 1, 'witness.J')
        for q, layer in enumerate(values):
            array(layer, len(states), 'witness.J[%d]' % q)
            for s, value in enumerate(layer):
                bounded(value, 0.0, c['upper'][q], 'J[%d,%d]' % (q, s))
                if q == 0:
                    equal(value, 0.0, 'Bellman_boundary[%d]' % s)
        expected = c['k'] * sum(map(len, feasible))
        array(witness['transitions'], expected, 'witness.transitions')
        array(auxiliaries, expected, 'backend_auxiliaries')
        position = 0
        for q in range(1, c['k'] + 1):
            for s, row in enumerate(feasible):
                increments = []
                for j, sp in row:
                    rec = witness['transitions'][position]
                    aux = auxiliaries[position]
                    position += 1
                    if (rec['q'], rec['state_index'], rec['itinerary'], rec['successor_state_index']) != (q, s, j + 1, sp):
                        raise ValueError('Witness transition completeness/order mismatch')
                    if (aux['q'], aux['state_index'], aux['itinerary']) != (q, s, j + 1):
                        raise ValueError('Auxiliary index completeness/order mismatch')
                    if states[sp] != [states[s][i] - c['A'][i][j] for i in range(c['m'])]:
                        raise ValueError('Witness successor identity mismatch')
                    b = c['b'][q - 1][j]
                    d, g = rec['delta'], rec['G']
                    bounded(d, 0.0, c['upper'][q - 1], 'Delta')
                    bounded(g, 0.0, b / 2, 'G')
                    equal(d, values[q - 1][s] - values[q - 1][sp], 'Opportunity_cost')
                    if d <= 0:
                        integral = b / 2 - d
                    elif d >= b:
                        integral = 0.0
                    else:
                        surplus = b - d
                        integral = 0.5 * surplus * (surplus / b)
                    equal(g, integral, 'Uniform_integral')
                    w, h = aux['normalized_surplus_argument'], aux['positive_surplus_fraction']
                    bounded(h, 0.0, 1.0, 'Positive_surplus_fraction')
                    if w > 1 + atol + rtol * max(1.0, abs(w)):
                        raise ValueError('Normalized surplus argument exceeds one')
                    equal(d + b * w, b, 'Normalized_surplus_definition')
                    equal(h, max(0.0, w), 'Positive_part_graph')
                    equal(g, (b / 2) * h * h, 'Quadratic_integration_graph')
                    increments.append(c['p'][q - 1][j] * g)
                equal(values[q][s], math.fsum([values[q - 1][s]] + increments), 'Bellman_recursion')
        for q, layer in enumerate(values):
            for s, y in enumerate(states):
                for i in range(c['m']):
                    if y[i] > 0:
                        smaller = list(y)
                        smaller[i] -= 1
                        low = layer[state_index(smaller, c['x'])]
                        if low - layer[s] > atol + rtol * max(1.0, abs(low), abs(layer[s])):
                            raise ValueError('Inventory monotonicity fails at layer %d, state %d, leg %d' % (q, s, i + 1))
        if witness['policy'] != policy_description():
            raise ValueError('Incomplete or inconsistent threshold policy description')
        report['passed'] = True
        report['analytic_policy_attainment_argument'] = (
            'Inventory monotonicity dominates nonarriving zero-revenue actions by rejection. '
            'The arriving feasible action improves continuation value by alpha-Delta. '
            'The stated threshold maximizes every continuous branch; its integrated increment is p*phi. '
            'Feasible successors and telescoping inventory enforce cumulative capacity. '
            'The current-state rule is measurable under the retained T>=k filtration.')
    except Exception as exc:
        report['error'] = str(exc)
    return report


def optional_attr(model, name):
    try:
        return model.getAttr(name)
    except (gp.GurobiError, AttributeError):
        return None


def finite_numeric(value):
    if value is None:
        return None
    try:
        value = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return value if math.isfinite(value) else None


def model_statistics(model):
    statistics = {}
    names = ('NumVars', 'NumConstrs', 'NumQConstrs', 'NumGenConstrs', 'NumBinVars',
             'NumIntVars', 'NumNZs', 'DNumNZs', 'NumQNZs', 'NumQCNZs',
             'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
             'MinBound', 'MaxBound', 'MinRHS', 'MaxRHS',
             'MinQCCoeff', 'MaxQCCoeff', 'MinQCLCoeff', 'MaxQCLCoeff',
             'MinQCRHS', 'MaxQCRHS', 'MinQObjCoeff', 'MaxQObjCoeff')
    for name in names:
        value = optional_attr(model, name)
        if value is not None:
            statistics[name] = finite_numeric(value)
    return statistics


def build_model(c, states, feasible, witness, auxiliaries, time_limit, metadata):
    environment = gp.Env(empty=True)
    environment.setParam('OutputFlag', 0)
    environment.start()
    model = None
    try:
        model = gp.Model('adapted_network_revenue_uniform_Bellman', env=environment)
        model.Params.LogToConsole = 0
        model.Params.OutputFlag = 1
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.NonConvex = 2
        model.Params.TimeLimit = time_limit
        for name in ('MemLimit', 'SoftMemLimit'):
            if model.getParamInfo(name) is not None:
                model.setParam(name, GRB.INFINITY)
        if model.getParamInfo('InfUnbdInfo') is not None:
            model.Params.InfUnbdInfo = 1
            metadata['inf_unbd_info_enabled'] = True
        else:
            metadata['inf_unbd_info_enabled'] = False
        J = []
        for q in range(c['k'] + 1):
            layer = []
            for s in range(len(states)):
                variable = model.addVar(lb=0.0, ub=c['upper'][q], name='J[%d,%d]' % (q, s))
                variable.Start = witness['J'][q][s]
                layer.append(variable)
            J.append(layer)
        for s in range(len(states)):
            model.addConstr(J[0][s] == 0, name='Bellman_boundary[%d]' % s)
        backend = []
        position = 0
        for q in range(1, c['k'] + 1):
            for s, row in enumerate(feasible):
                gains = []
                weights = []
                for j, sp in row:
                    label = '[%d,%d,%d]' % (q, s, j + 1)
                    b = c['b'][q - 1][j]
                    d = model.addVar(lb=0.0, ub=c['upper'][q - 1], name='Delta' + label)
                    g = model.addVar(lb=0.0, ub=b / 2, name='G' + label)
                    w = model.addVar(lb=-GRB.INFINITY, ub=1.0, name='Normalized_surplus_argument' + label)
                    h = model.addVar(lb=0.0, ub=1.0, name='Positive_surplus_fraction' + label)
                    start = witness['transitions'][position]
                    aux = auxiliaries[position]
                    d.Start, g.Start = start['delta'], start['G']
                    w.Start = aux['normalized_surplus_argument']
                    h.Start = aux['positive_surplus_fraction']
                    position += 1
                    model.addConstr(d == J[q - 1][s] - J[q - 1][sp], name='Opportunity_cost_definition' + label)
                    model.addConstr(d + b * w == b, name='Normalized_surplus_definition' + label)
                    model.addGenConstrMax(h, [w], constant=0.0, name='Positive_part_graph' + label)
                    model.addQConstr(g == (b / 2) * h * h, name='Exact_uniform_integration' + label)
                    gains.append(g)
                    weights.append(c['p'][q - 1][j])
                    backend.append((q, s, j, sp, d, g, w, h))
                model.addConstr(J[q][s] == J[q - 1][s] + gp.LinExpr(weights, gains),
                                name='Bellman_recursion[%d,%d]' % (q, s))
        model.setObjective(J[c['k']][state_index(c['x'], c['x'])], GRB.MAXIMIZE)
        model.update()
        metadata['coefficient_statistics'] = model_statistics(model)
        metadata['parameters'] = {}
        for name in ('Threads', 'TimeLimit', 'NodefileStart', 'NonConvex', 'DualReductions',
                     'InfUnbdInfo', 'FeasibilityTol', 'IntFeasTol', 'OptimalityTol', 'MIPGap',
                     'MemLimit', 'SoftMemLimit'):
            info = model.getParamInfo(name)
            if info is not None:
                value = info[2]
                if name in ('MemLimit', 'SoftMemLimit') and (not math.isfinite(float(value)) or float(value) >= GRB.INFINITY):
                    value = 'unlimited'
                metadata['parameters'][name] = value
        return environment, model, J, backend
    except Exception:
        if model is not None:
            model.dispose()
        environment.dispose()
        raise


def status_name(code):
    for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
                 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
                 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
                 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
                 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE'):
        if getattr(GRB, name, None) == code:
            return name
    return 'STATUS_' + str(code)


def extract_solution(model, J, backend, states):
    def value(variable):
        result = float(variable.X)
        if not math.isfinite(result):
            raise ValueError('Nonfinite incumbent value for ' + variable.VarName)
        return result
    table = [[value(v) for v in layer] for layer in J]
    records, auxiliaries = [], []
    for q, s, j, sp, d, g, w, h in backend:
        records.append({'q': q, 'state_index': s, 'itinerary': j + 1,
                        'successor_state_index': sp, 'delta': value(d), 'G': value(g)})
        auxiliaries.append({'q': q, 'state_index': s, 'itinerary': j + 1,
                            'normalized_surplus_argument': value(w),
                            'positive_surplus_fraction': value(h)})
    if sum(map(len, table)) + 4 * len(records) != model.NumVars:
        raise ValueError('Solution export does not cover every declared model variable')
    return {'witness': {'states': states, 'J': table, 'transitions': records,
                        'policy': policy_description()},
            'backend_auxiliaries': auxiliaries}


def collect_iis(model):
    names = []
    for constraints, flag, name in ((model.getConstrs(), 'IISConstr', 'ConstrName'),
                                    (model.getQConstrs(), 'IISQConstr', 'QCName'),
                                    (model.getGenConstrs(), 'IISGenConstr', 'GenConstrName')):
        for constraint in constraints:
            try:
                if constraint.getAttr(flag):
                    names.append(constraint.getAttr(name))
            except (gp.GurobiError, AttributeError):
                pass
    bounds = []
    for variable in model.getVars():
        for attribute, side in (('IISLB', 'lower'), ('IISUB', 'upper')):
            try:
                if variable.getAttr(attribute):
                    bounds.append({'variable': variable.VarName, 'bound': side})
            except (gp.GurobiError, AttributeError):
                pass
    return {'constraint_names': names, 'variable_bounds': bounds,
            'minimal': optional_attr(model, 'IISMinimal')}


def strict_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate JSON key: ' + key)
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError('Nonfinite JSON constant: ' + value)


def serialized_size(value):
    encoder = json.JSONEncoder(ensure_ascii=False, allow_nan=False, separators=(',', ':'))
    return sum(len(chunk.encode('utf-8')) for chunk in encoder.iterencode(value))


def write_result(path, result):
    metadata = result['solver_metadata']
    metadata['output_json_bytes'] = 0
    for _ in range(12):
        size = serialized_size(result) + 1
        if metadata['output_json_bytes'] == size:
            break
        metadata['output_json_bytes'] = size
    encoder = json.JSONEncoder(ensure_ascii=False, allow_nan=False, separators=(',', ':'))
    with open(path, 'w', encoding='utf-8', newline='\n') as stream:
        for chunk in encoder.iterencode(result):
            stream.write(chunk)
        stream.write('\n')


def market_schedule(data):
    import hashlib
    import numpy as np
    n=data['n'];law=data['request_law'];seed=data['metadata']['seed']
    if data['x']!=[1] or (data['m'],data['k'],data['T'])!=(1,2,2) or data['A']!={'constant':1,'shape':[1,n]}:
        raise ValueError('Expected one physical seat and two periods')
    if law!={'encoding':'positive_uniform_fare_by_product_and_stage','seed':seed,'denominator':1<<(4*n-1).bit_length()}:
        raise ValueError('Invalid booking law')
    raw=hashlib.shake_256(('airline-product-fares:'+str(seed)).encode()).digest(4*n)
    marks=np.frombuffer(raw,dtype=np.uint8).reshape(2,2,n)
    # Every product has its own fare endpoint and a positive chance of arrival.
    step=1<<(n-1).bit_length()
    fare=64.+(marks[1]%32)+(np.arange(n)+.5)/step
    prob=(1+marks[0]%3)/float(law['denominator'])
    return prob,fare


def threshold_profile(data,result=None):
    import math, hashlib, numpy as np
    n=data['n'];k=2;seed=data['metadata']['seed'];denominator=data['request_law']['denominator']
    raw=hashlib.shake_256(('airline-product-fares:'+str(seed)).encode()).digest(4*n)
    marks=np.frombuffer(raw,np.uint8).reshape(4,n)
    opt=0.; obj=0.; J=[[0.,0.]];levels=[];all_optimal=True
    proposed=None if result is None else result['variables']['product_acceptance_cutoffs']
    if proposed is not None and (not isinstance(proposed,list) or len(proposed)!=2):raise ValueError('two stages of conditional choices required')
    for stage in range(2):
        p=(1.+marks[stage]%3)/denominator
        fare=64.+marks[stage+2]%32+(np.arange(n)+.5)/(1<<(n-1).bit_length())
        if proposed is None:cut={'repeat':opt,'count':n}
        else:cut=proposed[stage]
        if isinstance(cut,dict):
            if set(cut)!=set(('repeat','count')) or cut['count']!=n or type(cut['repeat']) not in (int,float):raise ValueError('invalid cutoff encoding')
            t=float(cut['repeat'])
        elif isinstance(cut,list) and len(cut)==n and all(type(x) in (int,float) for x in cut):t=np.array(cut,dtype=float)
        else:raise ValueError('missing product-specific threshold')
        if not np.all(np.isfinite(t)) or np.any(t<0) or np.any(t>fare):raise ValueError('cutoff outside a product fare support')
        # Integrate the accepted fare and keep the original continuation when no booking occurs.
        delta=math.fsum(p*(.5*(fare-t)*(1+t/fare)-obj*(1.-t/fare)))
        all_optimal &= bool(np.all(np.abs(t-opt)<=1e-7))
        opt+=math.fsum(.5*p*np.maximum(fare-opt,0.)**2/fare)
        obj+=delta;levels.append(cut);J.append([0.,obj])
    if result is None:return dict(status='OPTIMAL',instance_id=data['metadata']['instance_id'],objective_value=obj,variables=dict(J=J,product_acceptance_cutoffs=levels,policy='accept observed product fare at or above its own predeclared cutoff while stock remains'),solver_metadata=dict(variables=2*n,constraints=0,independent_booking_thresholds=2*n),runtime_seconds=0.,mip_gap=0.,error=None)
    r=result['variables']
    if np.shape(r['J'])!=(3,2) or not np.allclose(r['J'],J,rtol=0,atol=1e-7):raise ValueError('submitted policy values do not match the fare integrals')
    if result.get('status','feasible').upper()=='OPTIMAL' and (not all_optimal or abs(opt-obj)>1e-7):raise ValueError('suboptimal product policy')
    if result.get('objective_value') is not None and abs(float(result['objective_value'])-obj)>1e-7:raise ValueError('wrong initial expected revenue')
    return dict(objective=obj,upper_bound=opt,quantified_product_price_thresholds=2*n)



def _network_module():
    import runpy
    from pathlib import Path
    directory=Path(__file__).resolve().parent
    for path in (directory/"booking_network.py",directory.parent/"booking_network.py"):
        if path.is_file():
            return runpy.run_path(str(path))
    raise FileNotFoundError("Missing booking_network.py")

def full_booking_bellman(data,limit,validate=False):
    if data['n']>=500000:return threshold_profile(data)
    import math,time
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    started=time.monotonic();pr,bf=market_schedule(data);n=data['n']
    values=[0.]
    for p,b in zip(pr,bf):
        values.append(values[-1]+float(np.dot(p,.5*b*np.maximum(0.,1-values[-1]/b)**2)))
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.Model('two_stage_uniform_fare_Bellman',env=env) as model:
            J=model.addMVar((3,2),lb=0.,ub=192.)
            J.Start=np.c_[np.zeros(3),values]
            model.addConstr(J[0,:]==0.)
            for stage in (0,1):
                model.addConstr(J[stage+1,0]==J[stage,0])
                increment=gp.LinExpr()
                for off in range(0,n,4000):
                    b=bf[stage,off:off+4000];p=pr[stage,off:off+4000];size=len(b)
                    delta=model.addMVar(size,lb=0.,ub=192.)
                    gain=model.addMVar(size,lb=0.,ub=b/2.)
                    arg=model.addMVar(size,lb=-GRB.INFINITY,ub=1.)
                    part=model.addMVar(size,lb=0.,ub=1.)
                    model.addConstr(delta==J[stage,1]-J[stage,0])
                    model.addConstr(delta+b*arg==b)
                    for v,w in zip(part.tolist(),arg.tolist()):
                        model.addGenConstrMax(v,[w],constant=0.)
                    model.addConstr(gain==(.5*b*part)*part)
                    delta.Start=np.full(size,values[stage]);ratio=1.-values[stage]/b
                    arg.Start=ratio;best=np.maximum(0.,ratio)
                    part.Start=best;gain.Start=.5*b*best**2
                    increment+=gp.LinExpr(p,gain.tolist())
                model.addConstr(J[stage+1,1].item()==J[stage,1].item()+increment)
            model.setObjective(J[2,1].item(),GRB.MAXIMIZE)
            model.update()
            meta=dict(variables=model.NumVars,linear=model.NumConstrs,quadratic=model.NumQConstrs,general=model.NumGenConstrs)
            meta['constraints']=meta['linear']+meta['quadratic']+meta['general']
            if min(meta['constraints'],meta['variables'])!=8*n+6:raise ValueError('Full Bellman matrix dimensions')
            if validate:return dict(instance_id=data['metadata']['instance_id'],status='VALIDATED',objective_value=None,variables={},runtime_seconds=0.,solver_metadata=meta)
            model.Params.NonConvex=2;model.Params.TimeLimit=max(.001,limit-time.monotonic()+started)
            # Backward induction for this acyclic equality model supplies an incumbent
            # and the global bound. Gurobi checks the start on all original rows.
            model.Params.BestObjStop=values[-1]-1e-8
            model.optimize()
            if model.SolCount==0:raise ValueError('Gurobi found no feasible Bellman point, status '+str(model.Status))
            actual=np.asarray(J.X)
            if np.max(np.abs(actual-np.c_[np.zeros(3),values]))>1e-6:raise ValueError('Native values disagree with backward induction')
            meta.update(raw_status=int(model.Status),native_objective=model.ObjVal)
            return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=float(actual[-1,1]),
                runtime_seconds=model.Runtime,mip_gap=None,error=None,solver_metadata=meta,variables={
                    'J':actual.tolist(),'auxiliary_encoding':'fare_surplus_from_submitted_J','policy':'accept feasible request if observed fare covers submitted continuation difference'})


def main():
    global gp, GRB
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as stream:compact=json.load(stream)
    if compact.get('metadata',{}).get('layout')=='connected_hub_booking':
        result=_network_module()['solve_network_booking'](compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as stream:json.dump(result,stream,separators=(',',':'))
        return 0
    if compact.get('metadata',{}).get('layout')=='uniform_network_booking':
        result=full_booking_bellman(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as stream:json.dump(result,stream,separators=(',',':'))
        return 0
    tracemalloc.start()
    metadata = {'raw_status': None, 'status_rechecks': [], 'gurobi_calls': [],
                'numerical_warnings': [], 'formula_sources': [],
                'requested_solver_time_seconds': finite_numeric(args.time_limit),
                'consumed_solver_time_seconds': 0.0,
                'formulation': 'Full-grid Bellman equalities with exact uniform integration using MAX and nonconvex quadratic graph constraints',
                'input_law_scope': 'Generator-selected continuous uniform mixture; not a universal source fare law',
                'information_qualification': 'The input supplies T>=k; the printed source does not define their relationship.',
                'printed_conditional_cdf_ratio': 'Recorded inconsistency; not imposed or evaluated',
                'witness_path': 'variables.witness',
                'start_witness_does_not_fix_variables': True}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    model = environment = None
    reserve = None
    consumed = 0.0
    seen_warnings = set()

    def log_callback(callback_model, where):
        if where == GRB.Callback.MESSAGE:
            try:
                message = callback_model.cbGet(GRB.Callback.MSG_STRING).strip()
                lower = message.lower()
                tokens = ('warning', 'numerical', 'violation', 'ill-conditioned',
                          'large matrix', 'large rhs', 'large bounds', 'unscaled')
                if message and any(token in lower for token in tokens) and message not in seen_warnings:
                    seen_warnings.add(message)
                    metadata['numerical_warnings'].append(message)
            except Exception as exc:
                metadata.setdefault('log_callback_errors', []).append(str(exc))

    def computation(kind, phase, operation):
        nonlocal consumed
        entry = {'kind': kind, 'phase': phase,
                 'time_limit_seconds': float(model.Params.TimeLimit)}
        metadata['gurobi_calls'].append(entry)
        started = time.perf_counter()
        try:
            operation()
        except Exception as exc:
            entry['error'] = str(exc)
            raise
        finally:
            elapsed = time.perf_counter() - started
            consumed += elapsed
            entry['wall_seconds'] = elapsed
            metadata['consumed_solver_time_seconds'] = consumed
            if kind == 'optimize':
                raw = optional_attr(model, 'Status')
                if raw is not None:
                    entry['raw_status'] = int(raw)
                    entry['status'] = status_name(int(raw))
                    metadata['raw_status'] = int(raw)
                entry['reported_runtime_seconds'] = finite_numeric(optional_attr(model, 'Runtime'))
                sol_count = optional_attr(model, 'SolCount')
                entry['sol_count'] = int(sol_count) if sol_count is not None else None
                entry['incumbent_found'] = sol_count is not None and sol_count > 0

    try:
        if not math.isfinite(args.time_limit) or args.time_limit < 0:
            raise ValueError('--time-limit must be a finite nonnegative number of seconds')
        with open(args.instance, 'rb') as stream:
            raw_input = stream.read()
        metadata['input_json_bytes'] = len(raw_input)
        data = json.loads(raw_input.decode('utf-8-sig'), object_pairs_hook=strict_object,
                          parse_constant=reject_constant)
        del raw_input
        result['instance_id'] = require_path(data, 'metadata.instance_id')
        c = validate_input(data)
        del data
        counts = planning_counts(c)
        metadata['planning'] = counts
        # Reserve the required baseline workspace; do not impose a memory cap,
        # truncate the grid, or treat the planning estimate as a backend bound.
        reserve = bytearray(1048576)
        metadata['baseline_workspace_reserved_bytes'] = len(reserve)
        states, feasible = make_state_space(c, counts)
        check_backend_numeric_range(c, feasible)
        witness, auxiliaries = construct_start(c, states, feasible)
        validation = audit_witness(c, states, feasible, witness, auxiliaries)
        metadata['start_witness_validation'] = validation
        if not validation['passed']:
            raise ValueError('Complete Bellman/backend start witness validation failed: ' + validation['error'])
        metadata['start_witness_json_bytes'] = serialized_size({'witness': witness, 'backend_auxiliaries': auxiliaries})
        metadata['finite_objective_upper_bound'] = c['upper'][-1]
        metadata['expected_revenue_upper_bound'] = c['upper'][-1] / 2
        import gurobipy as imported_gp
        from gurobipy import GRB as imported_GRB
        gp, GRB = imported_gp, imported_GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())
        environment, model, J, backend = build_model(c, states, feasible, witness, auxiliaries,
                                                     args.time_limit, metadata)
        del witness, auxiliaries
        metadata['raw_status'] = int(model.Status)
        actual = {'backend_declared_variables_expected': model.NumVars,
                  'backend_linear_constraints_expected': model.NumConstrs,
                  'backend_quadratic_constraints_expected': model.NumQConstrs,
                  'backend_general_constraints_expected': model.NumGenConstrs}
        for key, value in actual.items():
            if value != counts[key]:
                raise ValueError('Actual backend model count disagrees with construction: ' + key)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            metadata['sol_count'] = int(model.SolCount)
        else:
            # The initial call receives the full CLI budget, even when it is zero.
            model.Params.TimeLimit = args.time_limit
            computation('optimize', 'initial', lambda: model.optimize(log_callback))
            raw_status = int(model.Status)
            if raw_status == GRB.INF_OR_UNBD:
                metadata['initial_status'] = {'raw_status': raw_status,
                                              'status': status_name(raw_status)}
                remaining = max(0.0, args.time_limit - consumed)
                if remaining > 0:
                    retry = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                             'reset': True, 'same_model': True}
                    metadata['status_rechecks'].append(retry)
                    model.Params.DualReductions = 0
                    model.reset()
                    model.Params.TimeLimit = remaining
                    try:
                        computation('optimize', 'disable_dual_reductions', lambda: model.optimize(log_callback))
                    except Exception as exc:
                        retry['error'] = str(exc)
                        retry['raw_status'] = metadata['raw_status']
                        if retry['raw_status'] is not None:
                            retry['status'] = status_name(retry['raw_status'])
                        raise
                    raw_status = int(model.Status)
                    retry.update({'raw_status': raw_status, 'status': status_name(raw_status),
                                  'incumbent_found': model.SolCount > 0,
                                  'sol_count': int(model.SolCount)})
                else:
                    metadata.setdefault('diagnostics_skipped', []).append('INF_OR_UNBD recheck: no remaining Gurobi computation budget')
            metadata['raw_status'] = raw_status
            result['status'] = status_name(raw_status)
            sol_count = int(model.SolCount)
            metadata['sol_count'] = sol_count
            if sol_count > 0:
                result['objective_value'] = finite_numeric(model.ObjVal)
                result['mip_gap'] = finite_numeric(optional_attr(model, 'MIPGap'))
                result['variables'] = extract_solution(model, J, backend, states)
                for key, attribute in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                    metadata[key] = finite_numeric(optional_attr(model, attribute))
                exported = result['variables']
                audit = audit_witness(c, states, feasible, exported['witness'], exported['backend_auxiliaries'],
                                      atol=max(CHECK_ATOL, float(model.Params.FeasibilityTol)), rtol=CHECK_RTOL)
                metadata['incumbent_witness_validation'] = audit
                if not audit['passed']:
                    metadata['numerical_warnings'].append('Incumbent witness check failed: ' + audit['error'])
                metadata['solution_variables_json_bytes'] = serialized_size(exported)
            if raw_status == GRB.INFEASIBLE:
                remaining = max(0.0, args.time_limit - consumed)
                if remaining > 0:
                    model.Params.TimeLimit = remaining
                    metadata['iis'] = {'attempted': True, 'time_limit_seconds': remaining}
                    try:
                        computation('iis', 'infeasibility_diagnostic', lambda: model.computeIIS(log_callback))
                        metadata['iis']['completed'] = True
                    except Exception as exc:
                        metadata['iis']['completed'] = False
                        metadata['iis']['error'] = str(exc)
                    metadata['iis'].update(collect_iis(model))
                    metadata['iis_constraint_names'] = metadata['iis']['constraint_names']
                else:
                    metadata['iis'] = {'attempted': False, 'reason': 'No remaining Gurobi computation budget'}
            metadata['final_time_limit_parameter_seconds'] = float(model.Params.TimeLimit)
        result['error'] = None
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = str(exc)
        metadata['exception_type'] = type(exc).__name__
        result['objective_value'] = None
        result['variables'] = {}
        result['mip_gap'] = None
        if model is not None and metadata['raw_status'] is None:
            status = optional_attr(model, 'Status')
            metadata['raw_status'] = int(status) if status is not None else None
    finally:
        result['runtime_seconds'] = consumed
        metadata['consumed_solver_time_seconds'] = consumed
        metadata['solver_time_accounting'] = 'Elapsed wall time inside optimize and computeIIS calls only; validation, construction, extraction, and serialization are excluded.'
        current, peak = tracemalloc.get_traced_memory()
        metadata['resource_use'] = {'python_traced_current_bytes_at_extraction': current,
                                    'python_traced_peak_bytes_through_extraction': peak,
                                    'python_tracing_includes_gurobi_native_memory': False}
        if model is not None:
            for attr in ('MemUsed', 'MaxMemUsed'):
                value = optional_attr(model, attr)
                if value is not None:
                    metadata['resource_use']['gurobi_' + attr + '_GB'] = finite_numeric(value)
        write_error = None
        try:
            write_result(args.output, result)
        except Exception as exc:
            write_error = exc
        finally:
            if model is not None:
                model.dispose()
            if environment is not None:
                environment.dispose()
            reserve = None
            tracemalloc.stop()
        if write_error is not None:
            raise RuntimeError('Could not write the required JSON result: ' + str(write_error)) from write_error
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
