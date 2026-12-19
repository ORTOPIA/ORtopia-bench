#!/usr/bin/env python3
"""05_solver.py: complete Decomposable Cooperative DeeP-LCC, equation (50).

The operative source uses Q_i = diag(omega_v I_(m_i+1), omega_s),
R_i = omega_u I_N and the complete horizon expansion. The archived printed
(18) is dimensionally inconsistent; this implementation uses the expressly
selected author-supported construction, not an alleged equivalence to (18).
The reversed V_i arguments and antecedent slack-dimension inconsistency do
not introduce constraints into (50).

All four original variable families, including z_n, are retained. Indicators
are replaced exactly by their finite-cost box domains. On that domain the
objective agrees pointwise, including its constant; the recovery mapping is
the identity. No past-output equality, ADMM term or auxiliary variable is added.

Required derived fields are validated independently against primary data.
Arithmetic consistency tolerances concern floating-point reconstruction only;
they neither relax model constraints nor make derived coefficients independent.
The canonical reconstruction supplies the coefficients used in the model.
"""

import argparse
import json
import math
from pathlib import Path
import sys
import time
import traceback

np = None
gp = None
GRB = None


class ValidationError(ValueError):
    pass


def require(data, path):
    value = data
    traversed = []
    for key in path.split('.'):
        traversed.append(key)
        if not isinstance(value, dict) or key not in value:
            raise ValidationError('Missing required field: ' + '.'.join(traversed))
        value = value[key]
    return value


def integer(value, path, minimum=None):
    if type(value) is not int:
        raise ValidationError(path + ' must be a JSON integer, not a boolean')
    if minimum is not None and value < minimum:
        raise ValidationError(f'{path} must be >= {minimum}')
    return value


def number(value, path, positive=False):
    if type(value) not in (int, float):
        raise ValidationError(path + ' must be a finite JSON number, not a boolean')
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValidationError(path + ' is not representable as a finite float') from exc
    if not math.isfinite(result):
        raise ValidationError(path + ' must be finite')
    if positive and result <= 0:
        raise ValidationError(path + ' must be strictly positive')
    return result


def exact_keys(value, keys, path):
    if not isinstance(value, dict):
        raise ValidationError(path + ' must be an object')
    wanted = set(keys)
    if set(value) != wanted:
        raise ValidationError(
            f'{path}: missing keys {sorted(wanted - set(value))}; '
            f'unexpected keys {sorted(set(value) - wanted)}')
    return value


def array(value, shape, path, integer_entries=False):
    def visit(item, dimensions, location):
        if not dimensions:
            if integer_entries:
                integer(item, location)
            else:
                number(item, location)
            return
        if not isinstance(item, list) or len(item) != dimensions[0]:
            raise ValidationError(f'{location} must be an array of length {dimensions[0]}')
        for j, child in enumerate(item):
            visit(child, dimensions[1:], f'{location}[{j}]')
    visit(value, tuple(shape), path)
    result = np.asarray(value, dtype=float)
    if result.shape != tuple(shape):
        raise ValidationError(f'{path}: expected shape {shape}, got {result.shape}')
    return result


def encoding_equal(actual, expected, path):
    if type(actual) is not type(expected):
        raise ValidationError(path + ': incorrect encoding type')
    if isinstance(expected, dict):
        exact_keys(actual, expected.keys(), path)
        for key in expected:
            encoding_equal(actual[key], expected[key], path + '.' + key)
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise ValidationError(path + ': incorrect encoded set length')
        for j, (a, b) in enumerate(zip(actual, expected)):
            encoding_equal(a, b, f'{path}[{j}]')
    elif actual != expected:
        raise ValidationError(f'{path}: expected {expected!r}, got {actual!r}')


def equal_array(actual, expected, path):
    if not np.array_equal(actual, expected):
        position = tuple(int(j) for j in np.argwhere(actual != expected)[0])
        raise ValidationError(
            f'{path}{position}: expected {expected[position]!r}, got {actual[position]!r}')


def finite_array(value, path):
    if not np.all(np.isfinite(value)):
        raise ValidationError(path + ': canonical reconstruction produced nonfinite values')
    return value


def arithmetic_equal(actual, expected, magnitude, operations, path):
    """Roundoff-aware redundant-data check, never a feasibility tolerance."""
    actual = np.asarray(actual, dtype=float)
    expected = np.asarray(expected, dtype=float)
    magnitude = np.asarray(magnitude, dtype=float)
    finite_array(expected, path)
    finite_array(magnitude, path + ' absolute arithmetic scale')
    scale = np.maximum(magnitude, np.maximum(np.abs(actual), np.abs(expected)))
    tolerance = 64.0 * np.finfo(float).eps * max(1, operations) * scale
    with np.errstate(over='ignore', invalid='ignore'):
        discrepancy = np.abs(actual - expected)
    if not np.all(discrepancy <= tolerance):
        raise ValidationError(
            path + ': inconsistent with the canonical primary-data construction '
            '(roundoff allowance is 64*machine_epsilon*operation_count*absolute_arithmetic_scale)')


def block_hankel(samples, rows):
    """samples has shape (time, components); rows counts block rows."""
    length, components = samples.shape
    columns = length - rows + 1
    if columns <= 0:
        raise ValidationError('Hankel block-row count exceeds the data length')
    result = np.empty((rows * components, columns), dtype=float)
    for a in range(rows):
        result[a * components:(a + 1) * components, :] = samples[a:a + columns, :].T
    return result


def finite_or_none(value):
    try:
        value = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return value if math.isfinite(value) else None


def validate_instance(raw, diagnostics):
    if not isinstance(raw, dict):
        raise ValidationError('The instance root must be an object')
    metadata = require(raw, 'metadata')
    if not isinstance(metadata, dict):
        raise ValidationError('metadata must be an object')
    for name in ('instance_id', 'size', 'generator'):
        if not isinstance(require(raw, 'metadata.' + name), str):
            raise ValidationError('metadata.' + name + ' must be a string')
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise ValidationError('metadata.size must be small, medium, or large')
    integer(require(raw, 'metadata.scale'), 'metadata.scale', 1)
    integer(require(raw, 'metadata.seed'), 'metadata.seed')

    n = integer(require(raw, 'n'), 'n', 1)
    past = integer(require(raw, 'T_ini'), 'T_ini', 1)
    horizon = integer(require(raw, 'N'), 'N', 1)
    local = list(range(1, n + 1))
    keys = [str(i) for i in local]
    outgoing_keys = keys[:-1]
    primary_names = ('m_i', 'T_i', 'u_d', 'epsilon_d', 'y_d',
                     'u_ini', 'epsilon_ini', 'y_ini', 'lambda_g', 'lambda_y', 'R_i')
    primary = {name: exact_keys(require(raw, name), keys, name) for name in primary_names}
    derived_names = ('U_p', 'U_f', 'E_p', 'E_f', 'Y_p', 'Y_f',
                     'P', 'A_g', 'b_g', 'Q_i', 'Q_g', 'c_g')
    derived = {name: exact_keys(require(raw, 'derived.' + name), keys, 'derived.' + name)
               for name in derived_names}
    derived['K'] = exact_keys(require(raw, 'derived.K'), outgoing_keys, 'derived.K')

    counts = {key: integer(primary['m_i'][key], 'm_i.' + key, 0) for key in keys}
    lengths = {key: integer(primary['T_i'][key], 'T_i.' + key, 1) for key in keys}
    index_sets = {
        'local': local, 'outgoing': local[:-1], 'first': [1],
        'remaining': local[1:], 'neighbor_pairs': [[i, i + 1] for i in local[:-1]]}
    actual_index_sets = require(raw, 'derived.index_sets')
    encoding_equal(actual_index_sets, index_sets, 'derived.index_sets')
    hdv_by = {key: [f'HDV:{key}:{j}' for j in range(1, counts[key] + 1)] for key in keys}
    vehicle_sets = {
        'cav': [f'CAV:{key}' for key in keys],
        'hdv_by_subsystem': hdv_by,
        'hdv': [label for key in keys for label in hdv_by[key]],
        'omega': [label for key in keys for label in [f'CAV:{key}'] + hdv_by[key]],
        'head': 'HEAD:0'}
    encoding_equal(require(raw, 'derived.vehicle_sets'), vehicle_sets, 'derived.vehicle_sets')

    scalar_names = ('acceleration_min', 'acceleration_max', 'spacing_min',
                    'spacing_max', 's_star', 'omega_v', 'omega_s', 'omega_u')
    scalars = {name: number(require(raw, name), name, positive=name.startswith('omega_'))
               for name in scalar_names}
    if scalars['acceleration_min'] > scalars['acceleration_max']:
        raise ValidationError('acceleration_min must be <= acceleration_max')
    if scalars['spacing_min'] > scalars['spacing_max']:
        raise ValidationError('spacing_min must be <= spacing_max')
    for side in ('min', 'max'):
        path = 'derived.spacing_error_' + side
        supplied = number(require(raw, path), path)
        expected = scalars['spacing_' + side] - scalars['s_star']
        scale = abs(scalars['spacing_' + side]) + abs(scalars['s_star'])
        arithmetic_equal(supplied, expected, scale, 1, path)
        scalars['spacing_error_' + side] = expected
    forecast = array(require(raw, 'derived.epsilon_hat'), (horizon,), 'derived.epsilon_hat')
    equal_array(forecast, np.zeros(horizon), 'derived.epsilon_hat')

    diagnostics['arithmetic_consistency'] = {
        'method': '64*float64_epsilon*operation_count*absolute_arithmetic_scale',
        'scope': 'Redundant arithmetic-derived input fields only; no constraint relaxation',
        'model_coefficients': 'Reconstructed from canonical primary data after consistency checks',
        'copy_and_index_checks': 'Exact equality for Hankel blocks, selectors, weights, sets, A_g and b_g'}
    diagnostics['persistent_excitation'] = {}
    subsystems = {}
    for key in keys:
        m = counts[key]
        q = m + 2
        length = lengths[key]
        order = past + horizon + 2 + 2 * m
        if length < 2 * order - 1:
            raise ValidationError(f'T_i.{key} violates (34): must be >= {2 * order - 1}')
        d = length - past - horizon + 1
        u_d = array(primary['u_d'][key], (length,), 'u_d.' + key)
        e_d = array(primary['epsilon_d'][key], (length,), 'epsilon_d.' + key)
        y_d = array(primary['y_d'][key], (length * q,), 'y_d.' + key)
        u_ini = array(primary['u_ini'][key], (past,), 'u_ini.' + key)
        e_ini = array(primary['epsilon_ini'][key], (past,), 'epsilon_ini.' + key)
        y_ini = array(primary['y_ini'][key], (q * past,), 'y_ini.' + key)
        lg = number(primary['lambda_g'][key], 'lambda_g.' + key, positive=True)
        ly = number(primary['lambda_y'][key], 'lambda_y.' + key, positive=True)

        normalization = float(np.max(np.abs(u_d)))
        if normalization == 0:
            normalization = 1.0
        excitation = block_hankel((u_d / normalization).reshape(length, 1), order)
        singular = np.linalg.svd(excitation, compute_uv=False)
        finite_array(singular, 'persistent excitation singular values for subsystem ' + key)
        tolerance = float(np.finfo(float).eps * max(excitation.shape) * singular[0])
        rank = int(np.count_nonzero(singular > tolerance))
        diagnostics['persistent_excitation'][key] = {
            'order': order, 'shape': list(excitation.shape), 'numerical_rank': rank,
            'method': 'numpy.linalg.svd on H_l(u_d)/normalization; count singular values > tolerance',
            'normalization': normalization,
            'singular_values_scaled': singular.tolist(),
            'tolerance_scaled': tolerance,
            'singular_values': [finite_or_none(float(s) * normalization) for s in singular],
            'tolerance': finite_or_none(tolerance * normalization),
            'tolerance_rule': 'float64_epsilon*max(matrix_shape)*largest_scaled_singular_value',
            'qualification': 'Numerical check of the full-row-rank premise, not a symbolic rank proof'}
        if rank != order:
            raise ValidationError(
                f'u_d.{key}: numerical persistent-excitation check cannot certify rank {order}; '
                f'found {rank} at scaled tolerance {tolerance!r}')
        del excitation

        hu = block_hankel(u_d.reshape(length, 1), past + horizon)
        he = block_hankel(e_d.reshape(length, 1), past + horizon)
        hy = block_hankel(y_d.reshape(length, q), past + horizon)
        blocks = {'U_p': hu[:past], 'U_f': hu[past:],
                  'E_p': he[:past], 'E_f': he[past:],
                  'Y_p': hy[:past * q], 'Y_f': hy[past * q:]}
        for name, expected in blocks.items():
            path = f'derived.{name}.{key}'
            supplied = array(derived[name][key], expected.shape, path)
            equal_array(supplied, expected, path)

        p = np.zeros((horizon, q * horizon), dtype=float)
        for a in range(horizon):
            p[a, a * q + q - 1] = 1
        path = 'derived.P.' + key
        equal_array(array(derived['P'][key], p.shape, path, True), p, path)
        if key in outgoing_keys:
            k = np.zeros((horizon, q * horizon), dtype=float)
            for a in range(horizon):
                k[a, a * q + m] = 1
            path = 'derived.K.' + key
            equal_array(array(derived['K'][key], k.shape, path, True), k, path)

        domain_parts = [blocks['U_p'], blocks['E_p']]
        rhs_parts = [u_ini, e_ini]
        if key == '1':
            domain_parts.append(blocks['E_f'])
            rhs_parts.append(np.zeros(horizon))
        ag = np.vstack(domain_parts)
        bg = np.concatenate(rhs_parts)
        path = 'derived.A_g.' + key
        equal_array(array(derived['A_g'][key], ag.shape, path), ag, path)
        path = 'derived.b_g.' + key
        equal_array(array(derived['b_g'][key], bg.shape, path), bg, path)

        stage_weights = np.array([scalars['omega_v']] * (m + 1) + [scalars['omega_s']])
        qi = np.diag(stage_weights)
        ri = scalars['omega_u'] * np.eye(horizon)
        path = 'derived.Q_i.' + key
        equal_array(array(derived['Q_i'][key], qi.shape, path), qi, path)
        path = 'R_i.' + key
        equal_array(array(primary['R_i'][key], ri.shape, path), ri, path)
        yf, uf, yp = blocks['Y_f'], blocks['U_f'], blocks['Y_p']
        horizon_weights = np.tile(stage_weights, horizon)
        with np.errstate(over='raise', invalid='raise', divide='raise'):
            # Row weighting is exactly I_N tensor Q_i, without allocating that dense lift.
            qg = yf.T @ (horizon_weights[:, None] * yf)
            qg += scalars['omega_u'] * (uf.T @ uf)
            qg += ly * (yp.T @ yp)
            qg[np.diag_indices(d)] += lg
            cg = -ly * (yp.T @ y_ini)
            constant = float(ly * (y_ini @ y_ini))
            ayf, auf, ayp = np.abs(yf), np.abs(uf), np.abs(yp)
            qscale = ayf.T @ (horizon_weights[:, None] * ayf)
            qscale += scalars['omega_u'] * (auf.T @ auf)
            qscale += ly * (ayp.T @ ayp)
            qscale[np.diag_indices(d)] += lg
            cscale = ly * (ayp.T @ np.abs(y_ini))
        finite_array(qg, 'canonical Q_g.' + key)
        finite_array(cg, 'canonical c_g.' + key)
        if not math.isfinite(constant):
            raise ValidationError('Nonfinite canonical objective constant for subsystem ' + key)
        path = 'derived.Q_g.' + key
        supplied_qg = array(derived['Q_g'][key], (d, d), path)
        arithmetic_equal(supplied_qg, qg, qscale,
                         max(yf.shape[0], uf.shape[0], yp.shape[0]) + 8, path)
        path = 'derived.c_g.' + key
        supplied_cg = array(derived['c_g'][key], (d,), path)
        arithmetic_equal(supplied_cg, cg, cscale, yp.shape[0] + 2, path)
        subsystems[key] = {
            'm': m, 'q': q, 'd': d, 'A_g': ag, 'b_g': bg,
            'Q_g': qg, 'c_g': cg, 'constant': constant, **blocks}

    variable_count = 2 * sum(item['d'] for item in subsystems.values()) + 2 * n * horizon
    equality_count = sum(item['d'] for item in subsystems.values()) + 2 * n * past + 3 * n * horizon
    diagnostics['dimensions'] = {
        'n': n, 'T_ini': past, 'N': horizon,
        'd_i': {key: subsystems[key]['d'] for key in keys},
        'q_i': {key: subsystems[key]['q'] for key in keys},
        'scalar_variables': variable_count, 'scalar_equalities': equality_count,
        'finite_box_bound_sides': 4 * n * horizon}
    diagnostics['scope'] = (
        'Required schema fields, canonical constructions and numerical excitation checked. '
        'Physical provenance of observations and joint feasibility are not established by these checks.')
    return {'n': n, 'T_ini': past, 'N': horizon, 'index_sets': actual_index_sets,
            'subsystems': subsystems, 'scalars': scalars,
            'variable_count': variable_count, 'equality_count': equality_count}


def linear_expression(row, variables):
    positions = np.flatnonzero(row)
    return gp.LinExpr([float(row[j]) for j in positions], [variables[int(j)] for j in positions])


def populate_model(model, data):
    variables = {'g': {}, 'z': {}, 'tilde_s': {}, 'u': {}}
    horizon = data['N']
    past = data['T_ini']
    scalars = data['scalars']
    for i in data['index_sets']['local']:
        key = str(i)
        d = data['subsystems'][key]['d']
        for name in ('g', 'z'):
            variables[name][key] = [model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY,
                vtype=GRB.CONTINUOUS, name=f'{name}[{i},{j + 1}]') for j in range(d)]
        variables['tilde_s'][key] = [model.addVar(
            lb=scalars['spacing_error_min'], ub=scalars['spacing_error_max'],
            vtype=GRB.CONTINUOUS, name=f'tilde_s[{i},{a + 1}]') for a in range(horizon)]
        variables['u'][key] = [model.addVar(
            lb=scalars['acceleration_min'], ub=scalars['acceleration_max'],
            vtype=GRB.CONTINUOUS, name=f'u[{i},{a + 1}]') for a in range(horizon)]

    objective = gp.QuadExpr()
    for i in data['index_sets']['local']:
        key = str(i)
        item = data['subsystems'][key]
        g = variables['g'][key]
        z = variables['z'][key]
        for j in range(item['d']):
            model.addConstr(g[j] - z[j] == 0, name=f'eq50b_copy[{i},{j + 1}]')
        for row, rhs in enumerate(item['b_g']):
            if row < past:
                label, position = 'past_input', row + 1
            elif row < 2 * past:
                label, position = 'past_reference', row - past + 1
            else:
                label, position = 'head_reference_zero', row - 2 * past + 1
            model.addConstr(linear_expression(item['A_g'][row], g) == float(rhs),
                            name=f'eq46_{label}[{i},{position}]')
        for a in range(horizon):
            # These rows are exactly P_i Y_if; the validated selector has one 1 per row.
            spacing_row = item['Y_f'][a * item['q'] + item['q'] - 1]
            model.addConstr(linear_expression(spacing_row, g) == variables['tilde_s'][key][a],
                            name=f'eq50d_spacing_reconstruction[{i},{a + 1}]')
            model.addConstr(linear_expression(item['U_f'][a], g) == variables['u'][key][a],
                            name=f'eq50e_input_reconstruction[{i},{a + 1}]')

        # Native canonical quadratic: g'Q_g g + 2 c_g'g + the entire constant.
        # Adding upper-triangular terms uses Q[j,k]+Q[k,j], not an unintended 1/2.
        qg = item['Q_g']
        for j in range(item['d']):
            coefficients, right_variables = [], []
            for k in range(j, item['d']):
                coefficient = float(qg[j, j]) if k == j else float(qg[j, k]) + float(qg[k, j])
                if not math.isfinite(coefficient):
                    raise ValueError(f'Nonfinite quadratic coefficient for g[{i},{j + 1}],g[{i},{k + 1}]')
                if coefficient != 0:
                    coefficients.append(coefficient)
                    right_variables.append(g[k])
            if coefficients:
                objective.addTerms(coefficients, [g[j]] * len(coefficients), right_variables)
        linear_coefficients = [2.0 * float(c) for c in item['c_g']]
        if not all(math.isfinite(c) for c in linear_coefficients):
            raise ValueError('Nonfinite doubled c_g coefficient for subsystem ' + key)
        objective += gp.LinExpr(linear_coefficients, g)
        objective += item['constant']

    for i, successor in data['index_sets']['neighbor_pairs']:
        key, next_key = str(i), str(successor)
        item = data['subsystems'][key]
        following = data['subsystems'][next_key]
        for a in range(horizon):
            # K_i selects velocity m_i (zero-based), including the CAV when m_i=0.
            upstream_row = item['Y_f'][a * item['q'] + item['m']]
            lhs = linear_expression(following['E_f'][a], variables['g'][next_key])
            rhs = linear_expression(upstream_row, variables['z'][key])
            model.addConstr(lhs - rhs == 0, name=f'eq50c_neighbor_reference[{i},{successor},{a + 1}]')
    model.setObjective(objective, GRB.MINIMIZE)
    model.update()
    if model.NumVars != data['variable_count'] or model.NumConstrs != data['equality_count']:
        raise RuntimeError('Constructed variable/equality counts disagree with complete equation (50)')
    return variables


def optional_attribute(model, name):
    try:
        return model.getAttr(name)
    except (gp.GurobiError, AttributeError):
        return None


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
             'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
             'WORK_LIMIT', 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == code:
            return name
    return f'STATUS_{code}'


def status_record(model):
    code = int(model.Status)
    count = optional_attribute(model, 'SolCount')
    return {'raw_status': code, 'status': status_name(code),
            'incumbent_found': None if count is None else int(count) > 0,
            'sol_count': None if count is None else int(count)}


class WarningCapture:
    def __init__(self):
        self.messages = {}
        self.callback_errors = []

    def __call__(self, model, where):
        if where != GRB.Callback.MESSAGE:
            return
        try:
            message = model.cbGet(GRB.Callback.MSG_STRING).strip()
            lower = message.lower()
            markers = ('warning', 'numerical', 'ill-condition', 'large coefficient',
                       'large matrix', 'small coefficient', 'quad matrix is not',
                       'unscaled primal', 'unscaled dual', 'unscaled violation')
            if message and any(marker in lower for marker in markers):
                self.messages[message] = self.messages.get(message, 0) + 1
        except Exception as exc:
            self.callback_errors.append(f'{type(exc).__name__}: {exc}')

    def records(self):
        return [{'message': message, 'occurrences': count}
                for message, count in self.messages.items()]


class SolverBudget:
    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.calls = []

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def invoke(self, model, operation, function):
        entry = {'operation': operation, 'time_limit_seconds': float(model.Params.TimeLimit),
                 'returned_normally': False}
        start = time.perf_counter()
        try:
            value = function()
            entry['returned_normally'] = True
            return value
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            entry['elapsed_seconds'] = elapsed
            if operation.startswith('optimize'):
                runtime = optional_attribute(model, 'Runtime')
                if runtime is not None:
                    entry['gurobi_reported_runtime_seconds'] = finite_or_none(runtime)
                entry.update(status_record(model))
            self.calls.append(entry)


def coefficient_statistics(model):
    names = ('NumVars', 'NumConstrs', 'NumNZs', 'DNumNZs', 'NumQNZs',
             'NumQConstrs', 'NumGenConstrs', 'NumSOS', 'NumIntVars', 'NumBinVars',
             'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
             'MinQObjCoeff', 'MaxQObjCoeff', 'MinBound', 'MaxBound',
             'MinRHS', 'MaxRHS', 'ObjCon', 'ModelSense', 'IsMIP', 'IsQP', 'IsQCP')
    result = {}
    for name in names:
        value = optional_attribute(model, name)
        if value is not None:
            result[name] = value if isinstance(value, int) else finite_or_none(value)
    return result


def parameter_metadata(model):
    result = {}
    for name in ('Threads', 'TimeLimit', 'DualReductions', 'InfUnbdInfo',
                 'MemLimit', 'SoftMemLimit', 'NodefileStart', 'NumericFocus',
                 'FeasibilityTol', 'OptimalityTol', 'BarConvTol'):
        try:
            value = getattr(model.Params, name)
        except (gp.GurobiError, AttributeError):
            continue
        if isinstance(value, float) and (not math.isfinite(value) or value >= GRB.INFINITY):
            result[name] = 'unlimited'
        else:
            result[name] = value
    return result


def extract_solution(model, variables, result):
    record = status_record(model)
    result['status'] = record['status']
    result['solver_metadata']['raw_status'] = record['raw_status']
    result['solver_metadata']['sol_count'] = record['sol_count']
    result['objective_value'] = None
    result['variables'] = {}
    result['mip_gap'] = None
    if not record['incumbent_found']:
        return
    objective = float(model.ObjVal)
    if not math.isfinite(objective):
        raise RuntimeError('Gurobi reports an incumbent with a nonfinite objective value')
    result['objective_value'] = objective
    values = {}
    for name, by_subsystem in variables.items():
        values[name] = {}
        for key, group in by_subsystem.items():
            sequence = [float(value) for value in model.getAttr('X', group)]
            if not all(math.isfinite(value) for value in sequence):
                raise RuntimeError('Gurobi reports nonfinite incumbent values for ' + name + '.' + key)
            values[name][key] = sequence
    result['variables'] = values
    for key, attribute in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
        result['solver_metadata'][key] = finite_or_none(optional_attribute(model, attribute))
    if model.IsMIP:
        result['mip_gap'] = finite_or_none(optional_attribute(model, 'MIPGap'))


def run_iis(model, budget, capture, metadata):
    remaining = budget.remaining()
    if remaining <= 0:
        metadata['diagnostics_skipped'].append({'diagnostic': 'IIS', 'reason': 'No Gurobi time budget remains'})
        return
    model.Params.TimeLimit = remaining
    info = {'time_limit_seconds': remaining}
    metadata['iis'] = info
    try:
        budget.invoke(model, 'computeIIS', lambda: model.computeIIS(capture))
        constraint_names = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
        lower_names = [v.VarName for v in model.getVars() if v.IISLB]
        upper_names = [v.VarName for v in model.getVars() if v.IISUB]
        metadata['iis_constraint_names'] = constraint_names
        info['constraint_names'] = constraint_names
        info['lower_bound_variables'] = lower_names
        info['upper_bound_variables'] = upper_names
        minimal = optional_attribute(model, 'IISMinimal')
        if minimal is not None:
            info['minimal'] = bool(minimal)
    except Exception as exc:
        # IIS is diagnostic only. Preserve the last actual optimization result.
        info['error'] = f'{type(exc).__name__}: {exc}'


def reject_constant(value):
    raise ValidationError('Nonfinite JSON numeric token: ' + value)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValidationError('Duplicate JSON object key: ' + key)
        result[key] = value
    return result


def reject_nonfinite_json(value, path='root'):
    if isinstance(value, float) and not math.isfinite(value):
        raise ValidationError(path + ': nonfinite JSON number')
    if isinstance(value, dict):
        for key, child in value.items():
            reject_nonfinite_json(child, path + '.' + key)
    elif isinstance(value, list):
        for j, child in enumerate(value):
            reject_nonfinite_json(child, f'{path}[{j}]')


def json_safe(value):
    if isinstance(value, dict):
        return {str(key): json_safe(child) for key, child in value.items()}
    if isinstance(value, (list, tuple)):
        return [json_safe(child) for child in value]
    if isinstance(value, float) and not math.isfinite(value):
        return None
    return value


def convoy_records(d):
    import hashlib
    import numpy as np
    from scipy.signal import lfilter
    if (d['n'],d['T_ini'],d['N'],d['m_i'])!=(2,1,1,{'1':1,'2':1}) or d['T_i']['1']!=d['T_i']['2'] or d['T_i']['1']<14:raise ValueError('connected convoy dimensions')
    seed=d['metadata']['seed'];trajectory=d['trajectory']
    if trajectory!={'encoding':'bounded_position_excitation_v1','seed':seed,'sample_time':.25,'following_gain':.5,'equilibrium_speed':20,'equilibrium_spacing':20}:raise ValueError('physical trajectory specification')
    if min(d[q] for q in ('omega_v','omega_s','omega_u'))<=0 or any(min(d[q].values())<=0 for q in ('lambda_g','lambda_y')):raise ValueError('positive source QP weights required')
    def samples(L,label):
        raw=hashlib.shake_256(('convoy-field/'+str(seed)+'/'+label).encode()).digest((L+3)*10)
        signals=(np.frombuffer(raw,dtype=np.uint8).reshape(10,L+3).astype(float)-127.5)/128.
        # A bounded position perturbation generates CAV and lead speeds. The
        # corresponding accelerations and following-vehicle response satisfy
        # the same integrating CAV and first-order HDV equations as the source.
        pos=signals[:3]/64.;vel=np.diff(pos,axis=1)/.25;cav=vel[1:];controls=np.diff(cav,axis=1)/.25
        hdv=np.array([np.r_[0.,lfilter([.5],[1.,-.5],v[:-1])] for v in cav]);lead=np.vstack([vel[0],hdv[0]])
        gap=np.column_stack([np.zeros(2),.25*np.cumsum((lead-cav)[:,:-1],axis=1)])
        hgap=np.column_stack([np.zeros(2),.25*np.cumsum((cav-hdv)[:,:-1],axis=1)])
        measured=np.stack((cav[:,:L]+signals[3:5,:L]/64.,hdv[:,:L]+signals[5:7,:L]/64.,gap[:,:L]+signals[7:9,:L]/64.),axis=1)
        ref=np.vstack((vel[0,:L]+signals[9,:L]/64.,measured[0,1]))
        if min(np.min(20+gap),np.min(20+hgap),np.min(20+measured),np.min(20+ref))<=1:raise ValueError('nonphysical speed or spacing')
        return controls[:,:L],ref,measured
    U,E,Y=samples(d['T_i']['1'],'offline');ui,ei,yi=samples(1,'online');features=[];quality=[]
    for k in range(2):
        F=np.vstack((U[k,:-1],E[k,:-1],E[k,1:],Y[k,:,:-1],Y[k,:,1:],U[k,1:]))
        H=np.lib.stride_tricks.sliding_window_view(U[k],6).T
        eig=np.linalg.eigvalsh(H@H.T);ratio=float(np.sqrt(eig[0]/eig[-1]));
        if not ratio>=1e-4 or np.linalg.matrix_rank(F[[0,1,2]]@F[[0,1,2]].T)!=3:raise ValueError('insufficient persistent excitation or affine rank')
        features.append(F);quality.append(ratio)
    return features,ui[:,0],ei[:,0],yi[:,:,0],quality


def full_convoy(d,limit,only=False):
    import base64,zlib,time
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_array
    start=time.monotonic();fs,ui,ei,yi,exc=convoy_records(d);count=fs[0].shape[1];ids=np.arange(count,dtype=np.int32)
    nv=4*count+20;copy=2*count;ybase=4*count;nr=copy+26
    # y contains the ten source Hankel products per subsystem. Components 8 and
    # 9 are the original spacing and input controls. Keeping the other products
    # explicit factors the same PSD quadratic without a dense F.T*F allocation.
    def feature_ids(k):return ybase+10*k+np.arange(10,dtype=np.int32)
    rr=[];cc=[];vv=[]
    def emit(row,col,val):
        a,b=np.broadcast_arrays(row,col);rr.append(a.ravel());cc.append(b.ravel());vv.append(np.broadcast_to(val,a.shape).ravel())
    rhs=np.zeros(nr);obj=np.zeros(nv);lb=np.full(nv,-gp.GRB.INFINITY);ub=np.full(nv,gp.GRB.INFINITY);qd=np.zeros(nv);constant=0.
    for k,F in enumerate(fs):
        gx=k*count+ids;zx=copy+k*count+ids;cx=k*count+ids;ys=feature_ids(k);key=str(k+1)
        emit(cx,gx,1.);emit(cx,zx,-1.)
        for j in range(10):
            row=copy+10*k+j
            # K_i*Y_if*z_i on the upstream side of the original link (50c).
            emit(row,zx if (k,j)==(0,7) else gx,F[j]);emit(row,ys[j],-1.)
        ly=d['lambda_y'][key];qd[gx]=d['lambda_g'][key];qd[ys[3:6]]=ly;qd[ys[6:9]]=[d['omega_v'],d['omega_v'],d['omega_s']];qd[ys[9]]=d['omega_u']
        constant+=ly*float(yi[k]@yi[k]);obj[ys[3:6]]=-2*ly*yi[k]
        lb[ys[8:]]=[d['spacing_error_min'],d['acceleration_min']];ub[ys[8:]]=[d['spacing_error_max'],d['acceleration_max']]
        row=copy+20+2*k;emit(row,ys[0],1.);rhs[row]=ui[k];emit(row+1,ys[1],1.);rhs[row+1]=ei[k]
    emit(copy+24,feature_ids(0)[2],1.);emit(copy+25,feature_ids(1)[2],1.);emit(copy+25,feature_ids(0)[7],-1.)
    mat=coo_array((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc();del rr,cc,vv,fs,F
    qi=np.flatnonzero(qd).astype(np.int32);scale=1024.
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=scale*obj,objcon=scale*constant,lb=lb,ub=ub,qobj_coo=(scale*qd[qi],(qi,qi)),
              rhs=rhs,sense=np.full(nr,b'=',dtype='S1'),constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,obj,qd,lb,ub,qi,rhs
            meta=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,original_variables=4*count+4,original_equalities=2*count+10,excitation_ratios=exc)
            if only:return {'status':'VALIDATED','solver_metadata':meta}
            model.Params.Method=2;model.Params.BarConvTol=1e-11;model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-start));model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('Complete convoy QP did not reach optimum: '+str(model.Status))
            # Read both copies before publication. The lossless output may share
            # the g bytes only when the native doubles agree coordinate by coordinate.
            native=np.asarray(model.getAttr('X'),dtype='<f8');g=native[:copy];z=native[copy:2*copy];y=native[2*copy:].reshape(2,10)
            enc=lambda a:base64.b64encode(zlib.compress(a.tobytes())).decode()
            sol={'encoding':'source_Hankel_columns_binary64','g':enc(g),'z':{'same_as':'g'} if np.array_equal(g,z) else enc(z),'tilde_s':y[:,8].tolist(),'u':y[:,9].tolist()}
            meta.update(raw_status=model.Status,native_runtime=model.Runtime,native_objective_scale=scale)
            return dict(instance_id=d['metadata']['instance_id'],status='OPTIMAL',objective_value=model.ObjVal/scale,variables=sol,solver_metadata=meta,runtime_seconds=model.Runtime,mip_gap=None,error=None)


def main():
    global np, gp, GRB
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact=json.load(fp)
    if compact.get('metadata',{}).get('layout')=='connected_long_record_DeeP':
        res=full_convoy(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(res,fp,separators=(',',':'))
        return 0
    metadata = {
        'solver': 'gurobipy', 'raw_status': None,
        'model': 'Decomposable Cooperative DeeP-LCC, complete equation (50)',
        'source_cost': 'Author-supported diag(omega_v I_(m_i+1),omega_s), exact horizon lift',
        'source_disclosures': [
            'Malformed printed (18) is archived but is not the operative cost.',
            'Reversed V_i arguments in (35) do not replace the complete explicit f_i.',
            'Antecedent slack dimension is inconsistent; no extra slack restriction is imposed.'],
        'objective_encoding': 'Canonical g^T Q_g g + 2 c_g^T g + lambda_y*y_ini^T*y_ini; no half factor',
        'indicator_rewrite': 'Exact finite-cost boxes; identity policy/variable recovery',
        'optimization_performed': False,
        'requested_solver_time_seconds': None, 'consumed_solver_time_seconds': 0.0,
        'solver_time_accounting': 'Wall time strictly inside optimize and computeIIS calls only',
        'status_rechecks': [], 'diagnostics_skipped': [], 'gurobi_calls': [],
        'validation': {}, 'numerical_warnings': []}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    model = None
    environment = None
    budget = None
    capture = None
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as handle:
            raw = json.load(handle, parse_constant=reject_constant, object_pairs_hook=unique_object)
        instance_id = require(raw, 'metadata.instance_id')
        if not isinstance(instance_id, str):
            raise ValidationError('metadata.instance_id must be a string')
        result['instance_id'] = raw['metadata']['instance_id']
        reject_nonfinite_json(raw)
        try:
            requested = float(args.time_limit)
        except (ValueError, OverflowError) as exc:
            raise ValidationError('--time-limit must be a finite positive number') from exc
        if not math.isfinite(requested) or requested <= 0:
            raise ValidationError('--time-limit must be a finite positive number')
        metadata['requested_solver_time_seconds'] = requested
        budget = SolverBudget(requested)

        import numpy as np
        import gurobipy as gp
        from gurobipy import GRB

        metadata['gurobi_version'] = list(gp.gurobi.version())
        metadata['numpy_version'] = np.__version__
        data = validate_instance(raw, metadata['validation'])
        del raw
        environment = gp.Env(empty=True)
        environment.setParam('OutputFlag', 0)
        environment.start()
        model = gp.Model('Decomposable_Cooperative_DeeP_LCC_eq50', env=environment)
        model.Params.OutputFlag = 1
        model.Params.LogToConsole = 0
        model.Params.Threads = 2
        model.Params.TimeLimit = requested
        # No MemLimit/SoftMemLimit is imposed. This model is a continuous QP.
        try:
            model.Params.InfUnbdInfo = 1
        except gp.GurobiError as exc:
            metadata['inf_unbd_info_parameter_error'] = str(exc)
        capture = WarningCapture()
        variables = populate_model(model, data)
        if model.IsMIP:
            model.Params.NodefileStart = 0.5
        metadata['coefficient_statistics'] = coefficient_statistics(model)
        metadata['parameters'] = parameter_metadata(model)
        metadata['raw_status'] = int(model.Status)

        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['objective_value'] = None
            result['variables'] = {}
            result['error'] = None
        else:
            metadata['optimization_performed'] = True
            # The first solve always receives the complete CLI budget.
            model.Params.TimeLimit = requested
            budget.invoke(model, 'optimize_initial', lambda: model.optimize(capture))
            first = status_record(model)
            metadata['raw_status'] = first['raw_status']
            result['status'] = first['status']
            if first['raw_status'] == GRB.INF_OR_UNBD:
                metadata['initial_status'] = first
                remaining = budget.remaining()
                if remaining > 0:
                    recheck = {
                        'reason': 'Distinguish INF_OR_UNBD without changing the mathematical model',
                        'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                        'model_reset': True}
                    metadata['status_rechecks'].append(recheck)
                    model.Params.DualReductions = 0
                    model.Params.TimeLimit = remaining
                    model.reset()
                    try:
                        budget.invoke(model, 'optimize_inf_or_unbd_recheck', lambda: model.optimize(capture))
                    except Exception as exc:
                        recheck.update(status_record(model))
                        recheck['error'] = f'{type(exc).__name__}: {exc}'
                        raise
                    recheck.update(status_record(model))
                else:
                    metadata['diagnostics_skipped'].append({
                        'diagnostic': 'INF_OR_UNBD recheck', 'reason': 'No Gurobi time budget remains'})
            extract_solution(model, variables, result)
            if metadata['raw_status'] == GRB.INFEASIBLE:
                run_iis(model, budget, capture, metadata)
            result['error'] = None
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = f'{type(exc).__name__}: {exc}'
        metadata['exception_traceback'] = traceback.format_exc()
        if model is not None:
            try:
                metadata['raw_status'] = int(model.Status)
                count = optional_attribute(model, 'SolCount')
                if count is not None:
                    metadata['sol_count'] = int(count)
            except Exception as diagnostic_exc:
                metadata['error_status_read_failure'] = str(diagnostic_exc)
    finally:
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            metadata['consumed_solver_time_seconds'] = budget.consumed
            metadata['gurobi_calls'] = budget.calls
        if capture is not None:
            metadata['numerical_warnings'] = capture.records()
            if capture.callback_errors:
                metadata['warning_capture_errors'] = capture.callback_errors
        if model is not None:
            try:
                metadata['parameters'] = parameter_metadata(model)
            except Exception as exc:
                metadata['parameter_read_error'] = str(exc)
            try:
                model.dispose()
            except Exception as exc:
                metadata['model_disposal_error'] = str(exc)
        if environment is not None:
            try:
                environment.dispose()
            except Exception as exc:
                metadata['environment_disposal_error'] = str(exc)

    try:
        output = Path(args.output)
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open('w', encoding='utf-8') as handle:
            json.dump(json_safe(result), handle, indent=2, ensure_ascii=False, allow_nan=False)
            handle.write('\n')
    except Exception as exc:
        print(f'Cannot write output JSON: {type(exc).__name__}: {exc}', file=sys.stderr)
        return 2
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
