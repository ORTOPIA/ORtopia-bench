#!/usr/bin/env python3
"""05_solver.py: complete budget-constrained, unit-weight probing execution.

Implements Eq. (7), Algorithm 2, the selected G_(t-1/2) Eq. (8),
conditional Offline DP, and separate optimal-face diagnostics.

The top objective is realized Algorithm-2 reward, NOT a native LP objective.
OPTIMAL on a completed execution describes its required native LP solves;
it does not assert that Algorithm 2 is an optimal online policy.

JSON decimals are read exactly. Probability identities are checked exactly;
derived serialized coefficients are checked with declared numerical tolerances
and recomputed. Gurobi itself uses floating-point arithmetic. Optimal-face
answers are native numerical certificates, not exact-arithmetic LP proofs.

This program accounts for every Gurobi call in this invocation. The supplied
material provides no original-ledger adapter or current charged balance.
Cross-invocation ledger reconciliation therefore remains the host's duty;
this program does not claim that such reconciliation has occurred.
"""
import argparse
import json
import math
import random
import time
import traceback
from decimal import Decimal
from fractions import Fraction

try:
    import gurobipy as gp
    from gurobipy import GRB
    IMPORT_ERROR = None
except Exception as exc:
    gp = None
    GRB = None
    IMPORT_ERROR = exc

NEG = float('-inf')
ABS_TOL = 1e-7
REL_TOL = 1e-9
INPUT_TOL = 1e-10
PAPER_ROOT = '.'
MODEL_SHA256 = '58ab9ef5d27e234792d51ee904cf7388bad152570cb48ff8b5117abfcc406ed1'
SPEC_SHA256 = '3ebdde9aabc3635d8c05b25d4b0eddb0ad2f1fb851790006da305b3a8093522e'


def fail(message):
    raise ValueError(message)


def require(data, path):
    current = data
    prefix = []
    for part in path.split('.'):
        prefix.append(part)
        if not isinstance(current, dict) or part not in current:
            fail('Missing required field: ' + '.'.join(prefix))
        current = current[part]
    return current


def object_value(value, path):
    if not isinstance(value, dict):
        fail(path + ' must be an object')
    return value


def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        fail(path + ' must be an array of length ' + str(length))
    return value


def integer(value, path, minimum=None):
    if type(value) is not int:
        fail(path + ' must be a JSON integer')
    if minimum is not None and value < minimum:
        fail(path + ' must be >= ' + str(minimum))
    return value


def rational(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        fail(path + ' must be a finite JSON number')
    try:
        answer = Fraction(str(value))
        converted = float(answer)
    except (ValueError, OverflowError, ZeroDivisionError):
        fail(path + ' must be finite and representable by the native numeric API')
    if not math.isfinite(converted):
        fail(path + ' is outside the native finite numeric range')
    if answer != 0 and converted == 0:
        fail(path + ' underflows the native numeric API; no coefficient is discarded')
    return answer


def vector(value, length, path):
    return [rational(v, path + '[' + str(i) + ']')
            for i, v in enumerate(array(value, length, path))]


def matrix(value, rows, columns, path):
    return [vector(row, columns, path + '[' + str(i) + ']')
            for i, row in enumerate(array(value, rows, path))]


def probability_vector(value, length, path):
    values = vector(value, length, path)
    if any(v < 0 or v > 1 for v in values):
        fail(path + ' must have entries in [0,1]')
    total = sum(values, Fraction(0))
    if total != 1:
        fail(path + ' must sum exactly to one as serialized; sum=' + str(total)
             + '. No probabilities are renormalized.')
    return values


def approximately(a, b, absolute=ABS_TOL, relative=REL_TOL):
    return abs(float(a) - float(b)) <= absolute + relative * max(abs(float(a)), abs(float(b)))


def derived_equal(actual, expected, path):
    if not approximately(actual, expected, INPUT_TOL, INPUT_TOL):
        fail(path + ' disagrees with its defining expression: supplied='
             + str(actual) + ', derived=' + str(expected))


def counts(public_types, n):
    result = [[0] * n]
    for j in public_types:
        row = result[-1].copy()
        row[j - 1] += 1
        result.append(row)
    return result


def joint_index(execution_sequence, n):
    index = 0
    for j in execution_sequence:
        index = index * n + j - 1
    return index


def validate(data):
    object_value(data, 'input')
    metadata = object_value(require(data, 'metadata'), 'metadata')
    for name in ('instance_id', 'size', 'generator'):
        if not isinstance(require(metadata, name), str):
            fail('metadata.' + name + ' must be a string')
    if metadata['size'] not in ('small', 'medium', 'large'):
        fail('metadata.size must be small, medium, or large')
    integer(require(metadata, 'scale'), 'metadata.scale', 1)
    integer(require(metadata, 'seed'), 'metadata.seed')
    n = integer(require(data, 'n'), 'n', 1)
    m = integer(require(data, 'm'), 'm', 1)
    T = integer(require(data, 'T'), 'T', 1)
    h = integer(require(data, 'B_h'), 'B_h', 0)
    b = integer(require(data, 'B_p'), 'B_p', 0)
    p = probability_vector(require(data, 'p'), n, 'p')
    r = matrix(require(data, 'r'), n, m, 'r')
    raw_q = array(require(data, 'q'), n, 'q')
    q = [probability_vector(row, m, 'q[' + str(j) + ']') for j, row in enumerate(raw_q)]
    for j in range(n):
        if r[j][-1] <= 0 or any(r[j][k] >= r[j][k + 1] for k in range(m - 1)):
            fail('r[' + str(j) + '] must be strictly increasing with a positive last entry')
    w = array(require(data, 'w'), n, 'w')
    for j, value in enumerate(w):
        if integer(value, 'w[' + str(j) + ']') != 1:
            fail('The selected model requires every w_j=1')
    object_value(require(data, 'derived'), 'derived')
    bar_r = [sum((r[j][k] * q[j][k] for k in range(m)), Fraction(0)) for j in range(n)]
    stored_bar = vector(require(data, 'derived.bar_r'), n, 'derived.bar_r')
    forecast = [[t * pj for pj in p] for t in range(1, T + 1)]
    stored_forecast = matrix(require(data, 'derived.expected_Z'), T, n, 'derived.expected_Z')
    for j in range(n):
        derived_equal(stored_bar[j], bar_r[j], 'derived.bar_r[' + str(j) + ']')
    for t in range(T):
        for j in range(n):
            derived_equal(stored_forecast[t][j], forecast[t][j],
                          'derived.expected_Z[' + str(t) + '][' + str(j) + ']')
    for j, coefficient in enumerate(bar_r):
        if not math.isfinite(float(coefficient)) or (coefficient and float(coefficient) == 0):
            fail('Derived bar_r[' + str(j) + '] is not representable without overflow/underflow')
    joint_size = 1
    for _ in range(T):
        joint_size *= n
    law = None
    if 'public_type_law' in data:
        supplied_law = object_value(data['public_type_law'], 'public_type_law')
        kind = require(supplied_law, 'kind')
        if kind == 'independent':
            if set(supplied_law) != {'kind'}:
                fail('Independent public_type_law must have exactly the key kind')
            law = {'kind': 'independent'}
        elif kind == 'joint':
            if set(supplied_law) != {'kind', 'probabilities'}:
                fail('Joint public_type_law must have exactly kind and probabilities')
            probabilities = probability_vector(supplied_law['probabilities'], joint_size,
                                               'public_type_law.probabilities')
            marginals = [[Fraction(0) for _ in range(n)] for _ in range(T)]
            for index, mass in enumerate(probabilities):
                code = index
                for position in range(T - 1, -1, -1):
                    marginals[position][code % n] += mass
                    code //= n
            for position in range(T):
                if marginals[position] != p:
                    fail('Joint public-type law has an incorrect marginal at execution position '
                         + str(position))
            law = {'kind': 'joint', 'probabilities': probabilities}
        else:
            fail('public_type_law.kind must be independent or joint')
    trajectory = None
    if 'trajectory' in data:
        tr = object_value(data['trajectory'], 'trajectory')
        if set(tr) != {'public_type', 'subtype'}:
            fail('trajectory must have exactly public_type and subtype')
        public = array(tr['public_type'], T, 'trajectory.public_type')
        private = array(tr['subtype'], T, 'trajectory.subtype')
        for position in range(T):
            j = integer(public[position], 'trajectory.public_type[' + str(position) + ']', 1)
            k = integer(private[position], 'trajectory.subtype[' + str(position) + ']', 1)
            if j > n or k > m:
                fail('Trajectory label exceeds its index-set cardinality')
            if p[j - 1] == 0 or q[j - 1][k - 1] == 0:
                fail('Trajectory contains an unreachable zero-probability observation')
        if law is not None and law['kind'] == 'joint':
            if law['probabilities'][joint_index(reversed(public), n)] == 0:
                fail('Trajectory public sequence has zero probability under the supplied joint law')
        trajectory = {'public_type': public.copy(), 'subtype': private.copy()}
    elif law is None:
        fail('Complete execution requires trajectory for replay or public_type_law for generation')
    stored_Z = None
    if 'Z' in data['derived']:
        stored_Z = array(data['derived']['Z'], T + 1, 'derived.Z')
        for t, row in enumerate(stored_Z):
            array(row, n, 'derived.Z[' + str(t) + ']')
            for value in row:
                integer(value, 'derived.Z entry', 0)
            if sum(row) != t:
                fail('derived.Z row ' + str(t) + ' must sum to t')
        if trajectory is None:
            fail('Serialized derived.Z requires its defining trajectory.public_type')
        if stored_Z != counts(trajectory['public_type'], n):
            fail('derived.Z disagrees with trajectory.public_type and the time-to-go indexing')
    explicit = None
    if 'lp_call' in data:
        call = object_value(data['lp_call'], 'lp_call')
        explicit = {
            'b_h': integer(require(call, 'b_h'), 'lp_call.b_h', 0),
            'b_p': integer(require(call, 'b_p'), 'lp_call.b_p', 0),
            'z': vector(require(call, 'z'), n, 'lp_call.z')
        }
        if any(value < 0 for value in explicit['z']):
            fail('lp_call.z must be nonnegative')
    return {'n': n, 'm': m, 'T': T, 'B_h': h, 'B_p': b,
            'p': p, 'r': r, 'q': q, 'bar_r': bar_r, 'expected_Z': forecast,
            'metadata': metadata, 'law': law, 'trajectory': trajectory,
            'lp_call': explicit, 'joint_size': joint_size,
            'scale_metric': T * (3 * n + 2 * n * m) + joint_size}


def rational_record(value):
    if value is None:
        return None
    if value == NEG:
        return '-infinity'
    f = Fraction(value)
    try:
        number = float(f)
        if not math.isfinite(number):
            number = None
    except OverflowError:
        number = None
    return {'value': number, 'numerator': str(f.numerator), 'denominator': str(f.denominator)}


def safe_json(value):
    if isinstance(value, Fraction):
        return rational_record(value)
    if isinstance(value, Decimal):
        return rational_record(Fraction(value))
    if isinstance(value, float) and not math.isfinite(value):
        if value == NEG:
            return '-infinity'
        if value == float('inf'):
            return '+infinity'
        raise ValueError('NaN encountered during result serialization')
    if isinstance(value, dict):
        return {str(key): safe_json(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [safe_json(item) for item in value]
    return value


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT')
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == int(code):
            return name
    return 'STATUS_' + str(code)


def attribute(model, name):
    try:
        return model.getAttr(name)
    except (gp.GurobiError, AttributeError):
        return None


def names_and_coefficients(d):
    n, m = d['n'], d['m']
    families = {'a': [], 'p': [], 'r': [], 'ka': [], 'kr': []}
    coefficients = {}
    for family in ('a', 'p', 'r'):
        for j in range(n):
            name = 'x_j' + family + '[' + str(j + 1) + ']'
            families[family].append(name)
            coefficients[name] = float(d['bar_r'][j]) if family == 'a' else 0.0
    for family in ('ka', 'kr'):
        for j in range(n):
            row = []
            for k in range(m):
                name = 'x_j' + family + '[' + str(j + 1) + ',' + str(k + 1) + ']'
                row.append(name)
                coefficients[name] = float(d['r'][j][k]) if family == 'ka' else 0.0
            families[family].append(row)
    return families, coefficients


def pure_compile(d, h, b, z):
    """Independent ordinary-Python compiler of every original Eq. (7) row."""
    names, coefficients = names_and_coefficients(d)
    n, m = d['n'], d['m']
    resource = {name: 1.0 for name in names['a']}
    for row in names['ka']:
        resource.update({name: 1.0 for name in row})
    rows = [
        {'name': 'resource_budget', 'sense': '<', 'rhs': float(h), 'coefficients': resource},
        {'name': 'probing_budget', 'sense': '<', 'rhs': float(b),
         'coefficients': {name: 1.0 for name in names['p']}}
    ]
    for j in range(n):
        rows.append({'name': 'public_type_balance[' + str(j + 1) + ']', 'sense': '=',
                     'rhs': float(z[j]), 'coefficients':
                     {names[f][j]: 1.0 for f in ('a', 'p', 'r')}})
    for j in range(n):
        for k in range(m):
            coeff = {names['ka'][j][k]: 1.0, names['kr'][j][k]: 1.0}
            if d['q'][j][k] != 0:
                coeff[names['p'][j]] = -float(d['q'][j][k])
            rows.append({'name': 'subtype_balance[' + str(j + 1) + ',' + str(k + 1) + ']',
                         'sense': '=', 'rhs': 0.0, 'coefficients': coeff})
    return names, coefficients, rows


def native_rows(model):
    rows = []
    for constraint in model.getConstrs():
        expression = model.getRow(constraint)
        coefficients = {}
        for position in range(expression.size()):
            variable = expression.getVar(position)
            coefficients[variable.VarName] = expression.getCoeff(position)
        rows.append({'name': constraint.ConstrName, 'sense': constraint.Sense,
                     'rhs': constraint.RHS, 'coefficients': coefficients})
    return rows


def coefficient_statistics(model):
    statistics = {}
    for name in ('NumVars', 'NumConstrs', 'NumNZs', 'NumQNZs', 'NumQConstrs',
                 'NumGenConstrs', 'NumIntVars', 'NumBinVars', 'MinCoeff', 'MaxCoeff',
                 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
        value = attribute(model, name)
        if value is not None:
            statistics[name] = value
    return statistics


def build_model(d, h, b, z, face=None):
    if h < 0 or b < 0:
        fail('External/native Eq7 calls require nonnegative budgets; use internal P_ext for empty sets')
    if len(z) != d['n'] or any(value < 0 for value in z):
        fail('Invalid Eq7 arrival-total argument')
    names, objective, expected_rows = pure_compile(d, h, b, z)
    model = gp.Model('paper35_Eq7')
    try:
        model.Params.OutputFlag = 1
        model.Params.LogToConsole = 0
        model.Params.Threads = 2
        model.Params.Method = 1
        model.Params.FeasibilityTol = 1e-9
        model.Params.OptimalityTol = 1e-9
        infunbd_supported = True
        try:
            model.Params.InfUnbdInfo = 1
        except gp.GurobiError:
            infunbd_supported = False
        # MemLimit and SoftMemLimit retain their unlimited defaults.
        variables = {name: model.addVar(lb=0.0, ub=GRB.INFINITY,
                                       vtype=GRB.CONTINUOUS, name=name)
                     for name in objective}
        n, m = d['n'], d['m']
        a = [variables[name] for name in names['a']]
        p = [variables[name] for name in names['p']]
        r = [variables[name] for name in names['r']]
        ka = [[variables[name] for name in row] for row in names['ka']]
        kr = [[variables[name] for name in row] for row in names['kr']]
        original_objective = (gp.quicksum(float(d['r'][j][k]) * ka[j][k]
                                         for j in range(n) for k in range(m))
                              + gp.quicksum(float(d['bar_r'][j]) * a[j] for j in range(n)))
        model.setObjective(original_objective, GRB.MAXIMIZE)
        model.addConstr(gp.quicksum(a) + gp.quicksum(ka[j][k] for j in range(n) for k in range(m))
                        <= h, name='resource_budget')
        model.addConstr(gp.quicksum(p) <= b, name='probing_budget')
        for j in range(n):
            model.addConstr(a[j] + p[j] + r[j] == float(z[j]),
                            name='public_type_balance[' + str(j + 1) + ']')
        for j in range(n):
            for k in range(m):
                model.addConstr(ka[j][k] + kr[j][k] == float(d['q'][j][k]) * p[j],
                                name='subtype_balance[' + str(j + 1) + ',' + str(k + 1) + ']')
        model.update()
        if model.NumVars != 3 * n + 2 * n * m or model.NumConstrs != 2 + n + n * m:
            raise ArithmeticError('Eq7 column/row count mismatch')
        if native_rows(model) != expected_rows:
            raise ArithmeticError('Built Eq7 matrix differs from independent compiler; no altered model is solved')
        for variable in model.getVars():
            if (variable.VType != GRB.CONTINUOUS or variable.LB != 0
                    or variable.UB < GRB.INFINITY or variable.Obj != objective[variable.VarName]):
                raise ArithmeticError('Eq7 variable domain/objective mismatch: ' + variable.VarName)
        witness = {name: 0.0 for name in objective}
        for j, name in enumerate(names['r']):
            witness[name] = float(z[j])
        for row in expected_rows:
            activity = math.fsum(c * witness[name] for name, c in row['coefficients'].items())
            if (row['sense'] == '=' and activity != row['rhs']) or (row['sense'] == '<' and activity > row['rhs']):
                raise ArithmeticError('Reject-all witness compiler check failed')
        if face is not None:
            which, i, k, optimum = face
            model.addConstr(original_objective == optimum, name='optimal_face_original_objective')
            if which == 'accept':
                model.addConstr(a[i] >= 1, name='lemma3_accept_at_least_one')
            elif which == 'reject':
                model.addConstr(r[i] >= 1, name='lemma3_reject_at_least_one')
            elif which in ('probe_accept', 'probe_reject'):
                model.addConstr(p[i] >= 1, name='lemma3_probe_at_least_one')
                selected = ka[i][k] if which == 'probe_accept' else kr[i][k]
                model.addConstr(selected >= 1, name='lemma3_' + which + '_at_least_one')
            else:
                fail('Unknown optimal-face diagnostic')
            model.setObjective(gp.LinExpr(0.0), GRB.MINIMIZE)
            model.update()
            if native_rows(model)[:len(expected_rows)] != expected_rows:
                raise ArithmeticError('An optimal-face diagnostic altered an original Eq7 row')
        return {'model': model, 'names': names, 'objective': objective,
                'original_rows': expected_rows, 'face': face,
                'infunbd_info_enabled': infunbd_supported,
                'matrix': native_rows(model), 'statistics': coefficient_statistics(model)}
    except Exception:
        model.dispose()
        raise


class NativeStop(Exception):
    def __init__(self, message, receipt=None, budget_exhausted=False):
        super().__init__(message)
        self.receipt = receipt
        self.budget_exhausted = budget_exhausted


class Engine:
    def __init__(self, d, limit, metadata):
        self.d = d
        self.limit = limit
        self.used = 0.0
        self.metadata = metadata
        self.trace = metadata['paper35_native_trace']
        self.last = None
        self.cache = {}

    def remaining(self):
        return max(0.0, self.limit - self.used)

    def update_budget(self):
        self.metadata['consumed_solver_time_seconds'] = self.used
        self.metadata['remaining_solver_time_seconds'] = self.remaining()

    def callback(self, warnings):
        def capture(model, where):
            if where == GRB.Callback.MESSAGE:
                message = model.cbGet(GRB.Callback.MSG_STRING).strip()
                lower = message.lower()
                if any(word in lower for word in ('warning', 'numerical', 'ill-condition', 'large matrix',
                                                  'large rhs', 'large objective', 'unscaled', 'quad precision')):
                    if message not in warnings:
                        warnings.append(message)
        return capture

    def snapshot(self, pack, receipt):
        model = pack['model']
        status = int(model.Status)
        count = int(model.SolCount)
        receipt.update({'native_status': status, 'status': status_name(status),
                        'native_solution_count': count, 'variables': {},
                        'objective_value': None, 'primal_row_residuals': [],
                        'quality': {'sol_count': count},
                        'dual_or_global_optimality_evidence': {'raw_status': status,
                                                              'status': status_name(status)}})
        for name in ('Runtime', 'IterCount', 'BarIterCount', 'ObjBound'):
            value = attribute(model, name)
            if value is not None:
                receipt['dual_or_global_optimality_evidence'][name] = value
        if count:
            solution = {variable.VarName: float(variable.X) for variable in model.getVars()}
            if any(not math.isfinite(value) for value in solution.values()):
                raise ArithmeticError('A native incumbent contains nonfinite variable values')
            receipt['variables'] = solution
            receipt['objective_value'] = float(model.ObjVal)
            for output_name, attribute_name in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                value = attribute(model, attribute_name)
                if value is not None:
                    receipt['quality'][output_name] = value
            residuals_ok = True
            for row in pack['matrix']:
                terms = [coefficient * solution[name] for name, coefficient in row['coefficients'].items()]
                activity = math.fsum(terms)
                residual = activity - row['rhs']
                if row['sense'] == '=':
                    violation = abs(residual)
                elif row['sense'] == '<':
                    violation = max(0.0, residual)
                else:
                    violation = max(0.0, -residual)
                tolerance = ABS_TOL + REL_TOL * max(abs(row['rhs']), math.fsum(abs(x) for x in terms))
                residuals_ok = residuals_ok and violation <= tolerance
                receipt['primal_row_residuals'].append({'name': row['name'], 'activity': activity,
                    'rhs': row['rhs'], 'sense': row['sense'], 'residual': residual,
                    'violation': violation, 'check_tolerance': tolerance})
            bound_violation = max([0.0] + [-value for value in solution.values()])
            residuals_ok = residuals_ok and bound_violation <= ABS_TOL
            original_value = math.fsum(coefficient * solution[name]
                                       for name, coefficient in pack['objective'].items())
            native_expression = math.fsum(variable.Obj * solution[variable.VarName]
                                           for variable in model.getVars()) + float(model.ObjCon)
            objective_ok = approximately(native_expression, model.ObjVal)
            if pack['face'] is None:
                objective_ok = objective_ok and approximately(original_value, model.ObjVal)
                upper = float(max(row[-1] for row in self.d['r'])) * min(receipt['budgets']['b_h'], math.fsum(receipt['z']))
                bound_ok = (-ABS_TOL <= original_value <= upper + ABS_TOL + REL_TOL * abs(upper))
            else:
                objective_ok = objective_ok and model.ObjVal == 0.0
                objective_ok = objective_ok and approximately(original_value, pack['face'][3])
                bound_ok = True
            receipt['primal_original_objective'] = original_value
            receipt['native_objective_expression'] = native_expression
            receipt['independent_validation'] = {
                'row_and_bound_residuals_within_tolerance': residuals_ok,
                'native_objective_matches_its_own_expression': objective_ok,
                'original_objective_bound_holds_numerically': bound_ok,
                'maximum_nonnegativity_violation': bound_violation}
            receipt['incumbent_validated'] = residuals_ok and objective_ok and bound_ok
            try:
                duals = {c.ConstrName: float(c.Pi) for c in model.getConstrs()}
                reduced_costs = {v.VarName: float(v.RC) for v in model.getVars()}
                dual_objective = math.fsum(c.Pi * c.RHS for c in model.getConstrs()) + float(model.ObjCon)
                receipt['dual_or_global_optimality_evidence'].update({
                    'dual_multipliers': duals, 'reduced_costs': reduced_costs,
                    'dual_objective': dual_objective,
                    'primal_dual_gap': float(model.ObjVal) - dual_objective})
            except (gp.GurobiError, AttributeError):
                pass
        if status == GRB.INFEASIBLE:
            try:
                receipt['dual_or_global_optimality_evidence']['farkas_dual'] = {
                    c.ConstrName: float(c.FarkasDual) for c in model.getConstrs()}
                receipt['dual_or_global_optimality_evidence']['farkas_proof'] = float(model.FarkasProof)
            except (gp.GurobiError, AttributeError):
                pass

    def optimize_once(self, pack, kind, t, h, b, z, retry_of=None, changes=None):
        if self.remaining() <= 0:
            raise NativeStop('Total Gurobi computation budget exhausted before the next required solve',
                             self.last, True)
        model = pack['model']
        allotted = self.limit if len(self.trace) == 0 else self.remaining()
        model.Params.TimeLimit = allotted
        receipt = {'call_ordinal': len(self.trace), 'kind': kind, 't': t,
                   'budgets': {'b_h': h, 'b_p': b}, 'z': [float(value) for value in z],
                   'objective_kind': 'eq7_original' if pack['face'] is None else 'zero_feasibility',
                   'objective_value': None, 'native_status': None, 'native_solution_count': 0,
                   'variables': {}, 'primal_row_residuals': [],
                   'dual_or_global_optimality_evidence': {},
                   'matrix': pack['matrix'], 'original_objective_coefficients': pack['objective'],
                   'variable_domains': {name: {'type': 'continuous', 'lb': 0.0, 'ub': '+infinity'}
                                        for name in pack['objective']},
                   'coefficient_statistics': pack['statistics'],
                   'parameters': {'TimeLimit': allotted, 'Threads': 2, 'Method': 1,
                                  'FeasibilityTol': 1e-9, 'OptimalityTol': 1e-9,
                                  'InfUnbdInfo': int(pack['infunbd_info_enabled']),
                                  'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited',
                                  'DualReductions': int(model.Params.DualReductions)},
                   'numerical_warnings': [], 'retry_of': retry_of,
                   'parameter_changes': {} if changes is None else changes}
        self.trace.append(receipt)
        self.last = receipt
        started = time.perf_counter()
        try:
            model.optimize(self.callback(receipt['numerical_warnings']))
        except Exception as exc:
            receipt['exception'] = str(exc)
            code = attribute(model, 'Status')
            if code is not None:
                receipt['native_status'] = int(code)
                receipt['status'] = status_name(code)
            raise
        finally:
            duration = time.perf_counter() - started
            self.used += duration
            receipt['charged_gurobi_call_seconds'] = duration
            self.update_budget()
        self.snapshot(pack, receipt)
        return receipt

    def iis(self, pack, receipt):
        if self.remaining() <= 0:
            receipt['iis'] = {'computed': False, 'reason': 'No Gurobi budget remains'}
            return
        model = pack['model']
        model.Params.TimeLimit = self.remaining()
        record = {'call_ordinal': receipt['call_ordinal'], 'time_limit': self.remaining()}
        self.metadata['iis_calls'].append(record)
        started = time.perf_counter()
        try:
            model.computeIIS()
            record['constraint_names'] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
            record['lower_bound_names'] = [v.VarName for v in model.getVars() if v.IISLB]
            record['upper_bound_names'] = [v.VarName for v in model.getVars() if v.IISUB]
            minimal = attribute(model, 'IISMinimal')
            if minimal is not None:
                record['minimal'] = bool(minimal)
            record['computed'] = True
        except Exception as exc:
            record['computed'] = False
            record['error'] = str(exc)
        finally:
            elapsed = time.perf_counter() - started
            self.used += elapsed
            record['charged_gurobi_call_seconds'] = elapsed
            self.update_budget()
        receipt['iis'] = record
        if 'constraint_names' in record:
            self.metadata['iis_constraint_names'].append({'call_ordinal': receipt['call_ordinal'],
                                                         'names': record['constraint_names']})

    def solve(self, kind, t, h, b, z, face=None, prebuilt=None):
        if self.remaining() <= 0:
            if prebuilt is not None:
                prebuilt['model'].dispose()
            raise NativeStop('Total Gurobi budget exhausted', self.last, True)
        pack = build_model(self.d, h, b, z, face) if prebuilt is None else prebuilt
        model = pack['model']
        try:
            receipt = self.optimize_once(pack, kind, t, h, b, z)
            if receipt['native_status'] == GRB.INF_OR_UNBD:
                initial = {'call_ordinal': receipt['call_ordinal'], 'raw_status': receipt['native_status'],
                           'status': receipt['status']}
                if 'initial_status' not in self.metadata:
                    self.metadata['initial_status'] = initial
                if self.remaining() > 0:
                    old_ordinal = receipt['call_ordinal']
                    model.Params.DualReductions = 0
                    model.reset()
                    receipt = self.optimize_once(pack, kind, t, h, b, z,
                                                 retry_of=old_ordinal, changes={'DualReductions': 0})
                    self.metadata['status_rechecks'].append({
                        'initial_call_ordinal': old_ordinal, 'call_ordinal': receipt['call_ordinal'],
                        'parameter_changes': {'DualReductions': 0},
                        'raw_status': receipt['native_status'], 'status': receipt['status'],
                        'incumbent_found': receipt['native_solution_count'] > 0})
                else:
                    self.metadata['status_rechecks'].append({
                        'initial_call_ordinal': receipt['call_ordinal'], 'performed': False,
                        'reason': 'No remaining Gurobi budget'})
            if receipt['native_status'] == GRB.INFEASIBLE:
                self.iis(pack, receipt)
            return receipt
        finally:
            model.dispose()

    def require_optimal(self, receipt):
        if receipt['native_status'] != GRB.OPTIMAL or receipt['native_solution_count'] < 1:
            raise NativeStop('Required original Eq7 optimum was not established; policy/value evaluation stops', receipt)
        if not receipt['incumbent_validated']:
            raise ArithmeticError('Native optimal solution failed independent residual/objective checks at call '
                                  + str(receipt['call_ordinal']))
        return receipt

    def value(self, t, h, b, z):
        if h < 0 or b < 0:
            record = {'t': t, 'budgets': {'b_h': h, 'b_p': b}, 'z': list(z),
                      'value': '-infinity', 'native_call': None,
                      'reason': 'Unchanged nonnegative resource LHS exceeds a negative RHS; feasible set empty'}
            self.metadata['empty_set_continuations'].append(record)
            return NEG, None
        key = (h, b, tuple(z))
        if key not in self.cache:
            receipt = self.require_optimal(self.solve('relaxation_value', t, h, b, z))
            self.cache[key] = (receipt['objective_value'], receipt['call_ordinal'])
        return self.cache[key]


def select_score(scores, priority):
    maximum = max(scores.values())
    # No tolerance enlarges the argmax set and no feasibility override is used.
    return next(action for action in priority if scores[action] == maximum)


def categorical(weights, rng):
    """Exact rational categorical sampling, retaining every positive mass."""
    denominator = 1
    for weight in weights:
        denominator = math.lcm(denominator, weight.denominator)
    integers = [weight.numerator * (denominator // weight.denominator) for weight in weights]
    total = sum(integers)
    if total <= 0:
        fail('Attempt to condition on a zero-probability event')
    draw = rng.randrange(total)
    cumulative = 0
    for index, weight in enumerate(integers):
        cumulative += weight
        if draw < cumulative:
            return index
    raise ArithmeticError('Categorical sampler failed')


class InputStream:
    """Owns unrevealed inputs; the policy accesses only staged methods."""
    def __init__(self, d):
        self.n = d['n']
        self.T = d['T']
        self.p = d['p']
        self.q = d['q']
        self.law = d['law']
        self.replay = d['trajectory']
        self.rng = random.Random(d['metadata']['seed'])
        self.prefix_index = 0
        self.position = 0
        self.pending_j = None
        self.pending_t = None
        self.public = [None] * self.T
        self.private = [None] * self.T

    def reveal_public(self, t):
        if self.pending_j is not None or t != self.T - self.position:
            fail('Invalid public reveal order')
        if self.replay is not None:
            j = self.replay['public_type'][t - 1] - 1
        elif self.law['kind'] == 'independent':
            j = categorical(self.p, self.rng)
        else:
            block = self.n ** (self.T - self.position - 1)
            start = self.prefix_index * self.n * block
            tensor = self.law['probabilities']
            masses = [sum(tensor[start + k * block:start + (k + 1) * block], Fraction(0))
                      for k in range(self.n)]
            j = categorical(masses, self.rng)
        if self.p[j] <= 0:
            fail('Unreachable public observation')
        self.pending_j = j
        self.pending_t = t
        self.public[t - 1] = j + 1
        self.prefix_index = self.prefix_index * self.n + j
        return j

    def reveal_subtype(self, t, first_action):
        if self.pending_j is None or self.pending_t != t or first_action not in ('a', 'p', 'r'):
            fail('Subtype requested before a valid first-stage decision')
        j = self.pending_j
        if self.replay is not None:
            k = self.replay['subtype'][t - 1] - 1
        else:
            k = categorical(self.q[j], self.rng)
        if self.q[j][k] <= 0:
            fail('Unreachable reward observation')
        self.private[t - 1] = k + 1
        self.pending_j = None
        self.pending_t = None
        self.position += 1
        return k


def execute_policy(d, engine, output_variables, first_model):
    stream = InputStream(d)
    names, _ = names_and_coefficients(d)
    h, b = d['B_h'], d['B_p']
    periods = []
    output_variables['algorithm2_periods'] = periods
    rewards = []
    primary_receipts = []
    for t in range(d['T'], 0, -1):
        before_h, before_b = h, b
        receipt = engine.solve('algorithm2_primary', t, h, b, d['expected_Z'][t - 1],
                               prebuilt=first_model if t == d['T'] else None)
        engine.require_optimal(receipt)
        primary_receipts.append(receipt)
        X = receipt['variables']
        j = stream.reveal_public(t)
        first_scores = {action: X[names[action][j]] for action in ('a', 'p', 'r')}
        first = select_score(first_scores, ('r', 'p', 'a'))
        if first == 'a':
            h -= 1
        elif first == 'p':
            b -= 1
        if min(h, b) < 0:
            raise ArithmeticError('Native score argmax generated an illegal first-stage transition; no action override applied')
        half = {'b_h': h, 'b_p': b, 'diamond': first}
        k = stream.reveal_subtype(t, first)
        second = None
        second_scores = None
        realized = Fraction(0)
        if first == 'a':
            realized = d['r'][j][k]
        elif first == 'p':
            second_scores = {'a': X[names['ka'][j][k]], 'r': X[names['kr'][j][k]]}
            second = select_score(second_scores, ('r', 'a'))
            if second == 'a':
                h -= 1
                realized = d['r'][j][k]
        if min(h, b) < 0:
            raise ArithmeticError('Native score argmax generated an illegal second-stage transition; no action override applied')
        record = {'t': t, 'before_budgets': {'b_h': before_h, 'b_p': before_b},
                  'primary_call_ordinal': receipt['call_ordinal'], 'public_type': j + 1, 'subtype': k + 1,
                  'first_action': first, 'first_action_code': {'a': 0, 'p': 1, 'r': 2}[first],
                  'second_action': second,
                  'second_action_code': None if second is None else {'a': 0, 'r': 1}[second],
                  'first_scores': first_scores, 'second_scores': second_scores,
                  'half_stage_state': half, 'first_stage_reward': 0,
                  'after_budgets': {'b_h': h, 'b_p': b}, 'realized_reward': float(realized),
                  'realized_reward_exact': rational_record(realized),
                  'reveals_in_order': [
                      {'event': 'primary_eq7_solved', 'call_ordinal': receipt['call_ordinal']},
                      {'event': 'public_type', 'value': j + 1},
                      {'event': 'first_action', 'value': first},
                      {'event': 'subtype_at_half_stage', 'value': k + 1},
                      {'event': 'second_action', 'value': second},
                      {'event': 'reward_and_transition', 'reward': float(realized)}]}
        periods.append(record)
        rewards.append(realized)
    total = sum(rewards, Fraction(0))
    native_trace_sum = math.fsum(record['realized_reward'] for record in periods)
    if not approximately(float(total), native_trace_sum):
        raise ArithmeticError('Realized reward aggregate disagrees with period trace')
    output_variables.update({'algorithm2_realized_reward': float(total),
                             'algorithm2_realized_reward_exact': rational_record(total),
                             'final_budgets': {'b_h': h, 'b_p': b},
                             'realized_trajectory': {'public_type': stream.public, 'subtype': stream.private}})
    return primary_receipts, stream.public


def offline_dp(d, public):
    """All-action reachable-state DP; no truncation or future subtype inputs."""
    root = (d['T'], d['B_h'], d['B_p'])
    values = {}
    records = {}
    stack = [(root, False)]
    while stack:
        state, expanded = stack.pop()
        if state in values:
            continue
        t, h, b = state
        if t == 0:
            values[state] = Fraction(0)
            records[state] = {'t': 0, 'b_h': h, 'b_p': b, 'value': rational_record(Fraction(0)),
                              'terminal': True}
            continue
        dependencies = [(t - 1, h, b)]
        if h > 0:
            dependencies.append((t - 1, h - 1, b))
        if b > 0:
            dependencies.append((t - 1, h, b - 1))
            if h > 0:
                dependencies.append((t - 1, h - 1, b - 1))
        if not expanded:
            stack.append((state, True))
            for dependency in dependencies:
                if dependency not in values:
                    stack.append((dependency, False))
            continue
        j = public[t - 1] - 1
        action_values = {'r': values[(t - 1, h, b)]}
        if h > 0:
            action_values['a'] = d['bar_r'][j] + values[(t - 1, h - 1, b)]
        half_values = []
        if b > 0:
            probe_value = Fraction(0)
            for k in range(d['m']):
                post = {'r': values[(t - 1, h, b - 1)]}
                if h > 0:
                    post['a'] = d['r'][j][k] + values[(t - 1, h - 1, b - 1)]
                choice = select_score(post, tuple(a for a in ('r', 'a') if a in post))
                half_values.append({'subtype': k + 1, 'probability': rational_record(d['q'][j][k]),
                                    'action_values': {a: rational_record(v) for a, v in post.items()},
                                    'optimal_action': choice, 'value': rational_record(post[choice])})
                if d['q'][j][k] > 0:
                    probe_value += d['q'][j][k] * post[choice]
            action_values['p'] = probe_value
        choice = select_score(action_values, tuple(a for a in ('r', 'p', 'a') if a in action_values))
        values[state] = action_values[choice]
        records[state] = {'t': t, 'b_h': h, 'b_p': b, 'public_type': j + 1,
                          'action_values': {a: rational_record(v) for a, v in action_values.items()},
                          'optimal_action': choice, 'probe_half_stage': half_values,
                          'value': rational_record(values[state])}
    return {'value': rational_record(values[root]),
            'conditioning': 'Entire public sequence; independent reward outcomes integrated using q',
            'arithmetic': 'Exact rational Bellman recursion on serialized decimal primitive data',
            'domain': 'All states reachable from the initial budgets under every feasible action',
            'future_realized_subtypes_used': False,
            'states': [records[state] for state in sorted(records)]}


def weighted_extended(probabilities, values):
    positive = [(float(probability), value) for probability, value in zip(probabilities, values)
                if probability > 0]
    if any(value == NEG for _, value in positive):
        return NEG
    return math.fsum(probability * value for probability, value in positive)


def half_stage_values(d, engine, t, h, b, j, previous_counts):
    base, base_call = engine.value(t - 1, h, b, previous_counts)
    hired, hired_call = engine.value(t - 1, h - 1, b, previous_counts)
    outcomes = []
    for k in range(d['m']):
        reward = float(d['r'][j][k])
        outcomes.append({'subtype': k + 1, 'a': reward + base,
                         'p': max(reward + hired, base), 'r': base})
    return {'residual_budgets': {'b_h': h, 'b_p': b},
            'base_call_ordinal': base_call, 'accept_continuation_call_ordinal': hired_call,
            'outcomes': outcomes}


def face_query(d, engine, t, h, b, z, j, k, optimum):
    tests = []
    for which in ('accept', 'reject', 'probe_accept', 'probe_reject'):
        receipt = engine.solve('optimal_face_' + which, t, h, b, z,
                               face=(which, j, k, optimum))
        if receipt['native_solution_count'] > 0:
            if not receipt['incumbent_validated']:
                raise ArithmeticError('Optimal-face incumbent failed original/equality/threshold residual checks')
            feasible = True
        elif receipt['native_status'] == GRB.INFEASIBLE:
            feasible = False
        else:
            feasible = None
        tests.append({'alternative': which, 'call_ordinal': receipt['call_ordinal'],
                      'raw_status': receipt['native_status'], 'status': receipt['status'],
                      'feasible': feasible})
    if any(test['feasible'] is True for test in tests):
        event = False
    elif all(test['feasible'] is False for test in tests):
        event = True
    else:
        event = None
    return {'subtype': k + 1, 'probability': rational_record(d['q'][j][k]),
            'four_tests': tests, 'exclusion_event': event,
            'certificate_scope': 'Numerical native LP feasibility on the original optimal face'}


def diagnostics(d, engine, public, periods, output_variables):
    Z = counts(public, d['n'])
    output_variables['derived_Z'] = Z
    relaxed = []
    output_variables['relaxed_values'] = relaxed
    for period in periods:
        t = period['t']
        h, b = period['before_budgets']['b_h'], period['before_budgets']['b_p']
        j = period['public_type'] - 1
        phi, phi_call = engine.value(t, h, b, Z[t])
        row = {'t': t, 'before_budgets': {'b_h': h, 'b_p': b},
               'public_type': j + 1, 'first_stage_phi': phi, 'phi_call_ordinal': phi_call,
               'second_stage_information': 'G_(t-1/2)', 'conditional_action_values': {},
               'half_stage_by_first_action': {}, 'optimal_face_events': []}
        relaxed.append(row)
        for action, hh, pp in (('a', h - 1, b), ('p', h, b - 1), ('r', h, b)):
            # These are continuation expressions, not negative-budget physical states.
            branch = half_stage_values(d, engine, t, hh, pp, j, Z[t - 1])
            branch['physical_first_stage_action_feasible'] = hh >= 0 and pp >= 0
            row['half_stage_by_first_action'][action] = branch
            vals = [outcome[action] for outcome in branch['outcomes']]
            row['conditional_action_values'][action] = weighted_extended(d['q'][j], vals)
        best = max(row['conditional_action_values'].values())
        row['maximum_conditional_return'] = best
        row['first_stage_bellman_deficit_without_loss'] = phi - best
        row['chosen_action_deficit_without_loss'] = phi - row['conditional_action_values'][period['first_action']]
        row['realized_half_stage_value'] = row['half_stage_by_first_action'][period['first_action']]['outcomes'][period['subtype'] - 1][period['first_action']]
        row['zero_resource_half_stage_boundary'] = half_stage_values(d, engine, t, 0, b, j, Z[t - 1])
        row['zero_probing_half_stage_boundary'] = half_stage_values(d, engine, t, h, 0, j, Z[t - 1])
        for k in range(d['m']):
            if d['q'][j][k] > 0:
                row['optimal_face_events'].append(face_query(d, engine, t, h, b, Z[t], j, k, phi))
        memberships = [entry['exclusion_event'] for entry in row['optimal_face_events']]
        row['subtype_dependence_at_this_first_stage_information'] = (
            None if any(value is None for value in memberships) else len(set(memberships)) > 1)
        actual = next(entry for entry in row['optimal_face_events'] if entry['subtype'] == period['subtype'])
        row['realized_exclusion_event'] = actual['exclusion_event']
        row['zero_loss_claim_numerical_counterexample_here'] = (
            actual['exclusion_event'] is False and phi - best > ABS_TOL + REL_TOL * abs(phi))
    output_variables['analytical_diagnostic_scope'] = {
        'states': 'Every realized Algorithm2 first-stage state; all positive-probability current subtypes',
        'global_r_phi': {'computed': False, 'value': None,
                        'reason': 'The global state/action maximum is not replaced by a pathwise maximum'},
        'L_B': {'computed': False, 'value': None, 'reason': 'Global r_phi not computed'},
        'unconditional_offline_expectation': {'computed': False, 'value': None},
        'unconditional_algorithm2_expectation': {'computed': False, 'value': None},
        'printed_claims_are_policy_constraints': False}


def source_metadata():
    return {'operative_model_sha256': MODEL_SHA256, 'operative_spec_sha256': SPEC_SHA256,
            'selected_core': 'Complete budget-constrained unit-weight probing RABBI design',
            'selected_second_stage_information': 'G_(t-1/2), original physical pages 18 and 38',
            'archived_conflict': 'Printed Eq8 G_t and alternative conditional-estimate prose are not silently identified',
            'internal_extension': 'Same Eq7 feasible-set supremum; empty set gives -infinity',
            'external_and_physical_budgets': 'Nonnegative integers; no negative-budget physical state',
            'historical_paid_audit_passed': False, 'historical_paid_compatibility_passed': False,
            'current_code_previously_certified': False,
            'formula_sources': [],
            'source_analytical_counterexample': {
                'provenance': 'Supplied canonical source evidence, not a new execution or test',
                'n': 1, 'm': 2, 'T': 2, 'B_h': 1, 'B_p': 2,
                'p': ['1'], 'r': [['-1', '1']], 'q': [['9/10', '1/10']],
                'Eq7_value': '1/5', 'conditional_probe_value': '19/100',
                'conditional_reject_value': '1/10', 'conditional_accept_value': '-4/5',
                'Bellman_deficit': '1/100', 'conditional_Offline_value': '19/100',
                'negative_subtype_exclusion_event': False,
                'positive_subtype_exclusion_event': True,
                'conclusion': 'Printed Lemma3 event is subtype-dependent and zero-loss first-stage monotonicity fails'}}


def reject_duplicates(pairs):
    answer = {}
    for key, value in pairs:
        if key in answer:
            fail('Duplicate JSON key: ' + key)
        answer[key] = value
    return answer


def reject_nonfinite(text):
    fail('Nonfinite JSON number: ' + text)


def probing_arrays(data):
    import numpy as np
    n=data['n'];seed=data['metadata']['seed']
    if (data['T'],data['m'],data['B_h'],data['B_p'])!=(2,2,1,2) or type(n)!=int or n<2 or data['w']!={'constant':1,'cardinality':n}:raise ValueError('invalid unit-weight market')
    if data['reward_law']!={'encoding':'strict_signed_two_point_support_by_public_type','seed':seed} or data['public_type_law']!={'kind':'independent','probability_encoding':'positive_dyadic_counts_v1'}:raise ValueError('invalid distribution law')
    tr=data['trajectory'];jj=tr['public_type'];kk=tr['subtype']
    if len(jj)!=2 or len(kk)!=2 or any(type(x)!=int or not 1<=x<=n for x in jj) or any(x not in (1,2) for x in kk):raise ValueError('invalid positive-mass observations')
    den=1<<(2*n-1).bit_length();i=np.arange(n,dtype=np.int32);counts=den//n+((i+seed)%n < den%n)
    if counts.min()<=0 or int(counts.sum())!=den:raise ValueError('invalid dyadic probabilities')
    tick=((i+seed)%n).astype(float)/den
    return counts.astype(float)/den,np.stack([-2.-tick,4.+3.*tick],axis=1)


def primary_probing_lp(data,t,h,b,limit,only=False):
    import time,base64,zlib
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_array
    start=time.monotonic();p,rewards=probing_arrays(data);n=len(p);i=np.arange(n,dtype=np.int32);rr=np.arange(2*n,dtype=np.int32);z=t*p
    # Source families a,p,r,ka,kr; ka and kr are public-type major, subtype minor.
    a=i;probe=n+i;reject=2*n+i;ka=3*n+rr;kr=5*n+rr;nr=3*n+2;nv=7*n
    rows=np.concatenate([np.zeros(n,dtype=np.int32),np.zeros(2*n,dtype=np.int32),np.ones(n,dtype=np.int32),2+i,2+i,2+i,2+n+rr,2+n+rr,2+n+rr])
    cols=np.concatenate([a,ka,probe,a,probe,reject,ka,kr,np.repeat(probe,2)])
    co=np.ones(len(rows));co[-2*n:]=-.5
    mat=coo_array((co,(rows,cols)),shape=(nr,nv)).tocsc();del rows,cols,co
    obj=np.zeros(nv);obj[a]=rewards.mean(axis=1);obj[ka]=rewards.ravel();rhs=np.zeros(nr);rhs[:2]=[h,b];rhs[2:2+n]=z;sense=np.full(nr,b'=',dtype='S1');sense[:2]=b'<'
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,modelsense=gp.GRB.MAXIMIZE,obj=obj,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,obj,rhs,sense
            zstats={'variables':model.NumVars,'constraints':model.NumConstrs,'nonzeros':model.NumNZs}
            if only:return zstats
            vb=np.full(nv,-1,dtype=np.int32);cb=np.full(nr,-1,dtype=np.int32);cb[:2]=0
            if h>0 and b>=t:
                vb[probe]=0;vb[ka[1::2]]=0;vb[kr[::2]]=0
            elif h==0:
                vb[reject]=0;vb[kr]=0;vb[ka[2*int(np.argmax(rewards[:,1]))+1]]=0;cb[0]=-1
            else:raise ValueError('unreachable online budgets')
            model.setAttr('VBasis',vb);model.setAttr('CBasis',cb);model.Params.Method=0;model.Params.Presolve=0;model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-start));model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('Full Eq. (7) failed to reach optimality: '+str(model.Status))
            primal=np.array(model.getAttr('X'),dtype='<f8');dual=np.array(model.getAttr('Pi'),dtype='<f8')
            pack=lambda x:base64.b64encode(zlib.compress(x.tobytes())).decode()
            return {'t':t,'hire_budget':h,'probe_budget':b,'objective':model.ObjVal,'primal':pack(primal),'dual':pack(dual),
                'statistics':dict(**zstats,raw_status=model.Status,native_runtime=model.Runtime,iterations=model.IterCount)},primal


def projected_observations(data):
    p,rv=probing_arrays(data);tr=data['trajectory'];labels=list(dict.fromkeys(tr['public_type']));ids=[j-1 for j in labels];n=len(ids)
    return labels,dict(n=n,m=2,T=2,B_h=1,B_p=2,p=[Fraction(float(p[j])) for j in ids],q=[[Fraction(1,2)]*2 for _ in ids],r=[[Fraction(float(x)) for x in rv[j]] for j in ids],
        bar_r=[Fraction(float(rv[j].mean())) for j in ids],expected_Z=[[0]*n for _ in range(2)],law={'kind':'independent'},metadata=data['metadata'],
        trajectory={'public_type':[labels.index(j)+1 for j in tr['public_type']],'subtype':tr['subtype']})


def run_market_policy(data,limit,provider):
    started=time.monotonic();labels,d=projected_observations(data);names,_=names_and_coefficients(d);n=data['n'];certs=[]
    class Primary:
        def solve(self,kind,t,h,b,z,prebuilt=None):
            # The public observation is revealed by execute_policy only after this
            # full forecast LP has been solved. z here is the projected placeholder.
            cert,x=provider(t,h,b,max(.001,limit-(time.monotonic()-started)));certs.append(cert);local={}
            for j,jlabel in enumerate(labels):
                i=jlabel-1
                for f,group in enumerate(('a','p','r')):local[names[group][j]]=float(x[f*n+i])
                for f,group in enumerate(('ka','kr')):
                    for k in range(2):local[names[group][j][k]]=float(x[(3+2*f)*n+2*i+k])
            return {'call_ordinal':len(certs)-1,'native_status':2,'native_solution_count':1,'incumbent_validated':True,'variables':local}
        def require_optimal(self,r):return r
    variables={};receipts,public=execute_policy(d,Primary(),variables,None)
    # Conditional on realized counts, every type not observed in the two-period
    # path has z_j=0 and all seven of its original Eq. (7) variables forced zero.
    # The original optimal-face and half-stage Gurobi calls then use these labels.
    metadata={'paper35_native_trace':[],'status_rechecks':[],'iis_calls':[],'iis_constraint_names':[],'empty_set_continuations':[]}
    diag=Engine(d,max(.001,limit-(time.monotonic()-started)),metadata)
    dp=offline_dp(d,public);variables.update(offline_conditional_dp=dp,offline_conditional_value_exact=dp['value'],offline_conditional_value=dp['value']['value'])
    diagnostics(d,diag,public,variables['algorithm2_periods'],variables)
    if any(e['exclusion_event'] is None for row in variables['relaxed_values'] for e in row['optimal_face_events']):raise ValueError('Unresolved source optimal-face diagnostic')
    for rec in variables['algorithm2_periods']+variables['relaxed_values']:
        rec['public_type']=labels[rec['public_type']-1]
    for rec in variables['offline_conditional_dp']['states']:
        if 'public_type' in rec:rec['public_type']=labels[rec['public_type']-1]
    variables['realized_trajectory']['public_type']=[labels[j-1] for j in public]
    variables['derived_Z_label_order']=labels
    stages=[{'kind':r['kind'],'native_status':r['native_status'],'objective':r['objective_value'],'native_runtime':r['charged_gurobi_call_seconds']} for r in metadata['paper35_native_trace']]
    return safe_json(variables),certs,stages


def solve_large_probing(data,limit,only=False):
    started=time.monotonic();limit=float(limit)
    if only:return {'status':'VALIDATED','solver_metadata':primary_probing_lp(data,2,1,2,limit,True)}
    variables,cert,diag=run_market_policy(data,limit,lambda t,h,b,left:primary_probing_lp(data,t,h,b,left))
    stats=[s['statistics'] for s in cert];variables['full_primary_certificates']=cert
    return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=variables['algorithm2_realized_reward'],variables=variables,
        solver_metadata={'variables':stats[0]['variables'],'constraints':stats[0]['constraints'],'raw_status':2,'full_Eq7_primary_calls':stats,'conditional_source_calls':diag,
          'status_scope':'Original Algorithm 2 execution and all required native LPs. The reported objective is its realized reward.','native_runtime':sum(x['native_runtime'] for x in stats+diag)},
        runtime_seconds=time.monotonic()-started,mip_gap=None,error=None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact=json.load(fp)
    if compact.get('metadata',{}).get('layout')=='dyadic_two_outcome_probing':
        res=solve_large_probing(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(res,fp,separators=(',',':'))
        return 0
    started = time.perf_counter()
    metadata = {'raw_status': None, 'paper35_native_trace': [], 'status_rechecks': [],
                'iis_calls': [], 'iis_constraint_names': [], 'empty_set_continuations': [],
                'requested_solver_time_seconds': args.time_limit if math.isfinite(args.time_limit) else None,
                'consumed_solver_time_seconds': 0.0, 'source': source_metadata(),
                'budget_accounting': 'Elapsed time only inside optimize and computeIIS calls; one shared invocation budget',
                'native_ledger_identity': {'paper_root': PAPER_ROOT,
                    'ledger_artifacts': 'artifacts',
                    'original_cumulative_cap_seconds': 3600,
                    'host_cross_invocation_reconciliation': 'REQUIRED_NOT_PERFORMED_BY_THIS_STANDALONE_PROGRAM',
                    'current_historical_balance_supplied': False,
                    'adapter_and_trace_review': 'Must be performed by the host before authorized native dispatch'},
                'numerical_tolerances': {'independent_absolute': ABS_TOL, 'independent_relative': REL_TOL,
                                         'derived_input_absolute_and_relative': INPUT_TOL,
                                         'probability_normalization': 'Exact serialized decimal rational identities',
                                         'argmax': 'Exact equality/comparison of returned native scores'},
                'tie_priority': {'first': ['r', 'p', 'a'], 'second': ['r', 'a'],
                                 'source_prescribed': False, 'restricted_to_actual_argmax': True},
                'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited',
                'top_objective_kind': 'Sum of realized Algorithm2 period rewards',
                'status_scope': 'Sequential execution and required LP computations; not global online policy optimality'}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {},
              'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': metadata, 'error': None}
    engine = None
    first_model = None
    variables = {}
    primary_receipts = []
    policy_complete = False
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            data = json.load(stream, parse_float=Decimal, parse_constant=reject_nonfinite,
                             object_pairs_hook=reject_duplicates)
        result['instance_id'] = require(data, 'metadata.instance_id')
        if not isinstance(result['instance_id'], str):
            result['instance_id'] = None
            fail('metadata.instance_id must be a string')
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            fail('--time-limit must be finite and positive')
        if args.time_limit > 3600:
            fail('--time-limit exceeds the supplied original per-instance cumulative Gurobi cap of 3600 seconds')
        d = validate(data)
        metadata['native_ledger_identity']['instance_id'] = result['instance_id']
        metadata['input_validation'] = {'complete': True, 'joint_tensor_entry_count': d['joint_size'],
                                        'scale_metric': d['scale_metric'],
                                        'probabilities_renormalized': False,
                                        'generation_tiers_imposed_as_model_restrictions': False}
        if IMPORT_ERROR is not None:
            raise RuntimeError('gurobipy import failed: ' + str(IMPORT_ERROR)) from IMPORT_ERROR
        metadata['gurobi_version'] = list(gp.gurobi.version())
        first_model = build_model(d, d['B_h'], d['B_p'], d['expected_Z'][-1])
        metadata['coefficient_statistics'] = first_model['statistics']
        metadata['raw_status'] = int(first_model['model'].Status)
        if args.validate_only:
            metadata['validated_initial_model'] = {'matrix': first_model['matrix'],
                                                   'objective_coefficients': first_model['objective']}
            metadata['construction_scope'] = 'Exact initial Eq7 model; identical compiler instantiated at runtime-derived later budgets'
            if d['lp_call'] is not None:
                call = d['lp_call']
                extra = build_model(d, call['b_h'], call['b_p'], call['z'])
                try:
                    metadata['validated_explicit_lp_model'] = {'matrix': extra['matrix'],
                                                              'coefficient_statistics': extra['statistics']}
                finally:
                    extra['model'].dispose()
            result.update({'status': 'VALIDATED', 'objective_value': None, 'variables': {}, 'error': None})
            metadata['optimize_calls'] = 0
            metadata['complete_policy_executed'] = False
        else:
            engine = Engine(d, args.time_limit, metadata)
            initial_pack = first_model
            first_model = None  # Ownership passes to Engine.solve, which always disposes it.
            primary_receipts, public = execute_policy(d, engine, variables, initial_pack)
            policy_complete = True
            result['objective_value'] = variables['algorithm2_realized_reward']
            metadata['complete_policy_executed'] = True
            metadata['trace_objective_validation'] = {
                'realized_reward_matches_full_period_trace': True,
                'each_native_objective_checked_against_its_own_expression': True,
                'compared_top_reward_to_last_lp_objective': False}
            offline = offline_dp(d, public)
            variables['offline_conditional_value'] = offline['value']['value']
            variables['offline_conditional_value_exact'] = offline['value']
            variables['offline_conditional_dp'] = offline
            diagnostics(d, engine, public, variables['algorithm2_periods'], variables)
            if d['lp_call'] is not None:
                call = d['lp_call']
                receipt = engine.require_optimal(engine.solve('relaxation_value', None,
                    call['b_h'], call['b_p'], call['z']))
                variables['explicit_lp_call'] = {'call_ordinal': receipt['call_ordinal'],
                                                 'objective_value': receipt['objective_value'],
                                                 'variables': receipt['variables']}
            unresolved = [entry for row in variables['relaxed_values'] for entry in row['optimal_face_events']
                          if any(test['feasible'] is None for test in entry['four_tests'])]
            metadata['analytical_queries_resolved'] = not unresolved
            if unresolved:
                unresolved_ordinals = [test['call_ordinal'] for entry in unresolved for test in entry['four_tests']
                                       if test['feasible'] is None]
                terminal = metadata['paper35_native_trace'][unresolved_ordinals[-1]]
                result['status'] = terminal['status']
                metadata['raw_status'] = terminal['native_status']
                metadata['incomplete_reason'] = 'Policy completed; some optimal-face diagnostic queries are unresolved'
            else:
                terminal = primary_receipts[-1]
                result['status'] = terminal['status']
                metadata['raw_status'] = terminal['native_status']
            metadata['status_reference_call_ordinal'] = terminal['call_ordinal']
            metadata.update(terminal['quality'])
            result['variables'] = variables
    except NativeStop as exc:
        receipt = exc.receipt
        if receipt is not None:
            metadata['raw_status'] = receipt['native_status']
            metadata['last_real_native_status'] = receipt['status']
            metadata['status_reference_call_ordinal'] = receipt['call_ordinal']
            if 'quality' in receipt:
                metadata.update(receipt['quality'])
        result['status'] = 'BUDGET_EXHAUSTED' if exc.budget_exhausted else (receipt['status'] if receipt is not None else 'ERROR')
        metadata['incomplete_reason'] = str(exc)
        metadata['complete_policy_executed'] = policy_complete
        metadata['analytical_queries_resolved'] = False
        if policy_complete:
            result['objective_value'] = variables['algorithm2_realized_reward']
        else:
            result['objective_value'] = None
        incumbents = {str(record['call_ordinal']): record['variables']
                      for record in metadata['paper35_native_trace'] if record['native_solution_count'] > 0}
        if incumbents:
            variables['native_incumbents'] = incumbents
            result['variables'] = variables
        else:
            result['variables'] = {}
        result['error'] = None
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = str(exc)
        metadata['exception_type'] = type(exc).__name__
        metadata['exception_traceback'] = traceback.format_exc()
        metadata['complete_policy_executed'] = policy_complete
        metadata['analytical_queries_resolved'] = False
        if engine is not None and engine.last is not None:
            metadata['raw_status'] = engine.last['native_status']
            if 'quality' in engine.last:
                metadata.update(engine.last['quality'])
        incumbents = {str(record['call_ordinal']): record['variables']
                      for record in metadata['paper35_native_trace'] if record['native_solution_count'] > 0}
        if incumbents:
            variables['native_incumbents'] = incumbents
            result['variables'] = variables
        else:
            result['variables'] = {}
        if policy_complete:
            result['objective_value'] = variables['algorithm2_realized_reward']
    finally:
        if first_model is not None:
            first_model['model'].dispose()
        if engine is not None:
            engine.update_budget()
        metadata['optimize_calls'] = len(metadata['paper35_native_trace'])
        metadata['numerical_warnings'] = [
            {'call_ordinal': record['call_ordinal'], 'messages': record['numerical_warnings']}
            for record in metadata['paper35_native_trace'] if record['numerical_warnings']]
        result['runtime_seconds'] = time.perf_counter() - started
        # JSON writing, DP, construction, validation and extraction are not charged to Gurobi.
        with open(args.output, 'w', encoding='utf-8') as stream:
            json.dump(safe_json(result), stream, ensure_ascii=False, allow_nan=False, indent=2)
            stream.write('\n')


if __name__ == '__main__':
    main()
