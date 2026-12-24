#!/usr/bin/env python3
"""05_solver.py: exact response-graph formulation for the registered uniform family.

Canonical model:
    maximize s_FP(r), subject to b_FP(r) <= b, r >= 0;
    p in [L,H], q >= 0;
    realized profit = p*min(q,d) - c*q + r*q;
    expected sales = integral_0^q survival(x,p) dx;
    expected profit = p*expected_sales - (c-r)*q.
The follower globally maximizes expected profit on the complete price interval
and the uncapped nonnegative quantity domain, with smallest-optimum selection.

This implements the supplied ER2/ER3 construction, after independently checking
its applicability to the actual registered input. Write U=A-B*p and h=c-r.
For r>c, profit increases without bound above support, so no finite response
exists. For 0<=r<=c, strict concavity below support and the linear profit tail
give q=U*(1-h/p); at h=0 the smallest optimizer is U. Substitution gives
V(p,h)=(A-B*p)*(p-h)^2/(2*p), with
    2*p^2*V_p=(p-h)*(-2*B*p^2+A*p+A*h).
Because p>h, the unique optimal price is the positive root of
2*B*z^2-A*z-A*h=0 clamped to [L,H]. The additional condition 2*B*z>=A
selects that root, including when h=0. Every encoded point therefore recovers
the original selected policy directly as (r_P,p,q), and every selected policy
extends to these auxiliaries. The sponsor budget never restricts follower
comparisons. No independent quantity cap or printed subsidy cap is added.

The expected-sales graph m=min(q,U), 2*U*S=2*U*m-m^2 is valid for every q>=0.
Fixed-price quantity response is U*(1-(c-r)/p); the endogenous graph implements
this identity at its globally selected price. The three required evaluator
descriptors identify fixed functions, not additional decisions or sampled rows.

Source disclosures: the printed finite response for r>c contradicts the
uncapped original-profit objective and is not implemented. Neither conflicting
hazard-order reading is imposed. Full-cost identities and realized profit are
diagnostics; they do not constrain the sponsor's choice.

Exactness concerns the mathematical formulation. Input decimal tokens are
validated as exact rationals. Gurobi necessarily receives floating-point data
and returns numerical solutions subject to its tolerances. This solver does
not supply minimal-polynomial/isolating-interval solution certificates and does
not represent rounded incumbents as exact algebraic optima. No execution or
successful solve is asserted by this source file.
"""

import argparse
import json
import math
import sys
import time
import traceback
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


class InputError(ValueError):
    pass


def required(data, path):
    value = data
    walked = []
    for key in path.split('.'):
        walked.append(key)
        if not isinstance(value, dict):
            raise InputError('Expected an object before ' + '.'.join(walked))
        if key not in value:
            raise InputError('Missing required field: ' + path)
        value = value[key]
    return value


def object_value(value, path):
    if not isinstance(value, dict):
        raise InputError(path + ' must be an object')
    return value


def rational(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, Decimal)):
        raise InputError(path + ' must be a finite JSON number, excluding booleans')
    if isinstance(value, Decimal) and not value.is_finite():
        raise InputError(path + ' must be finite')
    return Fraction(value)


def rational_record(value):
    return {'numerator': value.numerator, 'denominator': value.denominator}


def integer_field(value, path, minimum=None):
    value = rational(value, path)
    if value.denominator != 1:
        raise InputError(path + ' must be an integer')
    if minimum is not None and value < minimum:
        raise InputError(path + ' must be >= ' + str(minimum))
    return value.numerator


def reject_constant(token):
    raise InputError('Nonfinite JSON number is forbidden: ' + token)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InputError('Duplicate JSON member is ambiguous: ' + key)
        result[key] = value
    return result


def read_instance(path):
    with open(path, 'r', encoding='utf-8-sig') as stream:
        return json.load(stream, parse_float=Decimal, parse_int=int,
                         parse_constant=reject_constant,
                         object_pairs_hook=unique_object)


def validate_instance(data):
    object_value(data, 'root')
    metadata = object_value(required(data, 'metadata'), 'metadata')
    for field in ('instance_id', 'size', 'generator'):
        if not isinstance(required(data, 'metadata.' + field), str):
            raise InputError('metadata.' + field + ' must be a string')
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise InputError('metadata.size must be small, medium, or large')
    integer_field(required(data, 'metadata.scale'), 'metadata.scale', 1)
    integer_field(required(data, 'metadata.seed'), 'metadata.seed')
    object_value(required(data, 'demand'), 'demand')
    derived = object_value(required(data, 'derived'), 'derived')
    selector = required(data, 'demand.definition')
    if selector != 'price_dependent_uniform_0_A_minus_Bp':
        raise InputError('Unsupported demand.definition: ' + repr(selector))
    fields = {'L': 'price_lower', 'H': 'price_upper', 'c': 'marginal_cost',
              'b': 'budget', 'A': 'demand.A', 'B': 'demand.B'}
    values = {key: rational(required(data, path), path)
              for key, path in fields.items()}
    L, H, c, b, A, B = (values[k] for k in ('L', 'H', 'c', 'b', 'A', 'B'))
    checks = [(c > 0, 'marginal_cost > 0'),
              (B > 0, 'demand.B > 0'),
              (L > c, 'price_lower > marginal_cost'),
              (H >= L, 'price_upper >= price_lower'),
              (A > B * H, 'demand.A > demand.B * price_upper'),
              (b >= 0, 'budget >= 0')]
    for valid, description in checks:
        if not valid:
            raise InputError('Registered input family requires ' + description)
    diagnostics = object_value(data['diagnostics'], 'diagnostics') if 'diagnostics' in data else {}
    controls = {}
    for name in ('full_cost_requested', 'realized_profit_requested'):
        value = diagnostics[name] if name in diagnostics else False
        if not isinstance(value, bool):
            raise InputError('diagnostics.' + name + ' must be a boolean')
        controls[name] = value
    identifiers = {
        'F_D': 'uniform_affine_cdf_v1',
        'survival': 'uniform_affine_survival_v1',
        'inverse_survival': 'uniform_affine_inverse_survival_v1',
        'mean_demand': 'uniform_affine_mean_v1',
        'support_upper': 'uniform_affine_support_upper_v1'}
    validated_descriptors = []
    for name, identifier in identifiers.items():
        mandatory = name in ('F_D', 'survival', 'inverse_survival') or controls['full_cost_requested']
        if mandatory or name in derived:
            path = 'derived.' + name
            object_value(required(data, path), path)
            if required(data, path + '.evaluator') != identifier:
                raise InputError(path + '.evaluator must equal ' + identifier)
            coefficients = required(data, path + '.coefficients')
            if not isinstance(coefficients, list) or len(coefficients) != 2:
                raise InputError(path + '.coefficients must be a two-number array [A,B]')
            coefficients = [rational(v, path + '.coefficients[' + str(i) + ']')
                            for i, v in enumerate(coefficients)]
            if coefficients != [A, B]:
                raise InputError(path + '.coefficients must equal [demand.A,demand.B] exactly')
            validated_descriptors.append(path)
    d = None
    if controls['realized_profit_requested'] or 'realized_demand' in diagnostics:
        d = rational(required(data, 'diagnostics.realized_demand'), 'diagnostics.realized_demand')
        if d < 0:
            raise InputError('diagnostics.realized_demand must be nonnegative')
    values.update(controls)
    values['d'] = d
    values['validated_descriptors'] = validated_descriptors
    values['exact_input_numbers'] = {path: rational_record(values[key]) for key, path in fields.items()}
    if d is not None:
        values['exact_input_numbers']['diagnostics.realized_demand'] = rational_record(d)
    return values


class UniformEvaluators:
    """Fixed registered functions, evaluated with exact rational arithmetic."""
    def __init__(self, data):
        self.data = data

    def support(self, p):
        if not self.data['L'] <= p <= self.data['H']:
            raise ValueError('Evaluator price is outside the admissible interval')
        return self.data['A'] - self.data['B'] * p

    def cdf(self, x, p):
        U = self.support(p)
        return min(max(x, Fraction(0)), U) / U

    def survival(self, x, p):
        return 1 - self.cdf(x, p)

    def inverse_survival(self, theta, p):
        if not 0 <= theta <= 1:
            raise ValueError('Inverse-survival argument must belong to [0,1]; no clipping is permitted')
        return self.support(p) * (1 - theta)

    def mean(self, p):
        return self.support(p) / 2

    def sales(self, q, p):
        if q < 0:
            raise ValueError('Expected-sales quantity must be nonnegative')
        U = self.support(p)
        m = min(q, U)
        return m - m * m / (2 * U)

    def fixed_price_quantity(self, r, p):
        if not 0 <= r <= self.data['c']:
            raise ValueError('There is no selected finite response outside 0 <= r <= c')
        return self.inverse_survival((self.data['c'] - r) / p, p)


def solver_number(value, name, gp):
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(name + ' cannot be represented by the Gurobi floating-point interface') from exc
    if not math.isfinite(result) or abs(result) >= gp.GRB.INFINITY:
        raise ValueError(name + ' exceeds the finite numerical range of the Gurobi interface')
    if value != 0 and result == 0:
        raise ValueError(name + ' underflows to zero in the Gurobi interface')
    return result


def construct_model(model, data, gp):
    """ER2 and ER3, with original decision variables and exact graph auxiliaries."""
    G = gp.GRB
    f = {key: solver_number(data[key], key, gp) for key in ('L', 'H', 'c', 'b', 'A', 'B')}
    L, H, c, b, A, B = (f[key] for key in ('L', 'H', 'c', 'b', 'A', 'B'))
    if not (c > 0 and B > 0 and L > c and H >= L and A > B * H):
        raise ValueError('Binary64 conversion loses a strict registered-family inequality; cannot safely encode this instance')
    Umin = solver_number(data['A'] - data['B'] * data['H'], 'minimum support', gp)
    Umax = solver_number(data['A'] - data['B'] * data['L'], 'maximum support', gp)
    twoB = solver_number(2 * data['B'], '2*demand.B', gp)
    r = model.addVar(lb=0, ub=G.INFINITY, vtype=G.CONTINUOUS, name='r_P')
    p = model.addVar(lb=L, ub=H, vtype=G.CONTINUOUS, name='p')
    q = model.addVar(lb=0, ub=G.INFINITY, vtype=G.CONTINUOUS, name='q')
    h = model.addVar(lb=0, ub=G.INFINITY, name='h')
    z = model.addVar(lb=0, ub=G.INFINITY, name='z')
    k = model.addVar(lb=0, ub=G.INFINITY, name='k')
    U = model.addVar(lb=Umin, ub=Umax, name='U')
    theta = model.addVar(lb=0, ub=1, name='theta')
    m = model.addVar(lb=0, ub=G.INFINITY, name='m')
    S = model.addVar(lb=0, ub=G.INFINITY, name='s_FP')
    E = model.addVar(lb=0, ub=G.INFINITY, name='b_FP')
    Phi = model.addVar(lb=-G.INFINITY, ub=G.INFINITY, name='phi')
    model.addConstr(h == c - r, name='finite_response_net_cost')
    model.addConstr(twoB * z >= A, name='price_root_positive_branch')
    model.addQConstr(twoB * z * z - A * z - A * h == 0, name='global_price_response_root')
    model.addGenConstrMax(k, [z], constant=L, name='price_response_lower_endpoint')
    model.addGenConstrMin(p, [k], constant=H, name='price_response_upper_endpoint_and_link')
    model.addConstr(U == A - B * p, name='registered_uniform_support')
    model.addQConstr(p * theta == h, name='inverse_survival_probability_argument')
    model.addQConstr(q == U * (1 - theta), name='selected_quantity_response_and_link')
    model.addGenConstrMin(m, [q, U], name='sales_minimum_full_quantity_domain')
    model.addQConstr(2 * U * S == 2 * U * m - m * m, name='expected_sales_and_induced_consumption')
    model.addQConstr(Phi == p * S - h * q, name='original_firm_expected_profit')
    model.addQConstr(E == r * q, name='induced_purchase_subsidy_expenditure')
    model.addConstr(E <= b, name='sponsor_budget')
    model.setObjective(S, G.MAXIMIZE)
    model.update()


def optional_attr(obj, name):
    try:
        return obj.getAttr(name)
    except Exception:
        return None


def finite_float(value):
    if value is None:
        return None
    value = float(value)
    return value if math.isfinite(value) else None


def status_name(code, gp):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
             'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if hasattr(gp.GRB, name) and int(getattr(gp.GRB, name)) == code:
            return name
    return 'STATUS_' + str(code)


def magnitude_summary(values):
    nonzero = [abs(float(value)) for value in values if value != 0]
    return {'count': len(values), 'nonzero_count': len(nonzero),
            'min_nonzero_abs': min(nonzero) if nonzero else None,
            'max_abs': max(abs(float(v)) for v in values) if values else None}


def model_statistics(model, gp):
    counts = {}
    for name in ('NumVars', 'NumConstrs', 'NumQConstrs', 'NumGenConstrs',
                 'NumSOS', 'NumIntVars', 'NumBinVars', 'NumNZs', 'NumQCNZs', 'IsMIP'):
        value = optional_attr(model, name)
        if value is not None:
            counts[name] = int(value)
    groups = {name: [] for name in ('linear_matrix', 'quadratic_terms',
              'quadratic_linear_terms', 'objective', 'linear_rhs', 'quadratic_rhs',
              'finite_lower_bounds', 'finite_upper_bounds', 'general_constraint_constants')}
    for variable in model.getVars():
        groups['objective'].append(variable.Obj)
        if math.isfinite(variable.LB) and abs(variable.LB) < gp.GRB.INFINITY:
            groups['finite_lower_bounds'].append(variable.LB)
        if math.isfinite(variable.UB) and abs(variable.UB) < gp.GRB.INFINITY:
            groups['finite_upper_bounds'].append(variable.UB)
    for constraint in model.getConstrs():
        row = model.getRow(constraint)
        groups['linear_matrix'].extend(row.getCoeff(i) for i in range(row.size()))
        groups['linear_rhs'].append(constraint.RHS)
    for constraint in model.getQConstrs():
        row = model.getQCRow(constraint)
        groups['quadratic_terms'].extend(row.getCoeff(i) for i in range(row.size()))
        linear = row.getLinExpr()
        groups['quadratic_linear_terms'].extend(linear.getCoeff(i) for i in range(linear.size()))
        groups['quadratic_rhs'].append(constraint.QCRHS)
    for constraint in model.getGenConstrs():
        if constraint.GenConstrType == gp.GRB.GENCONSTR_MAX:
            _, _, constant = model.getGenConstrMax(constraint)
        elif constraint.GenConstrType == gp.GRB.GENCONSTR_MIN:
            _, _, constant = model.getGenConstrMin(constraint)
        else:
            continue
        if math.isfinite(constant) and abs(constant) < gp.GRB.INFINITY:
            groups['general_constraint_constants'].append(constant)
    return {'compiled_counts_before_presolve': counts,
            'coefficient_statistics': {name: magnitude_summary(values) for name, values in groups.items()},
            'coefficient_statistics_scope': 'Original built model, read through documented row, variable, and general-constraint APIs'}


def parameter_snapshot(model, gp):
    result = {}
    for name in ('TimeLimit', 'Threads', 'NodefileStart', 'NonConvex', 'DualReductions',
                 'InfUnbdInfo', 'FeasibilityTol', 'IntFeasibilityTol', 'OptimalityTol',
                 'MIPGap', 'MemLimit', 'SoftMemLimit'):
        try:
            value = getattr(model.Params, name)
        except Exception:
            continue
        if isinstance(value, float) and (not math.isfinite(value) or abs(value) >= gp.GRB.INFINITY):
            result[name] = 'unlimited'
        else:
            result[name] = value
    return result


class SolverMessages:
    def __init__(self, gp):
        self.gp = gp
        self.warnings = []
        self.callback_errors = []
        self.seen = set()

    def callback(self, model, where):
        try:
            if where != self.gp.GRB.Callback.MESSAGE:
                return
            message = model.cbGet(self.gp.GRB.Callback.MSG_STRING)
            for line in message.splitlines():
                lower = line.lower()
                if any(word in lower for word in ('warning', 'numerical', 'ill-conditioned',
                       'large matrix', 'large rhs', 'small coefficient', 'violation exceeds')):
                    if line not in self.seen:
                        self.seen.add(line)
                        self.warnings.append(line)
        except Exception as exc:
            self.callback_errors.append(type(exc).__name__ + ': ' + str(exc))


class SolverBudget:
    """Only time inside optimize/computeIIS consumes the computation budget."""
    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.calls = []

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def invoke(self, operation, model, function):
        entry = {'operation': operation, 'time_limit_seconds': float(model.Params.TimeLimit)}
        self.calls.append(entry)
        started = time.perf_counter()
        try:
            return function()
        except BaseException as exc:
            entry['exception'] = type(exc).__name__ + ': ' + str(exc)
            raise
        finally:
            elapsed = time.perf_counter() - started
            self.consumed += elapsed
            entry['elapsed_seconds'] = elapsed
            if operation == 'optimize':
                raw = optional_attr(model, 'Status')
                entry['raw_status'] = int(raw) if raw is not None else None
                entry['gurobi_runtime_seconds'] = finite_float(optional_attr(model, 'Runtime'))


def capture_solution(model, result, gp):
    raw = int(model.Status)
    name = status_name(raw, gp)
    meta = result['solver_metadata']
    meta['raw_status'] = raw
    meta['final_solver_status'] = name
    result['status'] = name
    count = int(model.SolCount)
    meta['sol_count'] = count
    meta['last_optimization_runtime_seconds'] = finite_float(optional_attr(model, 'Runtime'))
    result['objective_value'] = None
    result['variables'] = {}
    result['mip_gap'] = None
    if count > 0:
        result['objective_value'] = finite_float(model.ObjVal)
        result['variables'] = {variable.VarName: finite_float(variable.X) for variable in model.getVars()}
        result['mip_gap'] = finite_float(optional_attr(model, 'MIPGap'))
        for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            meta[key] = finite_float(optional_attr(model, attr))
    for key, attr in (('objective_bound', 'ObjBound'), ('node_count', 'NodeCount'),
                      ('iteration_count', 'IterCount'), ('barrier_iteration_count', 'BarIterCount')):
        value = optional_attr(model, attr)
        if value is not None:
            meta[key] = finite_float(value)


def collect_iis(model):
    groups = {'linear': [], 'quadratic': [], 'general': []}
    for constraint in model.getConstrs():
        if optional_attr(constraint, 'IISConstr') == 1:
            groups['linear'].append(constraint.ConstrName)
    for constraint in model.getQConstrs():
        if optional_attr(constraint, 'IISQConstr') == 1:
            groups['quadratic'].append(constraint.QCName)
    for constraint in model.getGenConstrs():
        if optional_attr(constraint, 'IISGenConstr') == 1:
            groups['general'].append(constraint.GenConstrName)
    bounds = {'lower': [], 'upper': []}
    for variable in model.getVars():
        if optional_attr(variable, 'IISLB') == 1:
            bounds['lower'].append(variable.VarName)
        if optional_attr(variable, 'IISUB') == 1:
            bounds['upper'].append(variable.VarName)
    minimal = optional_attr(model, 'IISMinimal')
    return {'iis_constraints': groups,
            'iis_constraint_names': groups['linear'] + groups['quadratic'] + groups['general'],
            'iis_variable_bounds': bounds,
            'iis_minimal': bool(minimal) if minimal is not None else None}


def optimize_with_diagnostics(model, result, budget, messages, gp):
    meta = result['solver_metadata']
    model.Params.TimeLimit = budget.requested
    budget.invoke('optimize', model, lambda: model.optimize(messages.callback))
    capture_solution(model, result, gp)
    if meta['raw_status'] == gp.GRB.INF_OR_UNBD:
        meta['initial_status'] = result['status']
        meta['initial_raw_status'] = meta['raw_status']
        remaining = budget.remaining()
        if remaining > 0:
            retry = {'reason': 'Disambiguate INF_OR_UNBD on the unchanged model',
                     'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                     'model_reset': True, 'raw_status': None, 'status': None,
                     'incumbent_found': None}
            meta['status_rechecks'].append(retry)
            try:
                model.Params.DualReductions = 0
                model.reset()
                model.Params.TimeLimit = remaining
                budget.invoke('optimize', model, lambda: model.optimize(messages.callback))
                capture_solution(model, result, gp)
                retry.update(raw_status=meta['raw_status'], status=result['status'],
                             incumbent_found=meta['sol_count'] > 0)
            except Exception:
                retry['error'] = traceback.format_exc()
                raw = optional_attr(model, 'Status')
                if raw is not None:
                    retry['raw_status'] = int(raw)
                    retry['status'] = status_name(int(raw), gp)
                count = optional_attr(model, 'SolCount')
                if count is not None:
                    retry['incumbent_found'] = int(count) > 0
                raise
        else:
            meta['status_recheck_skipped'] = 'No Gurobi computation budget remains'
    if meta['raw_status'] == gp.GRB.INFEASIBLE:
        remaining = budget.remaining()
        if remaining > 0:
            meta['iis_time_limit_seconds'] = remaining
            model.Params.TimeLimit = remaining
            try:
                budget.invoke('computeIIS', model, lambda: model.computeIIS(messages.callback))
            except Exception:
                meta['iis_error'] = traceback.format_exc()
            try:
                meta.update(collect_iis(model))
            except Exception:
                meta['iis_extraction_error'] = traceback.format_exc()
        else:
            meta['iis_skipped'] = 'No Gurobi computation budget remains'


def prepare_diagnostics(data, result):
    info = {}
    if data['full_cost_requested']:
        functions = UniformEvaluators(data)
        p_mu = min(data['H'], max(data['L'], data['A'] / (2 * data['B'])))
        q_mu = functions.support(p_mu)
        exact = {'p_mu': p_mu, 'q_at_full_cost': q_mu,
                 's_at_full_cost': functions.mean(p_mu),
                 'expenditure_at_full_cost': data['c'] * q_mu}
        info['full_cost'] = {'status': 'ANALYTIC_IDENTITY',
                             'scope': 'Boundary diagnostic; does not assign the optimized decisions',
                             'exact_values': {k: rational_record(v) for k, v in exact.items()},
                             'within_sponsor_budget': exact['expenditure_at_full_cost'] <= data['b']}
    if data['realized_profit_requested']:
        info['realized_profit'] = {
            'status': 'PENDING_INCUMBENT_SUPPORT_CHECK',
            'realized_demand_exact': rational_record(data['d']),
            'support_check': 'Deferred until the actual incumbent price is available; no model restriction is added'}
    result['solver_metadata']['diagnostics'] = info


def evaluate_realized_diagnostic(data, result):
    if not data['realized_profit_requested']:
        return
    diagnostic = result['solver_metadata']['diagnostics']['realized_profit']
    if not result['variables']:
        diagnostic['status'] = 'NOT_EVALUATED_NO_INCUMBENT'
        return
    variables = result['variables']
    if any(variables[name] is None for name in ('p', 'q', 'r_P')):
        raise ValueError('The incumbent has nonfinite coordinates; realized profit cannot be evaluated')
    p, q, r = (Fraction.from_float(variables[name]) for name in ('p', 'q', 'r_P'))
    support = data['A'] - data['B'] * p
    diagnostic['evaluated_price'] = variables['p']
    diagnostic['support_upper_exact_at_returned_binary_price'] = rational_record(support)
    diagnostic['scope'] = 'Evaluation at the numerical incumbent, not an algebraic optimal-solution certificate'
    if not 0 <= data['d'] <= support:
        message = ('diagnostics.realized_demand is outside [0,A-B*p] at the returned incumbent price; '
                   'the diagnostic cannot be evaluated as an admissible demand realization. '
                   'The optimization model and incumbent have been retained without modification.')
        diagnostic['status'] = 'OUTSIDE_SUPPORT'
        diagnostic['error'] = message
        raise InputError(message)
    ell = min(q, data['d'])
    profit = p * ell - data['c'] * q + r * q
    diagnostic.update(status='EVALUATED', realized_sales=float(ell), realized_profit=float(profit))


def write_result(path, result):
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open('w', encoding='utf-8') as stream:
        json.dump(result, stream, indent=2, ensure_ascii=False, allow_nan=False)
        stream.write('\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', type=float, required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    import time as _wall
    _started=_wall.monotonic()
    meta = {
        'raw_status': None, 'status_rechecks': [],
        'selected_formulation': 'Original-profit selected finite-best-response graph, ER2/ER3',
        'input_family': 'price_dependent_uniform_0_A_minus_Bp',
        'original_variables': 3,
        'size_axis': 'parameter_stratum',
        'structural_size_claim': 'Three original continuous decisions; labels do not indicate increasing structural size',
        'source_disclosures': [
            'The printed finite response beyond full cost conflicts with uncapped original profit; that extension is not implemented.',
            'Neither disputed hazard-order reading is imposed as a feasibility condition.',
            'No quantity cap, price or subsidy mesh, budget restriction on follower comparisons, or sampled demand approximation is used.'],
        'solution_representation': 'Gurobi numerical incumbent values, subject to solver tolerances',
        'exact_algebraic_solution_certificates': False,
        'exactness_scope': 'Exact mathematical response-graph rewrite; exact rational input validation; floating-point solver arithmetic',
        'requested_solver_time_seconds': args.time_limit if math.isfinite(args.time_limit) else None,
        'consumed_solver_time_seconds': 0.0,
        'solver_time_accounting': 'Wall time inside optimize and computeIIS calls only; no input, construction, extraction, or writing time is charged',
        'gurobi_calls': []}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': meta, 'error': None}
    model = None
    environment = None
    gp = None
    budget = None
    messages = None
    optimized = False
    try:
        data = read_instance(args.instance)
        instance_id = required(data, 'metadata.instance_id')
        if not isinstance(instance_id, str):
            raise InputError('metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise InputError('--time-limit must be a positive finite number of seconds')
        spec = validate_instance(data)
        meta['validated_descriptors'] = spec['validated_descriptors']
        meta['exact_input_numbers'] = spec['exact_input_numbers']
        prepare_diagnostics(spec, result)
        import gurobipy as gp
        meta['gurobi_version'] = list(gp.gurobi.version())
        environment = gp.Env(empty=True)
        environment.setParam('LogToConsole', 0)
        environment.start()
        model = gp.Model('FP_purchase_subsidy_endogenous_uniform', env=environment)
        model.Params.NonConvex = 2
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.OutputFlag = 1
        model.Params.LogToConsole = 0
        model.Params.TimeLimit = args.time_limit
        # MemLimit and SoftMemLimit deliberately retain unlimited defaults.
        try:
            model.Params.InfUnbdInfo = 1
        except gp.GurobiError as exc:
            meta['inf_unbd_info_unavailable'] = type(exc).__name__ + ': ' + str(exc)
        construct_model(model, spec, gp)
        meta['raw_status'] = int(model.Status)
        meta.update(model_statistics(model, gp))
        meta['initial_parameters'] = parameter_snapshot(model, gp)
        messages = SolverMessages(gp)
        meta['numerical_warnings'] = messages.warnings
        meta['message_callback_errors'] = messages.callback_errors
        meta['warning_capture_scope'] = 'Gurobi MESSAGE callbacks during solver calls; available incumbent quality attributes are also reported'
        budget = SolverBudget(args.time_limit)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            meta['validation_scope'] = 'Complete input validation and model construction; no optimization. Requested realized-demand support is checked only when a solution price exists.'
        else:
            optimized = True
            optimize_with_diagnostics(model, result, budget, messages, gp)
            evaluate_realized_diagnostic(spec, result)
    except (Exception, KeyboardInterrupt) as exc:
        full_error = traceback.format_exc()
        # Preserve a returned incumbent and raw solver status even when a later
        # diagnostic or result-processing operation fails.
        if model is not None and gp is not None:
            raw = optional_attr(model, 'Status')
            if meta['raw_status'] is None and raw is not None:
                meta['raw_status'] = int(raw)
            count = optional_attr(model, 'SolCount')
            if optimized and count is not None and int(count) > 0 and not result['variables']:
                try:
                    capture_solution(model, result, gp)
                except Exception:
                    meta['incumbent_recovery_error'] = traceback.format_exc()
            if raw is not None:
                meta['model_status_at_error'] = {'raw_status': int(raw), 'status': status_name(int(raw), gp)}
        result['status'] = 'ERROR'
        result['error'] = full_error if full_error else type(exc).__name__ + ': ' + str(exc)
    finally:
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            meta['consumed_solver_time_seconds'] = budget.consumed
            meta['remaining_solver_time_seconds'] = budget.remaining()
            meta['gurobi_calls'] = budget.calls
        if model is not None and gp is not None:
            try:
                meta['final_parameters'] = parameter_snapshot(model, gp)
            except Exception:
                meta['parameter_extraction_error'] = traceback.format_exc()
        # Save the actual result before resource disposal; disposal must not
        # replace a returned solver status or prevent normal output writing.
        try:
            if result.get('status') in ('OPTIMAL','TIME_LIMIT') and 'latent_market' in data['metadata']:
                import sys as _sys
                _sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
                from market_states import add_ledger
                add_ledger(data,result,9,args.time_limit-(_wall.monotonic()-_started))
            write_result(args.output, result)
        finally:
            if model is not None:
                try:
                    model.dispose()
                except Exception as exc:
                    print('Gurobi model disposal error: ' + str(exc), file=sys.stderr)
            if environment is not None:
                try:
                    environment.dispose()
                except Exception as exc:
                    print('Gurobi environment disposal error: ' + str(exc), file=sys.stderr)
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
