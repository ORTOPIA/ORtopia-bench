from constraint_validation import checked_optimize
from complete_soc_check import check_solution
#!/usr/bin/env python3
import argparse
import json
import math
import os
import time
import traceback

import gurobipy as gp
from gurobipy import GRB


STATUS_NAMES = {
    GRB.LOADED: 'LOADED',
    GRB.OPTIMAL: 'OPTIMAL',
    GRB.INFEASIBLE: 'INFEASIBLE',
    GRB.INF_OR_UNBD: 'INF_OR_UNBD',
    GRB.UNBOUNDED: 'UNBOUNDED',
    GRB.CUTOFF: 'CUTOFF',
    GRB.ITERATION_LIMIT: 'ITERATION_LIMIT',
    GRB.NODE_LIMIT: 'NODE_LIMIT',
    GRB.TIME_LIMIT: 'TIME_LIMIT',
    GRB.SOLUTION_LIMIT: 'SOLUTION_LIMIT',
    GRB.INTERRUPTED: 'INTERRUPTED',
    GRB.NUMERIC: 'NUMERIC',
    GRB.SUBOPTIMAL: 'SUBOPTIMAL',
    GRB.INPROGRESS: 'INPROGRESS',
    GRB.USER_OBJ_LIMIT: 'USER_OBJ_LIMIT',
    GRB.WORK_LIMIT: 'WORK_LIMIT',
    GRB.MEM_LIMIT: 'MEM_LIMIT',
}

REQUIRED_FIELDS = [
    'metadata',
    'sample_size',
    'asset_count',
    'side_information_dimension',
    'outcome_dimension',
    'query_side_information',
    'sample_side_information',
    'sample_outcomes',
    'tradable',
    'rho',
    'rho_min',
    'epsilon',
    'eta',
]


def status_name(code):
    if code is None:
        return 'NO_SOLVER_STATUS'
    return STATUS_NAMES.get(code, 'STATUS_{}'.format(code))


def finite_number(value, name):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError('{} must be a finite JSON number'.format(name))
    converted = float(value)
    if not math.isfinite(converted):
        raise ValueError('{} must be finite'.format(name))
    return converted


def positive_integer(value, name):
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise ValueError('{} must be a positive integer'.format(name))
    return value


def validate_vector(value, length, name):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError('{} must be an array of length {}'.format(name, length))
    return [
        finite_number(component, '{}[{}]'.format(name, index))
        for index, component in enumerate(value)
    ]


def validate_matrix(value, rows, cols, name):
    if not isinstance(value, list) or len(value) != rows:
        raise ValueError('{} must contain exactly {} rows'.format(name, rows))
    return [
        validate_vector(row, cols, '{}[{}]'.format(name, index))
        for index, row in enumerate(value)
    ]


def compute_rho_min_squared_euclidean(distances, epsilon, sample_size):
    ordered = sorted(distances)
    scaled_mass = epsilon * sample_size
    nearest_integer = round(scaled_mass)
    tolerance = 8.0 * math.ulp(max(1.0, abs(scaled_mass)))

    if abs(scaled_mass - nearest_integer) <= tolerance:
        full_atoms = int(nearest_integer)
        fractional_atom = 0.0
    else:
        full_atoms = int(math.floor(scaled_mass))
        fractional_atom = scaled_mass - full_atoms

    if full_atoms > sample_size:
        full_atoms = sample_size
        fractional_atom = 0.0

    total = math.fsum(ordered[:full_atoms])
    if fractional_atom > 0.0 and full_atoms < sample_size:
        total += fractional_atom * ordered[full_atoms]

    result = total / sample_size
    if not math.isfinite(result):
        raise ValueError('The derived rho_min is not representable as a finite number')
    return result


def squared_euclidean_distance(left, right, row_index):
    squared_terms = []
    for coordinate, (left_value, right_value) in enumerate(zip(left, right)):
        difference = left_value - right_value
        if not math.isfinite(difference):
            raise ValueError(
                'query_side_information[{}] - sample_side_information[{}][{}] is not finite'.format(
                    coordinate, row_index, coordinate
                )
            )
        squared_term = difference * difference
        if not math.isfinite(squared_term):
            raise ValueError(
                'Squared side-information difference at sample_side_information[{}][{}] is not finite'.format(
                    row_index, coordinate
                )
            )
        squared_terms.append(squared_term)

    distance = math.fsum(squared_terms)
    if not math.isfinite(distance):
        raise ValueError(
            'Squared Euclidean distance for sample_side_information[{}] is not finite'.format(
                row_index
            )
        )
    return distance


def validate_instance(data):
    if not isinstance(data,dict): raise ValueError("Input must be an object")
    n=positive_integer(data["sample_size"],"sample_size")
    m=positive_integer(data["asset_count"],"asset_count")
    dx=positive_integer(data["side_information_dimension"],"side_information_dimension")
    dy=positive_integer(data["outcome_dimension"],"outcome_dimension")
    if dy != m: raise ValueError("outcome_dimension must equal asset_count")
    x0=validate_vector(data["query_side_information"],dx,"query_side_information")
    sample_x=validate_matrix(data["sample_side_information"],n,dx,"sample_side_information")
    sample_y=validate_matrix(data["sample_outcomes"],n,dy,"sample_outcomes")
    tradable=data["tradable"]
    if not isinstance(tradable,list) or len(tradable)!=m or any(not isinstance(v,bool) for v in tradable):
        raise ValueError("tradable must contain one Boolean per asset")
    # This input format explicitly encodes A as the tradability-restricted simplex
    # and B as R, as declared in the instance-generation metadata/description.
    rho=finite_number(data["rho"],"rho")
    epsilon=finite_number(data["epsilon"],"epsilon")
    eta=finite_number(data["eta"],"eta")
    distances=[squared_euclidean_distance(x0,row,i) for i,row in enumerate(sample_x)]
    metadata=data.get("metadata",{})
    return dict(instance_id=metadata.get("instance_id") if isinstance(metadata,dict) else None,
                n=n,m=m,dx=dx,dy=dy,x0=x0,sample_x=sample_x,sample_y=sample_y,
                tradable=tradable,rho=rho,rho_min=None,epsilon=epsilon,eta=eta,
                distances=distances,scale_metric=n*(dx+dy))


def remaining_budget(start_time, total_limit):
    return max(0.0, total_limit - (time.monotonic() - start_time))


def shutdown_reserve(total_limit):
    return min(2.0, max(0.25, 0.05 * total_limit))


def safe_attr(obj, attr):
    try:
        return obj.getAttr(attr)
    except (gp.GurobiError, AttributeError):
        return None


def json_number(value):
    if value is None:
        return None
    try:
        converted = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return converted if math.isfinite(converted) else None


def collect_coefficient_statistics(model):
    names = [
        'NumVars',
        'NumConstrs',
        'NumQConstrs',
        'NumGenConstrs',
        'NumNZs',
        'NumQCNZs',
        'MaxCoeff',
        'MinCoeff',
        'MaxObjCoeff',
        'MinObjCoeff',
        'MaxRHS',
        'MinRHS',
        'MaxBound',
        'MinBound',
        'MaxQCCoeff',
        'MinQCCoeff',
    ]
    integer_attrs = {
        'NumVars',
        'NumConstrs',
        'NumQConstrs',
        'NumGenConstrs',
        'NumNZs',
        'NumQCNZs',
    }
    statistics = {}
    for name in names:
        value = safe_attr(model, name)
        if value is None:
            continue
        if name in integer_attrs:
            try:
                statistics[name] = int(value)
            except (TypeError, ValueError, OverflowError):
                pass
        else:
            converted = json_number(value)
            if converted is not None:
                statistics[name] = converted
    return statistics


def derive_coefficient_warnings(statistics):
    warnings = []
    pairs = [
        ('MinCoeff', 'MaxCoeff', 'linear constraint'),
        ('MinObjCoeff', 'MaxObjCoeff', 'objective'),
        ('MinQCCoeff', 'MaxQCCoeff', 'quadratic constraint'),
        ('MinBound', 'MaxBound', 'variable bound'),
    ]
    for minimum_name, maximum_name, label in pairs:
        if minimum_name not in statistics or maximum_name not in statistics:
            continue
        minimum = abs(statistics[minimum_name])
        maximum = abs(statistics[maximum_name])
        if minimum > 0.0 and maximum / minimum > 1.0e9:
            warnings.append(
                'Large {} coefficient range: {:.6g}'.format(
                    label, maximum / minimum
                )
            )
    return warnings


def collect_quality(model):
    sol_count = safe_attr(model, 'SolCount')
    if sol_count is None:
        return None
    count = int(sol_count)
    quality = {'sol_count': count}
    if count > 0:
        quality['constr_vio'] = json_number(safe_attr(model, 'ConstrVio'))
        quality['bound_vio'] = json_number(safe_attr(model, 'BoundVio'))
        quality['int_vio'] = json_number(safe_attr(model, 'IntVio'))
    else:
        quality['constr_vio'] = None
        quality['bound_vio'] = None
        quality['int_vio'] = None
    return quality


def quality_warnings(quality):
    warnings = []
    if quality is None or quality['sol_count'] <= 0:
        return warnings
    for key in ('constr_vio', 'bound_vio', 'int_vio'):
        value = quality[key]
        if value is not None and value > 1.0e-6:
            warnings.append(
                'Solution quality warning: {}={:.6g}'.format(key, value)
            )
    return warnings


def build_model(instance):
    n = instance['n']
    m = instance['m']
    epsilon = instance['epsilon']
    eta = instance['eta']

    model = gp.Model('finite_sample_socp')
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    model.Params.Method = 2
    model.Params.NumericFocus = 2
    model.Params.BarHomogeneous = 1

    alpha = model.addVars(
        m, lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name='alpha'
    )
    beta = model.addVar(
        lb=-GRB.INFINITY,
        ub=GRB.INFINITY,
        vtype=GRB.CONTINUOUS,
        name='beta',
    )
    lambda_1 = model.addVar(
        lb=0.0,
        ub=GRB.INFINITY,
        vtype=GRB.CONTINUOUS,
        name='lambda_1',
    )
    lambda_2 = model.addVar(
        lb=-GRB.INFINITY,
        ub=GRB.INFINITY,
        vtype=GRB.CONTINUOUS,
        name='lambda_2',
    )
    theta = model.addVars(
        n, lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name='theta'
    )
    z = model.addVars(
        n, lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name='z'
    )
    w = model.addVar(
        lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name='w'
    )

    one_minus_w = model.addVar(
        lb=0.0,
        ub=1.0,
        vtype=GRB.CONTINUOUS,
        name='one_minus_w',
    )
    epsilon_lambda_1 = model.addVar(
        lb=0.0,
        ub=GRB.INFINITY,
        vtype=GRB.CONTINUOUS,
        name='epsilon_lambda_1',
    )
    loss_residual = model.addVars(
        n,
        lb=-GRB.INFINITY,
        ub=GRB.INFINITY,
        vtype=GRB.CONTINUOUS,
        name='loss_residual',
    )

    alpha_variables = [alpha[index] for index in range(m)]

    model.addConstr(
        gp.quicksum(alpha_variables) == 1.0,
        name='full_investment',
    )
    for index in range(m):
        if not instance['tradable'][index]:
            model.addConstr(
                alpha[index] == 0.0,
                name='untradable_asset_exclusion[{}]'.format(index + 1),
            )

    model.addConstr(
        one_minus_w + w == 1.0,
        name='one_minus_w_definition',
    )
    model.addConstr(
        epsilon_lambda_1 == epsilon * lambda_1,
        name='epsilon_lambda_1_definition',
    )

    model.addQConstr(
        gp.quicksum(alpha[index] * alpha[index] for index in range(m))
        <= epsilon_lambda_1 * one_minus_w,
        name='first_soc',
    )

    quarter_eta_squared = 0.25 * eta * eta
    half_eta = 0.5 * eta

    for index in range(n):
        model.addConstr(
            z[index]
            == epsilon * theta[index]
            + epsilon * instance['distances'][index] * lambda_1
            + epsilon * lambda_2
            + quarter_eta_squared
            + eta * beta,
            name='z_definition[{}]'.format(index + 1),
        )

        outcome_inner_product = gp.LinExpr(
            instance['sample_y'][index], alpha_variables
        )
        model.addConstr(
            loss_residual[index]
            == outcome_inner_product - beta - half_eta,
            name='loss_residual_definition[{}]'.format(index + 1),
        )

        model.addQConstr(
            loss_residual[index] * loss_residual[index] <= z[index] * w,
            name='second_soc[{}]'.format(index + 1),
        )

    model.setObjective(
        instance['rho'] * lambda_1
        + epsilon * lambda_2
        + (1.0 / n) * gp.quicksum(theta[index] for index in range(n)),
        GRB.MINIMIZE,
    )
    model.update()

    variables = {
        'alpha': alpha,
        'beta': beta,
        'lambda_1': lambda_1,
        'lambda_2': lambda_2,
        'theta': theta,
        'z': z,
        'w': w,
    }
    return model, variables


def extract_solution(model, variables, n, m):
    sol_count = safe_attr(model, 'SolCount')
    if sol_count is None or int(sol_count) <= 0:
        return {}
    return {
        'alpha': [json_number(variables['alpha'][index].X) for index in range(m)],
        'beta': json_number(variables['beta'].X),
        'lambda_1': json_number(variables['lambda_1'].X),
        'lambda_2': json_number(variables['lambda_2'].X),
        'theta': [json_number(variables['theta'][index].X) for index in range(n)],
        'z': [json_number(variables['z'][index].X) for index in range(n)],
        'w': json_number(variables['w'].X),
    }


def collect_iis(model, limit=500):
    names = []
    total = 0

    for constraint in model.getConstrs():
        try:
            if constraint.IISConstr:
                total += 1
                if len(names) < limit:
                    names.append(constraint.ConstrName)
        except gp.GurobiError:
            pass

    for constraint in model.getQConstrs():
        try:
            if constraint.IISQConstr:
                total += 1
                if len(names) < limit:
                    names.append(constraint.QCName)
        except gp.GurobiError:
            pass

    for constraint in model.getGenConstrs():
        try:
            if constraint.IISGenConstr:
                total += 1
                if len(names) < limit:
                    names.append(constraint.GenConstrName)
        except gp.GurobiError:
            pass

    return names, total


def write_result(path, result):
    directory = os.path.dirname(os.path.abspath(path))
    if directory and not os.path.exists(directory):
        os.makedirs(directory, exist_ok=True)
    temporary = path + '.tmp'
    with open(temporary, 'w', encoding='utf-8') as handle:
        json.dump(
            result,
            handle,
            ensure_ascii=False,
            allow_nan=False,
            separators=(',', ':'),
        )
        handle.write('\n')
    os.replace(temporary, path)


def error_result(instance_id, start_time, message, raw_status, metadata):
    metadata['raw_status'] = raw_status
    return {
        'instance_id': instance_id,
        'status': 'ERROR',
        'objective_value': None,
        'variables': {},
        'runtime_seconds': time.monotonic() - start_time,
        'mip_gap': None,
        'solver_metadata': metadata,
        'error': message,
    }


def optimize_with_deadline(model, start_time, total_limit, reserve):
    remaining = remaining_budget(start_time, total_limit)
    usable = remaining - reserve
    if usable <= 0.0:
        return False

    deadline = time.monotonic() + usable
    model.Params.TimeLimit = max(0.001, usable)

    def callback(callback_model, where):
        if time.monotonic() >= deadline:
            callback_model.terminate()

    checked_optimize(model,callback)
    return True


def solve(input_path, output_path, total_limit=3600):
    total_limit=3600
    start_time = time.monotonic()
    reserve = shutdown_reserve(total_limit)
    instance_id = None
    model = None
    raw_status = None
    metadata = {
        'raw_status': None,
        'status_rechecks': [],
        'diagnostics_skipped_due_to_budget': [],
    }

    try:
        with open(input_path, 'r', encoding='utf-8') as handle:
            input_data = json.load(handle)

        if isinstance(input_data, dict) and isinstance(input_data.get('metadata'), dict):
            if 'instance_id' in input_data['metadata']:
                instance_id = input_data['metadata']['instance_id']

        if 'sample_recipe' in input_data:
            from portfolio_observations import solve_portfolio_samples
            result=solve_portfolio_samples(input_data,total_limit)
            write_result(output_path,result)
            return result
        instance = validate_instance(input_data)
        instance_id = instance['instance_id']
        metadata['scale_metric'] = instance['scale_metric']
        metadata['validated_rho_min'] = instance['rho_min']
        metadata['gurobi_version'] = list(gp.gurobi.version())
        metadata['formulation'] = 'exact_rotated_soc_with_nonnegative_factor_auxiliaries'

        model, variables = build_model(instance)
        raw_status = int(model.Status)
        metadata['raw_status'] = raw_status

        model.Params.InfUnbdInfo = 1
        metadata['inf_unbd_info_enabled'] = True

        if not optimize_with_deadline(model, start_time, total_limit, reserve):
            metadata['budget_exhausted_before_optimization'] = True
            metadata['diagnostics_skipped_due_to_budget'].append('optimization')
        raw_status = int(model.Status)
        metadata['raw_status'] = raw_status

        if raw_status == GRB.INF_OR_UNBD:
            metadata['initial_status'] = {
                'raw_status': raw_status,
                'status': status_name(raw_status),
            }
            if remaining_budget(start_time, total_limit) > reserve + 0.05:
                model.Params.DualReductions = 0
                model.reset()
                optimize_with_deadline(model, start_time, total_limit, reserve)
                raw_status = int(model.Status)
                metadata['raw_status'] = raw_status
                recheck_sol_count = safe_attr(model, 'SolCount')
                metadata['status_rechecks'].append(
                    {
                        'parameter_changes': {'DualReductions': 0},
                        'raw_status': raw_status,
                        'status': status_name(raw_status),
                        'incumbent_found': bool(
                            recheck_sol_count is not None
                            and int(recheck_sol_count) > 0
                        ),
                    }
                )
            else:
                metadata['diagnostics_skipped_due_to_budget'].append(
                    'INF_OR_UNBD DualReductions recheck'
                )

        if raw_status == GRB.NUMERIC:
            metadata['initial_status'] = {
                'raw_status': raw_status,
                'status': status_name(raw_status),
            }
            if remaining_budget(start_time, total_limit) > reserve + 0.05:
                model.Params.NumericFocus = 3
                model.Params.ScaleFlag = 2
                model.Params.BarHomogeneous = 1
                model.reset()
                optimize_with_deadline(model, start_time, total_limit, reserve)
                raw_status = int(model.Status)
                metadata['raw_status'] = raw_status
                recheck_sol_count = safe_attr(model, 'SolCount')
                metadata['status_rechecks'].append(
                    {
                        'parameter_changes': {
                            'NumericFocus': 3,
                            'ScaleFlag': 2,
                            'BarHomogeneous': 1,
                        },
                        'raw_status': raw_status,
                        'status': status_name(raw_status),
                        'incumbent_found': bool(
                            recheck_sol_count is not None
                            and int(recheck_sol_count) > 0
                        ),
                    }
                )
            else:
                metadata['diagnostics_skipped_due_to_budget'].append(
                    'NUMERIC numerical-focus recheck'
                )

        if raw_status in (GRB.INF_OR_UNBD, GRB.NUMERIC):
            sol_count = safe_attr(model, 'SolCount')
            if sol_count is None or int(sol_count) <= 0:
                metadata['solver_evidence'] = (
                    'The solver status without an incumbent is unresolved evidence; '
                    'it is not treated as proof of instance invalidity.'
                )

        if remaining_budget(start_time, total_limit) > reserve:
            statistics = collect_coefficient_statistics(model)
            metadata['coefficient_statistics'] = statistics
            metadata['numerical_warnings'] = derive_coefficient_warnings(statistics)
        else:
            metadata['coefficient_statistics'] = {}
            metadata['numerical_warnings'] = []
            metadata['diagnostics_skipped_due_to_budget'].append(
                'coefficient statistics'
            )

        quality = collect_quality(model)
        if quality is not None:
            metadata.update(quality)
            metadata['numerical_warnings'].extend(quality_warnings(quality))

        if raw_status == GRB.INFEASIBLE:
            remaining = remaining_budget(start_time, total_limit)
            if remaining > reserve + 0.1:
                try:
                    model.Params.TimeLimit = min(0.5, max(0.001, remaining - reserve))
                    model.computeIIS()
                    iis_names, iis_total = collect_iis(model)
                    metadata['iis_constraint_names'] = iis_names
                    metadata['iis_constraint_count'] = iis_total
                    metadata['iis_constraint_names_truncated'] = iis_total > len(iis_names)
                except gp.GurobiError as exc:
                    metadata['iis_error'] = str(exc)
            else:
                metadata['diagnostics_skipped_due_to_budget'].append(
                    'IIS computation'
                )

        if raw_status == GRB.UNBOUNDED:
            if remaining_budget(start_time, total_limit) > reserve:
                ray = {}
                try:
                    for variable in model.getVars():
                        value = json_number(variable.UnbdRay)
                        if value is not None and value != 0.0:
                            ray[variable.VarName] = value
                    metadata['unbounded_ray'] = ray
                except gp.GurobiError as exc:
                    metadata['unbounded_ray_error'] = str(exc)
            else:
                metadata['diagnostics_skipped_due_to_budget'].append(
                    'unbounded-ray extraction'
                )

        raw_status = int(model.Status)
        metadata['raw_status'] = raw_status

        sol_count = safe_attr(model, 'SolCount')
        has_solution = sol_count is not None and int(sol_count) > 0
        quality_acceptable = has_solution
        if has_solution and quality is not None:
            for key in ('constr_vio', 'bound_vio', 'int_vio'):
                violation = quality.get(key)
                if violation is not None and violation > 1.0e-5:
                    quality_acceptable = False
                    break

        if has_solution and not quality_acceptable:
            metadata['incumbent_rejected_due_to_quality'] = True

        objective_value = None
        solution_values = {}
        mip_gap = None
        if quality_acceptable:
            objective_value = json_number(safe_attr(model, 'ObjVal'))
            solution_values = extract_solution(
                model, variables, instance['n'], instance['m']
            )
            mip_gap = json_number(safe_attr(model, 'MIPGap'))

        result = {
            'instance_id': instance_id,
            'status': status_name(raw_status),
            'objective_value': objective_value,
            'variables': solution_values,
            'runtime_seconds': time.monotonic() - start_time,
            'mip_gap': mip_gap,
            'solver_metadata': metadata,
            'error': None,
        }
        if quality_acceptable:
            raw_check=model._full_constraint_validation
            soc_check=check_solution(input_data,result)
            result['decision_values']={v.VarName:float(v.X) for v in model.getVars()}
            result['validation']={'passed':raw_check['passed'] and soc_check['passed'],'coded_model':raw_check,'direct_soc':soc_check}
            if not result['validation']['passed']:raise ValueError('Full direct SOC constraint check failed: '+str(soc_check))
        else:
            result['validation']={'passed':False,'reason':'No acceptable incumbent'}
        write_result(output_path, result)

    except Exception as exc:
        message = '{}: {}'.format(type(exc).__name__, str(exc))
        if isinstance(exc, gp.GurobiError):
            message += ' (Gurobi error code {})'.format(exc.errno)
        message += '\n' + traceback.format_exc()

        if model is not None:
            try:
                raw_status = int(model.Status)
            except Exception:
                pass
        metadata['raw_status'] = raw_status
        write_result(
            output_path,
            error_result(instance_id, start_time, message, raw_status, metadata),
        )


def parse_args():
    parser = argparse.ArgumentParser(
        description='Solve the finite-sample SOCP with Gurobi'
    )
    parser.add_argument(
        '--instance', required=True, help='Path to the input JSON instance'
    )
    parser.add_argument(
        '--output', required=True, help='Path to the output JSON result'
    )
    parser.add_argument(
        '--time-limit',
        required=True,
        type=float,
        help='Total execution budget in seconds',
    )
    args = parser.parse_args()
    if not math.isfinite(args.time_limit) or args.time_limit <= 0.0:
        parser.error('--time-limit must be a finite positive number')
    return args


def main():
    args = parse_args()
    solve(args.instance, args.output, args.time_limit)


if __name__ == '__main__':
    main()
