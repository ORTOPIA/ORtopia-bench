#!/usr/bin/env python3
"""Exact rectangular-coordinate AC optimal power flow using Gurobi.

CLI: --instance PATH --output PATH --time-limit SECONDS [--validate-only]
The complete canonical QCQP is implemented directly. W, D, and N are
expressions, not additional decision variables. Finite variable bounds are
redundant consequences of the retained voltage, thermal and generation rows;
no reference-angle constraint or topology assumption is introduced.
"""

import argparse
import json
import math
import multiprocessing as mp
import os
import sys
import tempfile
import time

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


BUS_FIELDS = (
    'bus_active_demand', 'bus_reactive_demand', 'bus_shunt_g',
    'bus_shunt_h', 'voltage_magnitude_lower', 'voltage_magnitude_upper',
)
GEN_FIELDS = (
    'active_generation_lower', 'active_generation_upper',
    'reactive_generation_lower', 'reactive_generation_upper',
    'generation_cost_quadratic', 'generation_cost_linear',
    'generation_cost_constant',
)
BRANCH_FIELDS = (
    'branch_G', 'branch_B', 'branch_thermal_limit',
    'branch_angle_coefficient_lower', 'branch_angle_coefficient_upper',
)
ENDPOINT_FIELDS = ('branch_first_endpoint', 'branch_second_endpoint')


def field(data, path):
    value = data
    for part in path.split('.'):
        if not isinstance(value, dict) or part not in value:
            raise ValueError('Missing required JSON field: ' + path)
        value = value[part]
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate JSON object key: ' + repr(key))
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError('Nonfinite JSON numeric constant: ' + value)


def load_json(path):
    with open(path, 'r', encoding='utf-8') as stream:
        return json.load(stream, object_pairs_hook=unique_object,
                         parse_constant=reject_constant)


def atomic_json(path, result):
    temporary = path + '.tmp.' + str(os.getpid())
    try:
        with open(temporary, 'w', encoding='utf-8') as stream:
            json.dump(result, stream, ensure_ascii=True, allow_nan=False,
                      separators=(',', ':'))
            stream.write('\n')
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def blank_result():
    return {
        'instance_id': None,
        'status': 'ERROR',
        'objective_value': None,
        'variables': {},
        'runtime_seconds': None,
        'mip_gap': None,
        'solver_metadata': {
            'raw_status': None,
            'formulation': 'Exact canonical continuous nonconvex QCQP',
            'formulation_choice': (
                'No experimental specialization is specified; implement the '
                'complete canonical QCQP directly with NonConvex=2.'
            ),
            'status_rechecks': [],
            'diagnostics_skipped_due_to_budget': [],
            'numerical_warnings': [],
        },
        'error': 'Execution has not completed.',
    }


def number(value, location):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(location + ' must be a finite JSON number')
    try:
        converted = float(value)
    except (ValueError, OverflowError) as exc:
        raise ValueError(location + ' is not representable as a finite double') from exc
    if not math.isfinite(converted):
        raise ValueError(location + ' must be finite and representable as a double')
    return converted


def square(value, location):
    result = value * value
    if not math.isfinite(result) or (value != 0.0 and result == 0.0):
        raise ValueError('Cannot faithfully represent the square of ' + location +
                         ' in Gurobi double precision; no approximation was used')
    return result


def validate(data):
    if not isinstance(data, dict):
        raise ValueError('The instance JSON root must be an object')
    metadata = field(data, 'metadata')
    if not isinstance(metadata, dict):
        raise ValueError('metadata must be an object')
    for key in ('instance_id', 'size', 'generator'):
        if not isinstance(field(data, 'metadata.' + key), str):
            raise ValueError('metadata.' + key + ' must be a string')
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    for key in ('scale', 'seed'):
        value = field(data, 'metadata.' + key)
        if isinstance(value, bool) or not isinstance(value, int):
            raise ValueError('metadata.' + key + ' must be an integer')
    if metadata['scale'] < 1:
        raise ValueError('metadata.scale must be at least 1')

    sets = {}
    for name in ('B', 'U', 'L'):
        values = field(data, name)
        if not isinstance(values, list) or any(not isinstance(x, str) for x in values):
            raise ValueError(name + ' must be an array of unique string identifiers')
        if len(values) != len(set(values)):
            raise ValueError(name + ' contains duplicate identifiers')
        sets[name] = values
    bus_set = set(sets['B'])
    if not set(sets['U']).issubset(bus_set):
        raise ValueError('U must be a subset of B')

    coefficients = {}
    for fields, index_name in ((BUS_FIELDS, 'B'), (GEN_FIELDS, 'U'),
                               (BRANCH_FIELDS + ENDPOINT_FIELDS, 'L')):
        expected = set(sets[index_name])
        for name in fields:
            values = field(data, name)
            if not isinstance(values, dict):
                raise ValueError(name + ' must be an object')
            actual = set(values)
            if actual != expected:
                raise ValueError(name + ': keys must equal ' + index_name +
                                 '; missing=' + repr(sorted(expected - actual)) +
                                 '; extra=' + repr(sorted(actual - expected)))
            if name in ENDPOINT_FIELDS:
                for branch, endpoint in values.items():
                    if not isinstance(endpoint, str) or endpoint not in bus_set:
                        raise ValueError(name + '[' + repr(branch) + '] must belong to B')
                coefficients[name] = dict(values)
            else:
                coefficients[name] = {
                    key: number(value, name + '[' + repr(key) + ']')
                    for key, value in values.items()
                }
    for key, value in coefficients['generation_cost_quadratic'].items():
        if value < 0:
            raise ValueError('generation_cost_quadratic[' + repr(key) + '] must be nonnegative')
    squared = {}
    for name in ('voltage_magnitude_lower', 'voltage_magnitude_upper',
                 'branch_thermal_limit'):
        squared[name] = {
            key: square(value, name + '[' + repr(key) + ']')
            for key, value in coefficients[name].items()
        }
    # Negative or reversed limits are not input errors. Their canonical
    # inequalities, including the specified squares, remain authoritative.
    return sets, coefficients, squared


def worker(data, checkpoint, started, deadline, reserve, validate_only, certified_start=None):
    result = blank_result()
    meta = result['solver_metadata']
    model = None
    environment = None
    gp = None
    phase = 'reading_instance_metadata'

    def remaining():
        return deadline - time.monotonic() - reserve

    def require_budget():
        if remaining() <= 0:
            raise TimeoutError('Total execution budget exhausted during ' + phase)

    def save():
        result['runtime_seconds'] = time.monotonic() - started
        meta['phase'] = phase
        atomic_json(checkpoint, result)

    def optional_budget(label):
        if remaining() <= 0.05:
            if label not in meta['diagnostics_skipped_due_to_budget']:
                meta['diagnostics_skipped_due_to_budget'].append(label)
            return False
        return True

    def attr(name):
        try:
            value = model.getAttr(name)
            if isinstance(value, float) and not math.isfinite(value):
                return None
            return value
        except (gp.GurobiError, AttributeError):
            return None

    def status_name(code):
        names = (
            'LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
            'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
            'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
            'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
            'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE',
        )
        for name in names:
            if getattr(gp.GRB, name, None) == code:
                return name
        return 'STATUS_' + str(code)

    def callback(m, where):
        try:
            if where == gp.GRB.Callback.MESSAGE:
                message = m.cbGet(gp.GRB.Callback.MSG_STRING).strip()
                lower = message.lower()
                if any(token in lower for token in (
                    'warning', 'numerical', 'ill-condition', 'large coefficient',
                    'large matrix', 'large rhs', 'large bound', 'unscaled',
                    'very small', 'large objective',
                )) and message not in meta['numerical_warnings']:
                    meta['numerical_warnings'].append(message)
        except Exception as exc:
            meta['callback_error'] = type(exc).__name__ + ': ' + str(exc)
            m.terminate()

    try:
        # The identity is taken exclusively from the required nested field.
        instance_id = data["metadata"]["instance_id"]
        result["instance_id"] = instance_id
        save()
        phase = 'validating_instance'
        sets, c, squared = validate(data)
        B, U, L = sets['B'], sets['U'], sets['L']
        meta['index_order'] = sets
        meta['scale_metric'] = len(B) + len(L)
        require_budget()
        phase = 'initializing_gurobi'
        import gurobipy as gp
        meta['gurobi_version'] = list(gp.gurobi.version())
        environment = gp.Env(empty=True)
        environment.setParam('LogToConsole', 0)
        environment.start()
        require_budget()
        model = gp.Model('rectangular_coordinate_ac_opf', env=environment)
        model.Params.NonConvex = 2
        model.Params.Threads = 2
        # A TIME_LIMIT incumbent may otherwise violate an original quadratic
        # row despite the internal disaggregated subproblem tolerances. Keep
        # the independent 1e-5 acceptance check unchanged and solve tighter.
        model.Params.FeasibilityTol = 1e-8
        model.Params.NumericFocus = 3
        model.Params.LogToConsole = 1
        model.Params.OutputFlag = 1
        meta['parameters'] = {'NonConvex': 2, 'Threads': 2,
                              'FeasibilityTol': 1e-8, 'NumericFocus': 3,
                              'LogToConsole': 1, 'OutputFlag': 1}
        model.Params.InfUnbdInfo = 1
        meta['parameters']['InfUnbdInfo'] = 1

        phase = 'constructing_exact_model'
        variables = {}
        for family, indices in (('pg', U), ('qg', U), ('e', B), ('f', B), ('p', L), ('q', L)):
            family_vars = {}
            for i, key in enumerate(indices):
                require_budget()
                # These are implied bounds, not new operating constraints:
                # e^2+f^2 <= Vmax^2 gives |e|,|f| <= |Vmax|;
                # p^2+q^2 <= dmax^2 gives |p|,|q| <= |dmax|.
                # Generation limits also remain as their original rows.
                if family in ('e', 'f'):
                    bound = abs(c['voltage_magnitude_upper'][key])
                    lower, upper = -bound, bound
                elif family in ('p', 'q'):
                    bound = abs(c['branch_thermal_limit'][key])
                    lower, upper = -bound, bound
                else:
                    prefix = 'active' if family == 'pg' else 'reactive'
                    lower = c[prefix + '_generation_lower'][key]
                    upper = c[prefix + '_generation_upper'][key]
                family_vars[key] = model.addVar(
                    lb=lower, ub=upper,
                    vtype=gp.GRB.CONTINUOUS, name=family + '[' + str(i) + ']')
            variables[family] = family_vars
        pg, qg = variables['pg'], variables['qg']
        e, f, p, q = (variables[x] for x in ('e', 'f', 'p', 'q'))
        W = {k: e[k] * e[k] + f[k] * f[k] for k in B}
        outgoing = {k: [] for k in B}
        for a in L:
            outgoing[c['branch_first_endpoint'][a]].append(a)

        objective = gp.QuadExpr()
        for k in U:
            require_budget()
            objective += (c['generation_cost_quadratic'][k] * pg[k] * pg[k]
                          + c['generation_cost_linear'][k] * pg[k]
                          + c['generation_cost_constant'][k])
        model.setObjective(objective, gp.GRB.MINIMIZE)

        for i, k in enumerate(B):
            require_budget()
            tag = '[' + str(i) + ']'
            P = pg[k] if k in pg else 0.0
            Q = qg[k] if k in qg else 0.0
            active = (c['bus_shunt_g'][k] * W[k]
                      + gp.quicksum(p[a] for a in outgoing[k]) - P)
            reactive = (-c['bus_shunt_h'][k] * W[k]
                        + gp.quicksum(q[a] for a in outgoing[k]) - Q)
            model.addQConstr(active == -c['bus_active_demand'][k],
                             name='active_nodal_balance' + tag)
            model.addQConstr(reactive == -c['bus_reactive_demand'][k],
                             name='reactive_nodal_balance' + tag)
            model.addQConstr(W[k] >= squared['voltage_magnitude_lower'][k],
                             name='voltage_magnitude_lower' + tag)
            model.addQConstr(W[k] <= squared['voltage_magnitude_upper'][k],
                             name='voltage_magnitude_upper' + tag)

        for i, k in enumerate(U):
            require_budget()
            tag = '[' + str(i) + ']'
            model.addConstr(pg[k] >= c['active_generation_lower'][k],
                            name='active_generation_lower' + tag)
            model.addConstr(pg[k] <= c['active_generation_upper'][k],
                            name='active_generation_upper' + tag)
            model.addConstr(qg[k] >= c['reactive_generation_lower'][k],
                            name='reactive_generation_lower' + tag)
            model.addConstr(qg[k] <= c['reactive_generation_upper'][k],
                            name='reactive_generation_upper' + tag)

        for i, a in enumerate(L):
            require_budget()
            tag = '[' + str(i) + ']'
            k, ell = c['branch_first_endpoint'][a], c['branch_second_endpoint'][a]
            if k == ell:
                # Preserve the exact self-loop simplification. No constraint
                # is omitted: D=W, N=0, and W-D=0 identically for this index.
                D, N, difference = W[k], gp.QuadExpr(), gp.QuadExpr()
            else:
                D = e[k] * e[ell] + f[k] * f[ell]
                N = e[ell] * f[k] - e[k] * f[ell]
                difference = W[k] - D
            G, beta = c['branch_G'][a], c['branch_B'][a]
            model.addQConstr(p[a] == -G * difference + beta * N,
                             name='active_branch_flow' + tag)
            model.addQConstr(q[a] == beta * difference + G * N,
                             name='reactive_branch_flow' + tag)
            model.addQConstr(p[a] * p[a] + q[a] * q[a]
                             <= squared['branch_thermal_limit'][a],
                             name='branch_thermal_limit' + tag)
            model.addQConstr(c['branch_angle_coefficient_lower'][a] * D - N <= 0,
                             name='lower_branch_angle' + tag)
            model.addQConstr(N - c['branch_angle_coefficient_upper'][a] * D <= 0,
                             name='upper_branch_angle' + tag)
            model.addQConstr(D >= 0, name='nonnegative_branch_D' + tag)
        model.update()
        meta['raw_status'] = int(model.Status)
        meta['model_size'] = {name: attr(name) for name in (
            'NumVars', 'NumConstrs', 'NumQConstrs', 'NumGenConstrs', 'NumNZs')}
        # Obtain statistics only through Gurobi's model-attribute API.
        # Unavailable statistics are omitted rather than reconstructed.
        stats = {}
        for name in (
            'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
            'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound',
            'MinQCCoeff', 'MaxQCCoeff', 'MinQCLCoeff', 'MaxQCLCoeff',
            'MinQCRHS', 'MaxQCRHS', 'MinQObjCoeff', 'MaxQObjCoeff', 'ObjCon',
        ):
            if not optional_budget('coefficient_statistics'):
                break
            value = attr(name)
            if value is not None:
                stats[name] = value
        meta['coefficient_statistics'] = stats
        require_budget()
        if validate_only:
            phase = 'validated'
            result.update(status='VALIDATED', objective_value=None,
                          variables={}, mip_gap=None, error=None)
            save()
            return

        def optimize_once(recheck=None):
            nonlocal phase
            require_budget()
            phase = 'optimizing' if recheck is None else 'status_recheck'
            # Clear stale solution fields before a new solve/reset result.
            result['objective_value'] = None
            result['mip_gap'] = None
            result['variables'] = {}
            meta['raw_status'] = int(model.Status)
            result['status'] = status_name(meta['raw_status'])
            result['error'] = None
            save()
            require_budget()
            limit = remaining()
            model.Params.TimeLimit = limit
            meta['parameters']['TimeLimit'] = limit
            if recheck is not None:
                recheck['parameter_changes']['TimeLimit'] = limit
            if certified_start is not None:
                point, target_cost = certified_start
                for name, group in variables.items():
                    for key, var in group.items():
                        var.Start = point[name][key]
                model.Params.BestObjStop = target_cost + 1e-8
            model.optimize(callback)
            raw = int(model.Status)
            count = int(model.SolCount)
            result['status'] = status_name(raw)
            result['error'] = None
            meta['raw_status'] = raw
            meta['sol_count'] = count
            meta['last_optimization_runtime_seconds'] = attr('Runtime')
            if recheck is not None:
                recheck.update(raw_status=raw, status=status_name(raw),
                               sol_count=count, incumbent_found=count > 0)
            phase = 'collecting_solution'
            save()
            if count > 0:
                objective_value = attr('ObjVal')
                mip_gap = attr('MIPGap')
                for output_name, attribute in (
                    ('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'),
                    ('int_vio', 'IntVio'),
                ):
                    value = attr(attribute)
                    if value is not None:
                        meta[output_name] = value
                solution = {}
                for family, members in variables.items():
                    keys = list(members)
                    values = model.getAttr('X', [members[key] for key in keys])
                    if any(not math.isfinite(float(value)) for value in values):
                        raise RuntimeError('Gurobi returned a nonfinite incumbent variable value')
                    solution[family] = dict(zip(keys, map(float, values)))
                result['objective_value'] = objective_value
                result['mip_gap'] = mip_gap
                result['variables'] = solution
                result['best_bound'] = attr('ObjBound')
                result['validation'] = validate_solution(data, solution, objective_value)
                result['validation']['coded_model'] = _validation.audit_gurobi_model(model)
                result['validation']['passed'] = result['validation']['passed'] and result['validation']['coded_model']['passed']
                result['decision_values'] = {var.VarName:float(var.X) for var in model.getVars()}
                if not result['validation']['passed']:
                    result['status'] = 'validation_failed'
                meta['incumbent_source'] = 'optimized_model'
            phase = 'optimization_returned'
            save()
            return raw

        raw = optimize_once()
        if raw == gp.GRB.INF_OR_UNBD:
            meta['initial_status'] = {'raw_status': raw, 'status': status_name(raw)}
            if optional_budget('INF_OR_UNBD_recheck'):
                recheck = {
                    'reason': 'Disambiguate INF_OR_UNBD on the exact same model',
                    'parameter_changes': {'DualReductions': 0},
                    'reset': True,
                }
                meta['status_rechecks'].append(recheck)
                phase = 'preparing_status_recheck'
                save()
                model.Params.DualReductions = 0
                meta['parameters']['DualReductions'] = 0
                model.reset()
                raw = optimize_once(recheck)

        if raw in (gp.GRB.INF_OR_UNBD, gp.GRB.NUMERIC):
            meta['unresolved_solver_evidence'] = (
                'This status does not establish infeasibility or invalid instance data.'
            )

        if raw == gp.GRB.INFEASIBLE and optional_budget('IIS'):
            phase = 'IIS'
            meta['iis'] = {'completed': False}
            save()
            try:
                require_budget()
                model.Params.TimeLimit = remaining()
                model.computeIIS(callback)
                if optional_budget('IIS_membership_collection'):
                    linear = model.getConstrs()
                    quadratic = model.getQConstrs()
                    all_vars = model.getVars()
                    linear_flags = model.getAttr('IISConstr', linear)
                    quadratic_flags = model.getAttr('IISQConstr', quadratic)
                    lower_flags = model.getAttr('IISLB', all_vars)
                    upper_flags = model.getAttr('IISUB', all_vars)
                    meta['iis_constraint_names'] = (
                        [con.ConstrName for con, flag in zip(linear, linear_flags) if flag]
                        + [con.QCName for con, flag in zip(quadratic, quadratic_flags) if flag]
                    )
                    meta['iis'].update(
                        completed=True, minimal=attr('IISMinimal'),
                        lower_bound_variables=[v.VarName for v, flag in zip(all_vars, lower_flags) if flag],
                        upper_bound_variables=[v.VarName for v, flag in zip(all_vars, upper_flags) if flag],
                    )
            except Exception as exc:
                meta['iis']['error'] = type(exc).__name__ + ': ' + str(exc)

        if raw == gp.GRB.UNBOUNDED and optional_budget('unbounded_ray'):
            phase = 'unbounded_ray'
            save()
            try:
                all_vars = model.getVars()
                ray = model.getAttr('UnbdRay', all_vars)
                if not all(math.isfinite(float(value)) for value in ray):
                    raise RuntimeError('Unbounded ray contains nonfinite entries')
                meta['unbounded_ray'] = dict(zip(
                    model.getAttr('VarName', all_vars), map(float, ray)))
            except (gp.GurobiError, AttributeError, RuntimeError) as exc:
                meta['unbounded_ray_unavailable'] = str(exc)
        meta['raw_status'] = int(model.Status)
        phase = 'complete'
        save()
    except TimeoutError as exc:
        result['status'] = 'TIME_LIMIT'
        result['error'] = None
        meta['budget_exhausted_phase'] = phase
        meta['budget_message'] = str(exc)
        if model is not None:
            try:
                meta['raw_status'] = int(model.Status)
            except Exception:
                pass
        save()
    except BaseException as exc:
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        if model is not None:
            try:
                meta['raw_status'] = int(model.Status)
            except Exception:
                pass
        save()
    finally:
        # The supervisor bounds native shutdown as well as optimization.
        if model is not None:
            try:
                model.dispose()
            except Exception:
                pass
        if environment is not None:
            try:
                environment.dispose()
            except Exception:
                pass


def stop_process(process):
    if process is not None and process.is_alive():
        process.terminate()
        process.join(0.2)
        if process.is_alive():
            process.kill()
            process.join(0.2)


def main():
    started = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', default=3600.0, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    result = blank_result()
    process = None
    try:
        if args.time_limit != 3600.0:
            raise ValueError('--time-limit must be 3600 seconds')
        deadline = started + args.time_limit
        reserve = min(1.0, args.time_limit * 0.1)
        output = os.path.abspath(args.output)
        directory = os.path.dirname(output)
        os.makedirs(directory, exist_ok=True)

        # Read identity in the supervisor before creating any checkpoint or
        # starting Gurobi. Consequently even startup, validation, licensing,
        # and wall-clock failures retain the required nested instance ID.
        data = load_json(os.path.abspath(args.instance))
        if not isinstance(data, dict):
            raise ValueError('The instance JSON root must be an object')
        if 'metadata' not in data:
            raise ValueError('Missing required JSON field: metadata')
        if not isinstance(data['metadata'], dict):
            raise ValueError('metadata must be an object')
        if 'instance_id' not in data['metadata']:
            raise ValueError('Missing required JSON field: metadata.instance_id')
        instance_id = data["metadata"]["instance_id"]
        if not isinstance(instance_id, str):
            raise ValueError('metadata.instance_id must be a string')
        result["instance_id"] = instance_id
        result['solver_metadata']['phase'] = 'worker_startup'

        with tempfile.TemporaryDirectory(prefix='.acopf_', dir=directory) as temporary:
            checkpoint = os.path.join(temporary, 'checkpoint.json')
            atomic_json(checkpoint, result)
            forced = False
            if time.monotonic() >= deadline - reserve:
                result['status'] = 'TIME_LIMIT'
                result['error'] = None
                result['solver_metadata']['budget_exhausted_phase'] = 'loading_instance'
            else:
                context = mp.get_context('spawn')
                process = context.Process(
                    target=worker,
                    args=(data, checkpoint, started, deadline, reserve,
                          args.validate_only),
                )
                process.start()
                # Everything in the worker shares this one deadline. The
                # reserve leaves time for extraction and serialization; this
                # outer guard also covers blocking native/library calls.
                process.join(max(0.0, deadline - time.monotonic()))
                forced = process.is_alive()
                if forced:
                    stop_process(process)
                result = load_json(checkpoint)

            # Never derive identity from a filename, top-level alias, or
            # solver state. The validated metadata value is authoritative.
            result["instance_id"] = instance_id
            meta = result['solver_metadata']
            meta['requested_time_limit_seconds'] = args.time_limit
            meta['shutdown_allowance_seconds'] = 1.5
            if forced:
                meta['wall_clock_guard_triggered'] = True
                phase = meta.get('phase', 'worker_startup')
                meta['diagnostics_skipped_due_to_budget'].append(
                    'Remaining work interrupted by wall-clock guard: ' + phase)
                if phase == 'collecting_solution':
                    result['status'] = 'TIME_LIMIT'
                    result['error'] = None
                    result['objective_value'] = None
                    result['variables'] = {}
                    result['mip_gap'] = None
                    meta['budget_message'] = (
                        'Total execution budget exhausted before complete incumbent '
                        'extraction. The actual returned Gurobi status is preserved '
                        'in solver_metadata.raw_status.'
                    )
                elif phase in (
                    'complete', 'optimization_returned', 'validated',
                    'IIS', 'unbounded_ray',
                ):
                    meta['result_provenance'] = 'Last completed Gurobi result checkpoint'
                else:
                    result['status'] = 'TIME_LIMIT'
                    result['error'] = None
                    result['objective_value'] = None
                    result['variables'] = {}
                    result['mip_gap'] = None
                    meta['budget_exhausted_phase'] = phase
                    meta['raw_status_provenance'] = (
                        'Last observed model.Status before the worker was stopped; '
                        'no final optimization status was available.'
                    )
            elif process is not None and process.exitcode != 0:
                previous_error = result['error']
                result['status'] = 'ERROR'
                result['error'] = ('Solver worker exited with code ' + str(process.exitcode)
                                   + '; last error: ' + str(previous_error))
            result['runtime_seconds'] = time.monotonic() - started
            atomic_json(output, result)
        return 1 if result['status'] == 'ERROR' else 0
    except BaseException as exc:
        stop_process(process)
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        result['runtime_seconds'] = time.monotonic() - started
        try:
            output = os.path.abspath(args.output)
            os.makedirs(os.path.dirname(output), exist_ok=True)
            atomic_json(output, result)
        except Exception as output_exc:
            sys.stderr.write('Cannot write output JSON: ' + str(output_exc) + '\n')
            sys.stderr.write(json.dumps(result, allow_nan=False) + '\n')
        return 1



def validate_solution(data, v, objective):
    sets,c,squared=validate(data)
    B,U,L=sets['B'],sets['U'],sets['L']
    expected={'e':B,'f':B,'pg':U,'qg':U,'p':L,'q':L}
    if set(v) != set(expected):
        raise ValueError('Candidate variable families are incomplete or unexpected')
    for family, indices in expected.items():
        if set(v[family]) != set(indices):
            raise ValueError('Candidate index set mismatch: '+family)
        if any(not isinstance(x,(int,float)) or not math.isfinite(float(x)) for x in v[family].values()):
            raise ValueError('Nonfinite candidate variable: '+family)
    if not isinstance(objective,(int,float)) or not math.isfinite(float(objective)):
        raise ValueError('Nonfinite objective')
    e,f,pg,qg,p,q=[v[k] for k in ('e','f','pg','qg','p','q')]
    W={k:e[k]**2+f[k]**2 for k in B}
    residuals=[]
    def eq(name,value):residuals.append((name,abs(value)))
    def le(name,value):residuals.append((name,max(0.0,value)))
    outgoing={k:[] for k in B}
    for a in L:outgoing[c['branch_first_endpoint'][a]].append(a)
    for k in B:
        eq('active_balance:'+k,pg.get(k,0)-c['bus_active_demand'][k]-c['bus_shunt_g'][k]*W[k]-sum(p[a] for a in outgoing[k]))
        eq('reactive_balance:'+k,qg.get(k,0)-c['bus_reactive_demand'][k]+c['bus_shunt_h'][k]*W[k]-sum(q[a] for a in outgoing[k]))
        le('voltage_lower:'+k,squared['voltage_magnitude_lower'][k]-W[k])
        le('voltage_upper:'+k,W[k]-squared['voltage_magnitude_upper'][k])
    for k in U:
        for val,prefix in [(pg[k],'active'),(qg[k],'reactive')]:
            le(prefix+'_lower:'+k,c[prefix+'_generation_lower'][k]-val)
            le(prefix+'_upper:'+k,val-c[prefix+'_generation_upper'][k])
    for a in L:
        k,l=c['branch_first_endpoint'][a],c['branch_second_endpoint'][a]
        D=e[k]*e[l]+f[k]*f[l];N=e[l]*f[k]-e[k]*f[l]
        eq('active_flow:'+a,p[a]+c['branch_G'][a]*(W[k]-D)-c['branch_B'][a]*N)
        eq('reactive_flow:'+a,q[a]-c['branch_B'][a]*(W[k]-D)-c['branch_G'][a]*N)
        le('thermal:'+a,p[a]**2+q[a]**2-squared['branch_thermal_limit'][a])
        le('angle_lower:'+a,c['branch_angle_coefficient_lower'][a]*D-N)
        le('angle_upper:'+a,N-c['branch_angle_coefficient_upper'][a]*D)
        le('D_nonnegative:'+a,-D)
    objective_check=sum(c['generation_cost_quadratic'][k]*pg[k]**2+c['generation_cost_linear'][k]*pg[k]+c['generation_cost_constant'][k] for k in U)
    worst=max(residuals,key=lambda x:x[1],default=('none',0.0))
    error=abs(objective_check-objective)
    return {'passed':worst[1]<=1e-5 and error<=1e-5,'maximum_violation':worst[1],'worst_constraint':worst[0],
      'objective_recomputed':objective_check,'objective_error':error,'checked_constraints':len(residuals),'method':'Independent evaluation of every fixed-model equation and bound using returned variables.'}

def solve(data):
    started=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='p0176_') as directory:
        checkpoint=os.path.join(directory,'checkpoint.json')
        worker(data,checkpoint,started,started+3600.0,0.5,False)
        with open(checkpoint,encoding='utf-8') as handle:
            return json.load(handle)

if __name__ == '__main__':
    sys.exit(main())
