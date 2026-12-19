#!/usr/bin/env python3
"""solver.py: exact full-vertex affine-policy robust unit commitment.

Usage:
  python solver.py --instance INPUT.json --output OUTPUT.json --time-limit SECONDS
  python solver.py --instance INPUT.json --output OUTPUT.json --time-limit SECONDS --validate-only

Only gurobipy is used for optimization. P and F are expressions, not variables.
The canonical LaTeX takes precedence over experimental benchmark dimensions.

Supported Gurobi APIs:
https://docs.gurobi.com/projects/optimizer/en/current/reference/python/model.html
https://docs.gurobi.com/projects/optimizer/en/current/reference/attributes/model.html
"""

import time

PROCESS_START = time.monotonic()

import argparse
import json
import math
import multiprocessing as mp
import os
import sys
import traceback


class BudgetExceeded(RuntimeError):
    pass


def empty_result():
    return {
        'instance_id': None,
        'status': 'ERROR',
        'objective_value': None,
        'variables': {},
        'runtime_seconds': None,
        'mip_gap': None,
        'solver_metadata': {
            'raw_status': None,
            'status_rechecks': [],
            'diagnostics_skipped_due_to_budget': [],
            'diagnostic_errors': [],
        },
        'error': 'Execution has not completed.',
    }


def atomic_write(path, result, started):
    result['runtime_seconds'] = max(0.0, time.monotonic() - started)
    temporary = path + '.tmp.' + str(os.getpid())
    try:
        with open(temporary, 'w', encoding='utf-8') as stream:
            json.dump(result, stream, ensure_ascii=True, allow_nan=False, separators=(',', ':'))
            stream.write('\n')
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def required(data, path):
    node = data
    traversed = []
    for part in path.split('.'):
        traversed.append(part)
        if not isinstance(node, dict) or part not in node:
            raise ValueError('Missing required field: ' + '.'.join(traversed))
        node = node[part]
    return node


def reject_constant(token):
    raise ValueError('Non-finite JSON numeric token is not allowed: ' + token)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate JSON object key: ' + repr(key))
        result[key] = value
    return result


def numeric(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(path + ' must be a finite real number, not a Boolean or string.')
    try:
        converted = float(value)
    except (ValueError, OverflowError) as exc:
        raise ValueError(path + ' cannot be represented as a finite solver number.') from exc
    if not math.isfinite(converted):
        raise ValueError(path + ' must be finite.')
    return converted


def integer(value, path):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(path + ' must be an integer.')
    return value


def validate_instance(data, check_budget):
    if not isinstance(data, dict):
        raise ValueError('The instance root must be a JSON object.')
    metadata = required(data, 'metadata')
    if not isinstance(metadata, dict):
        raise ValueError('metadata must be an object.')
    for field in ('instance_id', 'size', 'generator'):
        if not isinstance(required(data, 'metadata.' + field), str):
            raise ValueError('metadata.' + field + ' must be a string.')
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large.')
    scale = integer(required(data, 'metadata.scale'), 'metadata.scale')
    if scale < 1:
        raise ValueError('metadata.scale must be at least 1.')
    integer(required(data, 'metadata.seed'), 'metadata.seed')

    a = {}
    # These four canonical sets are mandatory even though the compiled schema
    # leaves their declarations under additionalProperties.
    for field in ('generator_ids', 'demand_node_ids', 'bus_ids', 'line_ids'):
        entries = required(data, field)
        if not isinstance(entries, list):
            raise ValueError(field + ' must be an array of unique strings.')
        seen = set()
        for index, entry in enumerate(entries):
            check_budget()
            if not isinstance(entry, str):
                raise ValueError(f'{field}[{index}] must be a string.')
            if entry in seen:
                raise ValueError(field + ' contains duplicate ID ' + repr(entry))
            seen.add(entry)
        a[field] = entries
    ng = len(a['generator_ids'])
    nd = len(a['demand_node_ids'])
    nb = len(a['bus_ids'])
    nl = len(a['line_ids'])
    if ng < 1:
        raise ValueError('generator_ids must be nonempty, consistently with the positive scale metric.')
    if scale != ng:
        raise ValueError(f'metadata.scale={scale} does not equal len(generator_ids)={ng}.')
    T = integer(required(data, 'T'), 'T')
    if T < 1:
        raise ValueError('T must be a positive integer.')
    a.update(T=T, ng=ng, nd=nd, nb=nb, nl=nl)

    def array(value, length, path):
        if not isinstance(value, list) or len(value) != length:
            raise ValueError(f'{path} must be an array of length {length}.')
        return value

    real_vectors = (
        'no_load_cost', 'startup_cost', 'variable_generation_cost',
        'minimum_generation', 'maximum_generation', 'ramp_down',
        'shutdown_ramp', 'ramp_up', 'startup_ramp', 'initial_dispatch',
    )
    for field in real_vectors:
        entries = array(required(data, field), ng, field)
        a[field] = []
        for i, value in enumerate(entries):
            check_budget()
            a[field].append(numeric(value, f'{field}[{i}]'))
    for field in ('minimum_up_time', 'minimum_down_time'):
        entries = array(required(data, field), ng, field)
        a[field] = []
        for i, value in enumerate(entries):
            check_budget()
            value = integer(value, f'{field}[{i}]')
            if not 1 <= value <= T:
                raise ValueError(f'{field}[{i}] must satisfy 1 <= value <= T.')
            a[field].append(value)
    entries = array(required(data, 'initial_commitment'), ng, 'initial_commitment')
    a['initial_commitment'] = []
    for i, value in enumerate(entries):
        value = numeric(value, f'initial_commitment[{i}]')
        if value not in (0.0, 1.0):
            raise ValueError(f'initial_commitment[{i}] must belong to {{0,1}}.')
        a['initial_commitment'].append(int(value))

    for field, rows, columns in (
        ('line_shift_factors', nl, nb),
        ('generator_incidence', nb, ng),
        ('demand_incidence', nb, nd),
    ):
        matrix = array(required(data, field), rows, field)
        a[field] = []
        for row_index, row in enumerate(matrix):
            array(row, columns, f'{field}[{row_index}]')
            converted_row = []
            for column, value in enumerate(row):
                check_budget()
                converted_row.append(numeric(value, f'{field}[{row_index}][{column}]'))
            a[field].append(converted_row)
    limits = array(required(data, 'line_flow_limit'), nl, 'line_flow_limit')
    a['line_flow_limit'] = [numeric(value, f'line_flow_limit[{l}]') for l, value in enumerate(limits)]

    vertices = required(data, 'uncertainty_vertices')
    if not isinstance(vertices, list) or not vertices:
        raise ValueError('uncertainty_vertices must be a nonempty array of shape R x n_d x T.')
    a['uncertainty_vertices'] = []
    seen_vertices = set()
    for r, vertex in enumerate(vertices):
        array(vertex, nd, f'uncertainty_vertices[{r}]')
        converted_vertex = []
        flat = []
        for j, trajectory in enumerate(vertex):
            array(trajectory, T, f'uncertainty_vertices[{r}][{j}]')
            converted_trajectory = []
            for s, value in enumerate(trajectory):
                check_budget()
                converted_trajectory.append(numeric(value, f'uncertainty_vertices[{r}][{j}][{s}]'))
            flat.extend(converted_trajectory)
            converted_vertex.append(converted_trajectory)
        key = tuple(flat)
        if key in seen_vertices:
            raise ValueError(f'uncertainty_vertices[{r}] duplicates an earlier vertex.')
        seen_vertices.add(key)
        a['uncertainty_vertices'].append(converted_vertex)
    a['R'] = len(vertices)
    return a


def status_name(GRB, code):
    for name in (
        'LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
        'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
        'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
        'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
        'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE',
    ):
        if hasattr(GRB, name) and int(getattr(GRB, name)) == code:
            return name
    return 'STATUS_' + str(code)


def build_model(gp, GRB, model, a, check_budget):
    T = a['T']
    I = range(1, a['ng'] + 1)
    J = range(1, a['nd'] + 1)
    periods = range(1, T + 1)
    x = model.addVars(I, periods, vtype=GRB.BINARY, name='x')
    u = model.addVars(I, periods, vtype=GRB.BINARY, name='u')
    v = model.addVars(I, periods, vtype=GRB.BINARY, name='v')
    w = model.addVars(I, periods, lb=-GRB.INFINITY, ub=GRB.INFINITY, name='w')

    def coefficient_indices():
        for i in I:
            for t in periods:
                for j in J:
                    for s in range(1, t + 1):
                        check_budget()
                        yield (i, t, j, s)

    W = model.addVars(coefficient_indices(), lb=-GRB.INFINITY, ub=GRB.INFINITY, name='W')
    z = model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY, name='z')
    model.setObjective(
        gp.quicksum(a['no_load_cost'][i-1] * x[i, t] + a['startup_cost'][i-1] * u[i, t]
                    for t in periods for i in I) + z,
        GRB.MINIMIZE,
    )
    for i in I:
        check_budget()
        UT = a['minimum_up_time'][i-1]
        DT = a['minimum_down_time'][i-1]
        for t in periods:
            prior_x = a['initial_commitment'][i-1] if t == 1 else x[i, t-1]
            model.addConstr(x[i, t] - prior_x == u[i, t] - v[i, t], name=f'transition[{i},{t}]')
        for t in range(1, T-UT+2):
            model.addConstr(gp.quicksum(x[i, tau] for tau in range(t, t+UT)) >= UT*u[i, t],
                            name=f'minimum_up_time[{i},{t}]')
        for t in range(1, T-DT+2):
            model.addConstr(gp.quicksum(1-x[i, tau] for tau in range(t, t+DT)) >= DT*v[i, t],
                            name=f'minimum_down_time[{i},{t}]')
        # The boundary overlap with the ordinary ranges is intentional.
        for t in range(T-UT+1, T+1):
            model.addConstr(gp.quicksum(x[i, tau] for tau in range(t, T+1)) - (T-t+1)*u[i, t] >= 0,
                            name=f'terminal_up_time[{i},{t}]')
        for t in range(T-DT+1, T+1):
            model.addConstr((T-t+1) - gp.quicksum(x[i, tau] for tau in range(t, T+1)) - (T-t+1)*v[i, t] >= 0,
                            name=f'terminal_down_time[{i},{t}]')

    # Algebraic constant contraction of alpha with the incidence matrices.
    # math.fsum limits cancellation; no nonzero coefficient is thresholded.
    H = []
    K = []
    for l in range(a['nl']):
        check_budget()
        alpha = a['line_shift_factors'][l]
        hrow = []
        krow = []
        for i in range(a['ng']):
            check_budget()
            hrow.append(math.fsum(alpha[m] * a['generator_incidence'][m][i] for m in range(a['nb'])))
        for j in range(a['nd']):
            check_budget()
            krow.append(math.fsum(alpha[m] * a['demand_incidence'][m][j] for m in range(a['nb'])))
        if not all(math.isfinite(c) for c in hrow + krow):
            raise ValueError('Network contraction overflowed finite solver arithmetic; no approximate replacement is permitted.')
        H.append(hrow)
        K.append(krow)

    for r, d in enumerate(a['uncertainty_vertices'], start=1):
        check_budget()
        P = {}
        for i in I:
            for t in periods:
                check_budget()
                coeffs = []
                terms = []
                for j in J:
                    for s in range(1, t+1):
                        coeffs.append(d[j-1][s-1])
                        terms.append(W[i, t, j, s])
                P[i, t] = w[i, t] + gp.LinExpr(coeffs, terms)
                dispatch = P[i, t]
                previous = a['initial_dispatch'][i-1] if t == 1 else P[i, t-1]
                previous_x = a['initial_commitment'][i-1] if t == 1 else x[i, t-1]
                model.addConstr(dispatch >= a['minimum_generation'][i-1]*x[i, t],
                                name=f'generation_lower[{r},{i},{t}]')
                model.addConstr(dispatch <= a['maximum_generation'][i-1]*x[i, t],
                                name=f'generation_upper[{r},{i},{t}]')
                model.addConstr(dispatch-previous >= -a['ramp_down'][i-1]*x[i, t] - a['shutdown_ramp'][i-1]*v[i, t],
                                name=f'ramp_down[{r},{i},{t}]')
                model.addConstr(dispatch-previous <= a['ramp_up'][i-1]*previous_x + a['startup_ramp'][i-1]*u[i, t],
                                name=f'ramp_up[{r},{i},{t}]')
        model.addConstr(gp.quicksum(a['variable_generation_cost'][i-1]*P[i, t] for t in periods for i in I) <= z,
                        name=f'generation_cost_epigraph[{r}]')
        for t in periods:
            check_budget()
            demand = math.fsum(d[j-1][t-1] for j in J)
            model.addConstr(gp.quicksum(P[i, t] for i in I) == demand,
                            name=f'energy_balance[{r},{t}]')
            for l in range(a['nl']):
                check_budget()
                net_demand = math.fsum(K[l][j-1]*d[j-1][t-1] for j in J)
                F = gp.quicksum(H[l][i-1]*P[i, t] for i in I) - net_demand
                model.addConstr(F <= a['line_flow_limit'][l], name=f'flow_upper[{r},{l+1},{t}]')
                model.addConstr(-F <= a['line_flow_limit'][l], name=f'flow_lower[{r},{l+1},{t}]')
    model.update()
    check_budget()
    expected_variables = 4*a['ng']*T + a['ng']*a['nd']*T*(T+1)//2 + 1
    expected_constraints = a['ng']*(3*T+2) + a['R']*(1+4*a['ng']*T+2*a['nl']*T+T)
    if model.NumVars != expected_variables or model.NumConstrs != expected_constraints:
        raise RuntimeError('Model structural count check failed: canonical variables or constraints are missing.')
    return expected_variables, expected_constraints


def worker(config):
    started = config['started']
    deadline = config['deadline']
    output = config['output']
    reserve = min(2.0, max(0.1, config['time_limit']*0.05))
    result = empty_result()
    sm = result['solver_metadata']
    model = None
    env = None
    gp = None
    GRB = None
    log_path = config['log_path']
    warnings = []
    warning_set = set()
    callback_error = []
    sm.update({
        'solver': 'gurobipy',
        'formulation': 'Full extreme-point reformulation of affine-policy robust unit commitment',
        'formulation_selection': 'Complete directly solvable canonical MILP; experimental use of this full-history explicit-vertex formulation is not established.',
        'benchmark_policy': 'General canonical T and conformable set sizes; no experimental 24/2011/2736 cardinalities are imposed.',
        'vertex_contract': 'D is the convex hull of the entire supplied list. Shape, finiteness, nonemptiness and duplicates are checked. Completeness relative to an external intended uncertainty set and external source provenance cannot be verified from this input alone; neither is fabricated.',
        'time_limit_seconds': config['time_limit'],
        'budget_policy': 'Total wall-clock budget includes input validation, construction, optimization, diagnostics and output; a separate process enforces a short shutdown allowance.',
        'numerical_warnings': warnings,
        'phase': 'input_validation',
        'optimization_runtime_seconds': 0.0,
    })

    def check_budget():
        if time.monotonic() >= deadline-reserve:
            raise BudgetExceeded('Total execution budget exhausted during ' + sm['phase'] + '.')

    def remaining():
        return max(0.0, deadline-reserve-time.monotonic())

    def save():
        atomic_write(output, result, started)

    def skip(name):
        if name not in sm['diagnostics_skipped_due_to_budget']:
            sm['diagnostics_skipped_due_to_budget'].append(name)

    def warning(line):
        text = line.strip()
        lower = text.lower()
        if text and any(token in lower for token in ('warning', 'numerical', 'ill-conditioned', 'large matrix', 'large rhs', 'large bounds', 'large objective', 'quad precision')):
            if text not in warning_set:
                warning_set.add(text)
                if len(warnings) < 200:
                    warnings.append(text)
                else:
                    sm['additional_warning_count'] = len(warning_set)-200

    def callback(m, where):
        try:
            if where == GRB.Callback.MESSAGE:
                warning(m.cbGet(GRB.Callback.MSG_STRING))
            if time.monotonic() >= deadline-reserve:
                m.terminate()
        except Exception:
            callback_error.append(traceback.format_exc())
            m.terminate()

    def optional_attr(attribute):
        try:
            value = model.getAttr(attribute)
        except (gp.GurobiError, AttributeError):
            return None
        if isinstance(value, float) and not math.isfinite(value):
            return None
        return value

    def collect_solution():
        # Core output collection is mandatory, unlike optional diagnostics.
        sm['phase'] = 'solution_collection'
        raw = int(model.Status)
        sm['raw_status'] = raw
        result['status'] = status_name(GRB, raw)
        sm['sol_count'] = int(model.SolCount)
        result['objective_value'] = None
        result['mip_gap'] = None
        result['variables'] = {}
        result['error'] = None
        if sm['sol_count'] > 0:
            values = {}
            variables = model.getVars()
            for start in range(0, len(variables), 4096):
                check_budget()
                block = variables[start:start+4096]
                names = model.getAttr('VarName', block)
                levels = model.getAttr('X', block)
                for name, value in zip(names, levels):
                    if not math.isfinite(value):
                        raise RuntimeError('Gurobi returned a nonfinite incumbent value for ' + name)
                    values[name] = value
            result['variables'] = values
            result['objective_value'] = optional_attr('ObjVal')
            result['mip_gap'] = optional_attr('MIPGap')
            if remaining() > 0:
                for output_key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                    value = optional_attr(attr)
                    if value is not None:
                        sm[output_key] = value
            else:
                skip('incumbent_quality_collection')
        sm['incumbent_found'] = sm['sol_count'] > 0
        for key, attr in (('objective_bound', 'ObjBound'), ('node_count', 'NodeCount'), ('iteration_count', 'IterCount')):
            if remaining() <= 0:
                skip('additional_solution_statistics')
                break
            value = optional_attr(attr)
            if value is not None:
                sm[key] = value
        sm['phase'] = 'core_result_saved'
        save()

    def optimize_once():
        budget = remaining()
        if budget <= 0:
            raise BudgetExceeded('No execution budget remains for optimization.')
        model.setParam('TimeLimit', budget)
        model.optimize(callback)
        # Record the returned status immediately, even if later extraction fails.
        sm['raw_status'] = int(model.Status)
        sm['last_returned_status'] = status_name(GRB, int(model.Status))
        sm['optimization_runtime_seconds'] += float(model.Runtime)
        if callback_error:
            raise RuntimeError('Gurobi callback failed:\n' + '\n'.join(callback_error))
        return int(model.Status), budget

    try:
        with open(config['instance'], 'r', encoding='utf-8') as stream:
            data = json.load(stream, parse_constant=reject_constant, object_pairs_hook=unique_object)
        required(data, 'metadata.instance_id')
        instance_id = data['metadata']['instance_id']
        if not isinstance(instance_id, str):
            raise ValueError('metadata.instance_id must be a string.')
        result['instance_id'] = instance_id
        save()
        a = validate_instance(data, check_budget)
        del data
        sm['dimensions'] = {key: a[key] for key in ('ng', 'nd', 'nb', 'nl', 'T', 'R')}
        sm['variable_indexing'] = {
            'convention': 'All entity, period, and history indices in variable names are one-based; entity indices follow the ID array order. W[i,t,j,s] exists only for 1 <= s <= t.',
            'generator_ids': a['generator_ids'],
            'demand_node_ids': a['demand_node_ids'],
            'bus_ids': a['bus_ids'],
            'line_ids': a['line_ids'],
        }
        sm['phase'] = 'gurobi_initialization'
        check_budget()
        import gurobipy as gp
        from gurobipy import GRB
        sm['gurobi_version'] = list(gp.gurobi.version())
        env = gp.Env(empty=True)
        env.setParam('OutputFlag', 1)
        env.setParam('LogToConsole', 0)
        env.setParam('LogFile', log_path)
        env.start()
        model = gp.Model('full_vertex_affine_policy_robust_unit_commitment', env=env)
        model.setParam('TimeLimit', remaining())
        try:
            model.setParam('InfUnbdInfo', 1)
            sm['inf_unbd_info_enabled'] = True
        except gp.GurobiError as exc:
            sm['inf_unbd_info_enabled'] = False
            sm['diagnostic_errors'].append('InfUnbdInfo unavailable: ' + str(exc))
        sm['phase'] = 'model_construction'
        expected_vars, expected_cons = build_model(gp, GRB, model, a, check_budget)
        sm['raw_status'] = int(model.Status)
        sm['structural_checks'] = {'expected_variables': expected_vars, 'expected_constraints': expected_cons, 'passed': True}
        sm['coefficient_statistics'] = {}
        for attr in ('NumVars', 'NumConstrs', 'NumBinVars', 'NumIntVars', 'NumNZs',
                     'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                     'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
            if remaining() <= 0:
                skip('remaining_coefficient_statistics')
                break
            value = optional_attr(attr)
            if value is not None:
                sm['coefficient_statistics'][attr] = value
        if config['validate_only']:
            result.update(status='VALIDATED', objective_value=None, variables={}, mip_gap=None, error=None)
            sm['phase'] = 'validated'
            sm['optimize_called'] = False
            save()
        else:
            sm['phase'] = 'initial_optimization'
            sm['optimize_called'] = True
            raw, applied_limit = optimize_once()
            sm['initial_optimization_time_limit'] = applied_limit
            collect_solution()
            if raw == GRB.INF_OR_UNBD:
                sm['initial_status'] = {'raw_status': raw, 'status': status_name(GRB, raw)}
                if remaining() > 0.1:
                    record = {'parameter_changes': {'DualReductions': 0}, 'raw_status': None,
                              'status': 'NOT_RUN', 'incumbent_found': None}
                    sm['status_rechecks'].append(record)
                    sm['phase'] = 'status_recheck'
                    save()
                    model.setParam('DualReductions', 0)
                    model.reset()
                    raw, applied_limit = optimize_once()
                    record['parameter_changes']['TimeLimit'] = applied_limit
                    record.update(raw_status=raw, status=status_name(GRB, raw), incumbent_found=bool(model.SolCount))
                    collect_solution()
                else:
                    skip('INF_OR_UNBD_recheck')
                    save()
            raw = sm['raw_status']
            if raw == GRB.INFEASIBLE:
                if remaining() > 0.1:
                    sm['phase'] = 'iis_computation'
                    sm['pending_diagnostics'] = ['IIS computation and extraction']
                    save()
                    try:
                        model.setParam('TimeLimit', remaining())
                        model.computeIIS(callback)
                        if callback_error:
                            raise RuntimeError('\n'.join(callback_error))
                        if remaining() <= 0:
                            skip('IIS_extraction')
                        else:
                            cons = model.getConstrs()
                            flags = model.getAttr('IISConstr', cons)
                            names = model.getAttr('ConstrName', cons)
                            sm['iis_constraint_names'] = [name for name, flag in zip(names, flags) if flag]
                            check_budget()
                            variables = model.getVars()
                            lower = model.getAttr('IISLB', variables)
                            upper = model.getAttr('IISUB', variables)
                            names = model.getAttr('VarName', variables)
                            sm['iis_lower_bound_names'] = [name for name, flag in zip(names, lower) if flag]
                            sm['iis_upper_bound_names'] = [name for name, flag in zip(names, upper) if flag]
                            minimal = optional_attr('IISMinimal')
                            if minimal is not None:
                                sm['iis_minimal'] = bool(minimal)
                    except BudgetExceeded:
                        skip('remaining_IIS_extraction')
                    except Exception:
                        sm['diagnostic_errors'].append('IIS diagnostic failed:\n' + traceback.format_exc())
                    sm.pop('pending_diagnostics', None)
                else:
                    skip('IIS_computation')
            if raw == GRB.UNBOUNDED:
                # Gurobi does not expose UnbdRay for a general MILP. Never
                # relax integrality or replace the canonical model to get a ray.
                if bool(model.IsMIP):
                    sm['unbounded_ray'] = {'available': False, 'reason': 'UnbdRay is not available for a general mixed-integer model; no relaxation was solved.'}
                elif remaining() > 0.1:
                    try:
                        variables = model.getVars()
                        names = model.getAttr('VarName', variables)
                        ray = model.getAttr('UnbdRay', variables)
                        sm['unbounded_ray'] = {'available': True, 'values': dict(zip(names, ray))}
                    except (gp.GurobiError, AttributeError) as exc:
                        sm['unbounded_ray'] = {'available': False, 'reason': str(exc)}
                else:
                    skip('unbounded_ray_extraction')

        sm['phase'] = 'log_warning_collection'
        if remaining() > 0.05 and os.path.exists(log_path):
            try:
                with open(log_path, 'r', encoding='utf-8', errors='replace') as stream:
                    for line in stream:
                        if remaining() <= 0:
                            skip('remaining_log_warning_collection')
                            break
                        warning(line)
            except OSError as exc:
                sm['diagnostic_errors'].append('Log warning collection failed: ' + str(exc))
        else:
            skip('log_warning_collection')
        sm['phase'] = 'complete'
        save()
    except Exception:
        error = traceback.format_exc()
        if model is not None:
            try:
                sm['raw_status'] = int(model.Status)
            except Exception:
                pass
        result['status'] = 'ERROR'
        result['error'] = error
        # If extraction was interrupted, never expose a partial solution.
        if sm['phase'] == 'solution_collection':
            result['variables'] = {}
            result['objective_value'] = None
            result['mip_gap'] = None
        if isinstance(sys.exc_info()[1], BudgetExceeded):
            sm['budget_exhausted'] = True
            skip('remaining_optional_diagnostics')
        sm['failed_phase'] = sm['phase']
        sm['phase'] = 'error'
        save()
    finally:
        # Cleanup is inside the parent's wall-clock watchdog as well.
        try:
            if model is not None:
                model.dispose()
            if env is not None:
                env.dispose()
        except Exception:
            pass


def positive_seconds(text):
    value = float(text)
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError('--time-limit must be finite and strictly positive.')
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=positive_seconds)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    input_path = os.path.abspath(args.instance)
    output_path = os.path.abspath(args.output)
    if os.path.realpath(input_path) == os.path.realpath(output_path):
        parser.error('--instance and --output must refer to different files.')
    os.makedirs(os.path.dirname(output_path), exist_ok=True)
    initial = empty_result()
    initial['solver_metadata']['phase'] = 'worker_startup'
    initial['solver_metadata']['time_limit_seconds'] = args.time_limit
    atomic_write(output_path, initial, PROCESS_START)
    deadline = PROCESS_START + args.time_limit
    log_path = output_path + '.gurobi.' + str(os.getpid()) + '.log'
    config = {
        'instance': input_path, 'output': output_path,
        'time_limit': args.time_limit, 'validate_only': args.validate_only,
        'started': PROCESS_START, 'deadline': deadline, 'log_path': log_path,
    }
    process = None
    watchdog_stopped = False
    parent_exception = None
    try:
        context = mp.get_context('spawn')
        process = context.Process(target=worker, args=(config,), daemon=True)
        process.start()
        # Gurobi's native TimeLimit does not bound input processing, model
        # construction, or cleanup. This supervisor bounds those phases too.
        hard_deadline = deadline + 1.0
        while process.is_alive():
            remaining = hard_deadline - time.monotonic()
            if remaining <= 0:
                watchdog_stopped = True
                process.terminate()
                process.join(0.25)
                if process.is_alive():
                    process.kill()
                    process.join(0.25)
                break
            process.join(min(0.05, remaining))
    except BaseException:
        parent_exception = traceback.format_exc()
        if process is not None and process.is_alive():
            process.terminate()
            process.join(0.25)
            if process.is_alive():
                process.kill()
                process.join(0.25)
    try:
        with open(output_path, 'r', encoding='utf-8') as stream:
            result = json.load(stream)
    except Exception:
        result = empty_result()
        result['error'] = 'Unable to read the worker result:\n' + traceback.format_exc()
    sm = result['solver_metadata']
    if watchdog_stopped or parent_exception is not None:
        sm['watchdog_stopped_worker'] = watchdog_stopped
        sm['budget_exhausted'] = watchdog_stopped
        if watchdog_stopped:
            sm['diagnostics_skipped_due_to_budget'].append('Work unfinished at supervisor shutdown: ' + sm['phase'])
        sm['shutdown_allowance_seconds'] = 2.0
        # Preserve an atomically saved complete incumbent/status; never create
        # an OPTIMAL/TIME_LIMIT result from a supervisor timeout.
        if sm['raw_status'] is None or result['status'] == 'ERROR':
            result['status'] = 'ERROR'
            result['error'] = (parent_exception if parent_exception is not None else
                               'Total execution budget exhausted before a complete Gurobi result was saved. Last phase: ' + sm['phase'])
        elif parent_exception is not None:
            result['status'] = 'ERROR'
            result['error'] = parent_exception
    elif process is not None and process.exitcode != 0:
        result['status'] = 'ERROR'
        result['error'] = f'Solver worker exited unexpectedly with exit code {process.exitcode}. Last saved phase: {sm["phase"]}'
    atomic_write(output_path, result, PROCESS_START)
    for path in (log_path, output_path + '.tmp.' + str(process.pid) if process is not None else ''):
        if path:
            try:
                if os.path.exists(path):
                    os.unlink(path)
            except OSError:
                pass
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    mp.freeze_support()
    sys.exit(main())
