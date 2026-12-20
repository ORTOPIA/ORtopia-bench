"""Candidate replay for five problems whose solver makes multiple optimize calls.

No optimizer is called. Candidate validation/status fields are never consulted.
The context supplies load_module and the trusted current problem paths.
"""
import math
from pathlib import Path
from field_alignment import AlignmentError, align_variable_values


SUPPORTED = {'P0059', 'P0159', 'P0160', 'P0411', 'P0415'}


def _get(ctx, name):
    return ctx[name] if isinstance(ctx, dict) else getattr(ctx, name)


def _finite(value, name):
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
        raise ValueError(name + ' must be a finite real number')
    return float(value)


def _mapping(values, name):
    if not isinstance(values, dict) or not values:
        raise ValueError(name + ' must be a nonempty decision dictionary')
    return {key: _finite(value, name + '.' + str(key)) for key, value in values.items()}


def _cases(items, candidate):
    if not isinstance(candidate.get('cases'), list):
        raise ValueError('Candidate must contain every input case')
    expected = [x['case_id'] for x in items]
    actual = [x.get('case_id') for x in candidate['cases']]
    if len(set(expected)) != len(expected) or len(set(actual)) != len(actual) or set(actual) != set(expected):
        raise ValueError('Case identifiers are missing, duplicated, or extraneous')
    lookup = {x['case_id']: x for x in candidate['cases']}
    return [(item, lookup[item['case_id']]) for item in items]


class _Captured(BaseException):
    def __init__(self, model):
        self.model = model


def _capture(function, *args):
    import gurobipy as gp
    previous = gp.Model.optimize
    def stop(model, *unused_args, **unused_kwargs):
        model.update()
        raise _Captured(model)
    gp.Model.optimize = stop
    try:
        try:
            function(*args)
        except _Captured as event:
            return event.model
        raise ValueError('Current solver did not reach the expected model construction boundary')
    finally:
        gp.Model.optimize = previous


def _audit(ctx, model, values, objective):
    import gurobipy as gp
    model.update()
    names = [v.VarName for v in model.getVars()]
    aligned = align_variable_values(ctx, names, values, 'multi_case.decisions')
    # The subsequent physical-period audit reads these exact canonical names.
    values.clear()
    values.update(aligned)
    checker = _get(ctx, 'load_module')(Path(_get(ctx, 'solver_path')).parent / 'constraint_validation.py', '_multi_current_validation')
    report = checker.audit_gurobi_model(model, values=values)
    def linear(expr):
        return expr.getConstant() + sum(expr.getCoeff(i) * values[expr.getVar(i).VarName] for i in range(expr.size()))
    expr = model.getObjective()
    actual = (linear(expr.getLinExpr()) + sum(expr.getCoeff(i) * values[expr.getVar1(i).VarName] * values[expr.getVar2(i).VarName] for i in range(expr.size()))) if isinstance(expr, gp.QuadExpr) else linear(expr)
    error = abs(actual - _finite(objective, 'objective'))
    report.update(objective_recomputed=actual, objective_error=error, optimization_performed=False)
    report['passed'] = bool(report['passed'] and math.isfinite(actual) and error <= 1e-5)
    return report


def _budget(ctx, data, result):
    module = _get(ctx, 'load_module')(_get(ctx, 'solver_path'), '_multi_budget_solver')
    branches = result.get('budget_branches')
    if not isinstance(branches, list) or len(branches) != len(data['cost_limits']):
        raise ValueError('Every input budget branch requires candidate decisions')
    ids = [x.get('budget_index') for x in branches]
    if any(type(i) is not int for i in ids) or set(ids) != set(range(len(data['cost_limits']))):
        raise ValueError('Budget branch identifiers must exactly match input indices')
    lookup = {x['budget_index']: x for x in branches}
    checks = []
    for i in range(len(data['cost_limits'])):
        branch = lookup[i]
        if not isinstance(branch['decisions'], dict):
            raise AlignmentError('Budget branch decisions must be a named object, not an array of pairs.')
        values = dict(branch['decisions'])
        def audit(model):
            check = _audit(ctx, model, values, branch['objective_value'])
            if i == 0 and 'decisions' in result:
                primary = align_variable_values(ctx, [v.VarName for v in model.getVars()], result['decisions'], 'primary.decisions')
                if primary != values:
                    raise ValueError('Top-level primary decisions disagree with budget branch zero')
            return check

        if 'charging_options' in data:
            # The catalogue in the unexpanded input omits the optional stops.
            # Both submission encodings must pass the same full charging model.
            if data.get('charging_option_layout') != 'mandatory-stop-subsets-v1':
                raise ValueError('Unknown charging option layout')
            import charging_options
            check = charging_options.options_model(data, module, None, audit=audit, budget_index=i)
        else:
            model = _capture(module._solve_budget, data, i)
            try:
                check = audit(model)
            finally:
                model.dispose()
        checks.append({'budget_index': i, **check})
    if 'primary_budget_index' in result and result['primary_budget_index'] != 0:
        raise ValueError('Primary budget index must be zero')
    return {'passed': all(x['passed'] for x in checks), 'complete_for_current_tex': True,
            'method': 'each_budget_full_current_model_replay', 'branches': checks,
            'objective_recomputed': checks[0]['objective_recomputed'],
            'optimization_performed': False}


def _open_period(ctx, data, result):
    module = _get(ctx, 'load_module')(_get(ctx, 'solver_path'), '_multi_open_period_solver')
    old = module.optimize_open_model
    def stop(model, slack, supplied):
        model.update()
        raise _Captured(model)
    module.optimize_open_model = stop
    try:
        model = _capture(module.solve, data)
    finally:
        module.optimize_open_model = old
    try:
        if not isinstance(result['decision_values'], dict):
            raise AlignmentError('Decision values must be a named object, not an array of pairs.')
        values = dict(result['decision_values'])
        objective = result.get('feasible_witness_objective', result.get('objective_value'))
        report = _audit(ctx, model, values, objective)
        if not report['passed']:
            return report
        if result.get('objective_value') is not None and abs(_finite(result['objective_value'], 'objective_value') - report['objective_recomputed']) > 1e-5:
            raise ValueError('Reported objective disagrees with feasible witness objective')
        breaks = data['period_breaks']; mismatches = []; checked = 0
        for vehicle in data['vehicles']:
            for origin, target in data['arcs']:
                if values[f'x[{vehicle},{origin},{target}]'] < .5:
                    continue
                checked += 1
                time = values[f'T[{vehicle}][{origin}]']
                selected = max(range(len(breaks)-1), key=lambda h: values[f'period[{vehicle}][{origin},{h}]'])
                actual = next((h for h in range(len(breaks)-1) if breaks[h]-1e-9 <= time < breaks[h+1]), len(breaks)-2)
                # The retained TeX defines physical travel attributes at arrival time.
                # Auxiliary adjacent bins with identical attributes are equivalent.
                a = data['period'][str(selected)][origin][target]
                b = data['period'][str(actual)][origin][target]
                if any(a[k] != b[k] for k in ('time','energy','distance')):
                    mismatches.append({'vehicle':vehicle,'arc':[origin,target],'time':time,'selected_period':selected,'actual_period':actual})
        report.update(method='original_rows_before_search_cuts_plus_half_open_physical_periods',
                      complete_for_current_tex=True, physical_arcs_checked=checked,
                      period_mismatches=mismatches)
        report['passed'] = report['passed'] and not mismatches
        return report
    finally:
        model.dispose()


def _cargo(ctx, data, result):
    module = _get(ctx, 'load_module')(Path(_get(ctx, 'solver_path')).parent / 'selected_model_check.py', '_multi_cargo_checker')
    checks = []
    for item, candidate in _cases(data['test_cases'], result):
        d = item['model_data']
        expected = {(b,p) for b in d['B'] for p,c in d['c_bp'][b].items() if c <= d['q_b'][b]+d['c_b'][b]}
        keys = {f'{b},{p}': (b,p) for b,p in expected}
        if len(keys) != len(expected):
            raise ValueError('Ambiguous comma-delimited allocation identifiers')
        supplied = candidate['allocation']
        if not isinstance(supplied, dict) or set(supplied) - set(keys):
            raise ValueError('Extraneous or malformed allocation decisions')
        # Native result schema explicitly lists only nonzero allocations.
        allocation = {pair: _finite(supplied.get(key, 0), 'allocation.'+key) for key,pair in keys.items()}
        unserved = _mapping(candidate['unserved_by_order'], 'unserved_by_order')
        check = module.check_cargo(d, allocation, unserved, _finite(candidate['objective'], 'objective'))
        checks.append({'case_id': item['case_id'], **check})
    return {'passed': bool(checks) and all(x['passed'] for x in checks), 'complete_for_current_tex': True,
            'method': 'every_case_original_cargo_equations_with_explicit_sparse_zero_semantics',
            'cases': checks, 'optimization_performed': False}


def _routes(ctx, data, result):
    module = _get(ctx, 'load_module')(Path(_get(ctx, 'solver_path')).parent / 'selected_model_check.py', '_multi_fifo_checker')
    checks = []
    for item, candidate in _cases(data['model_cases'], result):
        routes = candidate['routes']
        if not isinstance(routes, list):
            raise ValueError('Routes must be a list')
        check = module.check_routes(item, routes, _finite(candidate['objective'], 'objective'))
        checks.append({'case_id': item['case_id'], **check})
    return {'passed': bool(checks) and all(x['passed'] for x in checks), 'complete_for_current_tex': True,
            'method': 'every_case_complete_fifo_route_event_replay', 'cases': checks,
            'optimization_performed': False}


def check_multi(ctx):
    pid = _get(ctx, 'problem_id')
    if pid not in SUPPORTED:
        return None
    data, candidate = _get(ctx, 'data'), _get(ctx, 'candidate')
    try:
        if pid == 'P0059':
            checker = _get(ctx, 'load_module')(Path(_get(ctx, 'solver_path')).parent / 'policy_checker.py', '_multi_policy_checker')
            answer = checker.check_policy(data, candidate)
            answer.update(optimization_performed=False, complete_for_current_tex=True)
            return answer
        return {'P0159':_budget,'P0160':_open_period,'P0411':_cargo,'P0415':_routes}[pid](ctx,data,candidate)
    except AlignmentError:
        raise
    except (KeyError, TypeError, ValueError, OverflowError, IndexError) as exc:
        return {'passed': False, 'errors': [str(exc)], 'error':str(exc),
                'check_completed':False, 'optimization_performed': False}
