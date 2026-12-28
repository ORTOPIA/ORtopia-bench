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
    # Old route tables omit unavailable equipment fixed by equal bounds,
    # and the raw plug deficit uniquely fixed by a linear identity.
    derived=[]
    if set(values).issubset(names) and not ctx.get('strict_names') and not ctx.get('name_map'):
        for variable in model.getVars():
            if variable.VarName not in values and variable.LB==variable.UB:
                values[variable.VarName]=variable.LB;derived.append(variable.VarName)
        for variable in model.getVars():
            name=variable.VarName
            if name in values or not name.startswith('plug_deficit_'):continue
            column=model.getCol(variable)
            if column.size()!=1:continue
            row=column.getConstr(0)
            if row.Sense!='=':continue
            expr=model.getRow(row)
            terms=[(expr.getVar(j).VarName,expr.getCoeff(j)) for j in range(expr.size())
                   if expr.getVar(j).VarName!=name]
            if all(label in values for label,_ in terms):
                values[name]=(row.RHS-sum(values[label]*coeff for label,coeff in terms))/column.getCoeff(0)
                derived.append(name)
    aligned = align_variable_values(ctx, names, values, 'multi_case.decisions')
    # The subsequent physical-period audit reads these exact canonical names.
    values.clear()
    values.update(aligned)
    checker = _get(ctx, 'load_module')(Path(_get(ctx, 'solver_path')).parent / 'constraint_validation.py', '_multi_current_validation')
    report = checker.audit_gurobi_model(model, values=values)
    if derived:report['values_implied_by_bounds_or_identity']=derived
    def linear(expr):
        return expr.getConstant() + sum(expr.getCoeff(i) * values[expr.getVar(i).VarName] for i in range(expr.size()))
    expr = model.getObjective()
    actual = (linear(expr.getLinExpr()) + sum(expr.getCoeff(i) * values[expr.getVar1(i).VarName] * values[expr.getVar2(i).VarName] for i in range(expr.size()))) if isinstance(expr, gp.QuadExpr) else linear(expr)
    error = abs(actual - _finite(objective, 'objective'))
    report.update(objective_recomputed=actual, objective_error=error, optimization_performed=False)
    report['passed'] = bool(report['passed'] and math.isfinite(actual) and error <= 1e-5)
    return report


def _charging_routes(data,branch):
    # In this representation a route explicitly identifies its scenario
    # and its exact set of charging stops. Expand these as indicator
    # coordinates, including the mandatory/optional subset layout.
    import charging_options
    if (data.get('charging_option_layout')!='mandatory-stop-subsets-v1'
            or set(branch)-{'budget_index','objective','capital_cost','operating_cost','routes',
                            'nc_jc','np_jc','ns_j','beta_t','gamma_tj','y_bc'}):
        raise ValueError('Unsupported budget route representation')
    cfg=data['charging_options'];expanded=charging_options.options_input(data)
    out={}
    def put(key,value):
        if key in out:raise ValueError('Duplicate charging coordinate')
        out[key]=value
    for family,name in [('ns_j','ns'),('beta_t','beta')]:
        for key,val in branch[family].items():put(f'{name}_{key}',val)
    for family,name in [('gamma_tj','gamma'),('nc_jc','ncjc'),('np_jc','npjc'),('y_bc','ybc')]:
        for key,values in branch[family].items():
            for suffix,val in values.items():put(f'{name}_{key}_{suffix}',val)
    for route in branch['routes']:
        if set(route)!={'route_id','y_r','Z_r','n_brbc','nv_rb','scenarios','nc_ct','nc_b','nc_jrc',
                        'y_rb','y_rbc','xi_jrc','xi_jrbc','y_jrbc','eta_jrc1','eta_jrc2'}:
            raise ValueError('Unexpected route item')
        r=route['route_id'];put(f'yr_{r}',route['y_r']);put(f'Z_{r}',route['Z_r'])
        for field,name in [('nv_rb','nv'),('y_rb','yrb')]:
            for bus,val in route[field].items():put(f'{name}_{r}_{bus}',val)
        for field,name in [('n_brbc','n'),('y_rbc','yrbc')]:
            for bus,values in route[field].items():
                if set(values)!={'1'}:raise ValueError('Non-unique charger index')
                put(f'{name}_{r}_{bus}_1',values['1'])
        for field,name in [('nc_ct','ncct'),('nc_b','ncb'),('nc_jrc','ncjrc'),
                           ('xi_jrc','xi'),('eta_jrc1','eta1'),('eta_jrc2','eta2')]:
            for site,val in route[field].items():put(f'{name}_{site}_{r}_1',val)
        for field,name in [('xi_jrbc','xib'),('y_jrbc','yjrbc')]:
            for site,values in route[field].items():
                for bus,val in values.items():put(f'{name}_{site}_{r}_{bus}_1',val)
        if set(route['scenarios'])!={bus for bus,q in route['y_rb'].items() if q==1}:
            raise ValueError('Scenario choices differ from active bus types')
        for bus in route['y_rb']:
            source=expanded['feasible_charging_scenarios'][f'route_{r}']['bus_'+bus]['charger_1']
            chosen=route['scenarios'].get(bus);selected=set()
            if chosen is not None:
                sid=chosen['scenario_id'];stops=chosen['required_charging_stops']
                if type(sid) is not int or sid<1 or len(stops)!=len(set(stops)):raise ValueError('Charging subset')
                if (r,bus,1)==(cfg['route'],cfg['bus'],cfg['charger']):
                    if sid>1<<len(cfg['optional']):raise ValueError('Scenario code')
                    selected={1}|{i+2 for i in range(len(cfg['optional'])) if (sid-1)&(1<<i)}
                else:selected={sid}
                actual={row['scenario_id'] for row in source}
                implied={j for row in source if row['scenario_id'] in selected for j in row['required_charging_stops']}
                if not selected<=actual or implied!=set(stops):raise ValueError('Scenario/stop disagreement')
            for row in source:
                sid=row['scenario_id'];active=int(sid in selected)
                put(f'ysrbc_{r}_{bus}_1_{sid}',active)
                for j in row['required_charging_stops']:put(f'ysjrbc_{j}_{r}_{bus}_1_{sid}',active)
    return dict(branch,decisions=out,objective_value=branch['objective'])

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
        if 'decisions' not in branch and 'routes' in branch:
            branch=_charging_routes(data,branch)
        if 'decisions' not in branch and 'n_brbc' in branch:
            # Split submission by variable family and comma-separated index.
            # The full registered model and the original budget rows are
            # still checked, including completeness of all coordinates.
            prefix={'n_brbc':'n','y_rbc':'yrbc','y_rb':'yrb','y_bc':'ybc','y_r':'yr',
                    'nv_rb':'nv','Z_r':'Z','y_rbc_s':'ysrbc','y_jrbc_s':'ysjrbc','y_jrbc':'yjrbc',
                    'nc_jrc_b':'ncb','nc_jrc_ct':'ncct','xi_jrc':'xi','xi_jrbc':'xib',
                    'eta_jrc1':'eta1','eta_jrc2':'eta2','nc_jrc':'ncjrc','nc_jc':'ncjc',
                    'np_jc':'npjc','ns_j':'ns','beta_t':'beta','gamma_tj':'gamma','alpha_jc':'alpha'}
            flat={}
            for key,mapping in branch.items():
                if key in ('budget_index','objective','capital_cost','operational_cost'):continue
                if key not in prefix or not isinstance(mapping,dict):raise ValueError('Unknown budget branch field')
                for idx,value in mapping.items():
                    name=prefix[key]+'_'+idx.replace(',','_')
                    if name in flat:raise ValueError('Duplicate budget coordinate')
                    flat[name]=value
            branch=dict(branch,decisions=flat,objective_value=branch['objective'])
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
