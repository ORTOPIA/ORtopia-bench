"""Build the reviewed model, stop BEFORE optimize, and audit supplied values."""
import contextlib, inspect, math, os, runpy, sys
from field_alignment import AlignmentError, align_variable_values

class Captured(BaseException):

    def __init__(self, model):
        self.model = model

def flatten(values):
    if not isinstance(values, dict):
        return None
    if all((isinstance(v, (int, float)) and (not isinstance(v, bool)) for v in values.values())):
        return values
    if values and all((isinstance(v, dict) for v in values.values())):
        result = {}
        for group in values.values():
            sub = flatten(group)
            if sub is None or set(result).intersection(sub):
                return None
            result.update(sub)
        return result
    return None

def project_fixed_zeros(ctx, model, names, values, source):
    """Recognize a strict subset omitting only model-proven zero columns.

    Proofs use bounds and homogeneous linear rows only. No submitted value,
    objective, incumbent, numerical tolerance or optimization participates.
    """
    if not ctx.get('verify_fixed') or not isinstance(values, dict) or not values:
        return values
    if ctx.get('variable_rules') or ctx.get('auxiliary_names') or not values.keys() < set(names):
        return values
    if any(type(x) not in (int, float) for x in values.values()):
        return values
    columns = {v.index: v for v in model.getVars() if v.VarName not in values}
    if len(columns) != len(names) - len(values):
        return values
    proven = {}
    pending = {}
    for i, v in columns.items():
        if v.VType not in ('B', 'C', 'I'):
            return values
        if v.LB == 0 and v.UB == 0:
            proven[i] = 'fixed_bounds'
        else:
            pending[i] = v
    while pending:
        resolved = {}
        for i, v in pending.items():
            col = model.getCol(v)
            for j in range(col.size()):
                row = col.getConstr(j)
                coeff = col.getCoeff(j)
                if row.RHS != 0 or not coeff or not math.isfinite(coeff):
                    continue
                # All other terms must already be proved zero. A one-sided
                # row needs the opposite zero bound on this same variable.
                if row.Sense == '<':
                    if (v.LB if coeff > 0 else v.UB) != 0:
                        continue
                elif row.Sense == '>':
                    if (v.UB if coeff > 0 else v.LB) != 0:
                        continue
                elif row.Sense != '=':
                    continue
                expr = model.getRow(row)
                if all(expr.getVar(h).index == i or expr.getVar(h).index in proven
                       for h in range(expr.size())):
                    resolved[i] = row.ConstrName
                    break
        if not resolved:
            return values
        proven.update(resolved)
        for i in resolved:
            del pending[i]
    ctx.setdefault('fixed_proofs', []).append(dict(
        source=source, submitted_count=len(values), fixed_count=len(proven),
        fixed_by_bounds=sum(r == 'fixed_bounds' for r in proven.values()),
        examples=[dict(name=columns[i].VarName, value=0, proof=proven[i]) for i in list(proven)[:30]]))
    # Use a private evaluation vector. The original packet is never edited.
    return {**values, **{v.VarName: 0 for v in columns.values()}}


def candidate_values(ctx, model, candidate, case_index=0):
    names = [v.VarName for v in model.getVars()]
    supplied = []
    for key in ('decision_values', 'variables', 'primal_values', 'decisions', 'all_variable_values'):
        if key in candidate and candidate[key]:
            supplied.append((key, candidate[key]))
    if 'variable_names' in candidate or 'values' in candidate:
        raw_names, raw_values = (candidate['variable_names'], candidate['values'])
        if len(raw_names) != len(raw_values) or len(set(raw_names)) != len(raw_names):
            raise AlignmentError('Variable-name and value arrays must have equal length and unique names.')
        supplied.append(('variable_names/values', dict(zip(raw_names, raw_values))))
    if isinstance(candidate.get('full_native_audit'), dict) and 'variables' in candidate['full_native_audit']:
        supplied.append(('full_native_audit.variables', candidate['full_native_audit']['variables']))
    aligned = []
    for key, raw in supplied:
        raw = project_fixed_zeros(ctx, model, names, raw, key)
        values = align_variable_values(ctx, names, raw, key)
        ordered = [values[name] for name in names] if isinstance(values, dict) else values
        if aligned and any((abs(float(a) - float(b)) > 1e-08 for a, b in zip(aligned[0][2], ordered))):
            raise AlignmentError('The candidate contains conflicting decision representations.', source=key)
        aligned.append((values, key, ordered))
    if aligned:
        return (aligned[0][0], aligned[0][1])
    if isinstance(candidate.get('validation'), dict) and 'decisions' in candidate['validation']:
        return (align_variable_values(ctx, names, candidate['validation']['decisions'], 'validation.decisions'), 'validation.decisions')
    for key in ('solver_return', 'solver_result', 'result'):
        if isinstance(candidate.get(key), dict):
            return candidate_values(ctx, model, candidate[key], case_index)
    if isinstance(candidate.get('models'), list) and len(candidate['models']) > case_index:
        values = candidate['models'][case_index].get('decision_values')
        if values is not None:
            return (align_variable_values(ctx, names, values, 'models.decision_values'), 'models.decision_values')
    if candidate and all((type(v) in (int, float) for v in candidate.values())):
        return (align_variable_values(ctx, names, candidate, 'root_variable_map'), 'root_variable_map')
    raise ValueError('Provide all model variables as decision_values: {variable_name: number}. Missing values cannot be taken from a reference solution.')

def objective_value(model, values):
    import gurobipy as gp
    vs = model.getVars()
    a = [float(values[v.VarName]) for v in vs] if isinstance(values, dict) else list(map(float, values))
    if not all((math.isfinite(x) for x in a)):
        raise ValueError('Nonfinite candidate variable')

    def lin(e):
        return math.fsum([e.getConstant()] + [e.getCoeff(i) * a[e.getVar(i).index] for i in range(e.size())])
    e = model.getObjective()
    if isinstance(e, gp.QuadExpr):
        return math.fsum([lin(e.getLinExpr())] + [e.getCoeff(i) * a[e.getVar1(i).index] * a[e.getVar2(i).index] for i in range(e.size())])
    return lin(e)

def _self_loop_projection(ctx,model,candidate):
    """Count extensions of an off-diagonal transit plan, without choosing one."""
    import itertools,math
    raw=candidate.get('decision_values')
    if (not isinstance(raw,dict) or len(raw)>=model.NumVars or ctx.get('name_map')
            or ctx.get('export_values') or ctx.get('strict_names') or model.NumQNZs or model.IsMultiObj
            or model.NumPWLObjVars or model.NumQConstrs or model.NumGenConstrs or model.NumSOS):return
    data=ctx['data']
    if not all(k in data for k in ('H','N','T')):return
    loops={f'z_{h}_{h}' for h in data['H']}|{f'{g}_{t}_{h}_{h}'
        for g in ('x','y') for t in data['T'] for h in data['N']}
    cols=model.getVars();by_name={v.VarName:v for v in cols}
    if len(cols)!=len(by_name) or not raw.keys()<=by_name.keys():return
    missing=by_name.keys()-raw.keys()
    if not missing<=loops or not all(type(v) in (float,int) and math.isfinite(v) for v in raw.values()):return
    absent=[by_name[key] for key in sorted(missing)]
    if not all(v.VType=='B' and v.LB==0 and v.UB==1 and v.Obj==0 for v in absent):return
    domains={key:{0,1} for key in missing}
    coupled=[]
    for c in model.getConstrs():
        expr=model.getRow(c)
        terms=[(expr.getVar(i).VarName,expr.getCoeff(i)) for i in range(expr.size())]
        left={key:coeff for key,coeff in terms if key in missing}
        if left:
            rhs=c.RHS-math.fsum(raw[key]*coeff for key,coeff in terms if key in raw)
            if not math.isfinite(rhs):return
            coupled.append((c,left,c.Sense,rhs))
    def holds(terms,sense,rhs,point):
        gap=math.fsum(point[key]*coef for key,coef in terms.items())-rhs
        return (gap if sense=='<' else -gap if sense=='>' else abs(gap))<=1e-5
    for _,terms,sense,rhs in coupled:
        if len(terms)==1:
            name=next(iter(terms))
            domains[name]&={bit for bit in (0,1) if holds(terms,sense,rhs,{name:bit})}
    if not all(domains.values()):return
    active=sorted({key for _,terms,_,_ in coupled for key in terms if len(domains[key])>1})
    if len(active)>14:return
    fixed={key:next(iter(values)) for key,values in domains.items() if len(values)==1}
    count=0
    for bits in itertools.product((0,1),repeat=len(active)):
        values=dict(fixed);values.update(zip(active,bits))
        count+=int(all(holds(terms,sense,rhs,values) for _,terms,sense,rhs in coupled))
    if not count:return
    isolated=len(missing)-len(active)-len(fixed)
    model.remove([item[0] for item in coupled])
    model.remove(absent);model.update()
    return dict(omitted_self_loops=len(absent),verified_rows=len(coupled),inactive_columns=isolated,
                feasible_extensions=count*(1<<isolated),objective_independent=True,values_assigned=False)

def audit_capture(ctx, invoke, candidate, case_index=0):
    import gurobipy as gp
    old_opt, old_dispose = (gp.Model.optimize, gp.Model.dispose)
    model = None

    def stop(m, *a, **kw):
        nonlocal model
        m.update()
        model = m
        raise Captured(m)
    gp.Model.optimize = stop
    gp.Model.dispose = lambda m: None
    try:
        try:
            returned = invoke()
            if isinstance(returned, gp.Model):
                model = returned
            elif isinstance(returned, tuple) and returned and isinstance(returned[0], gp.Model):
                model = returned[0]
            elif model is None:
                raise ValueError('No full Gurobi model captured; this entry requires a dedicated checker')
        except Captured as event:
            model = event.model
        model.update()
        expected = ctx['pair_spec'].get('model_counts', [])
        if expected and case_index < len(expected):
            actual = {'variables': model.NumVars, 'linear': model.NumConstrs, 'quadratic': model.NumQConstrs, 'general': model.NumGenConstrs, 'sos': model.NumSOS}
            if actual != expected[case_index]:
                raise ValueError('Rebuilt model counts differ from reviewed execution: ' + str(actual) + ' != ' + str(expected[case_index]))
        projection = _self_loop_projection(ctx,model,candidate)
        values, source = candidate_values(ctx, model, candidate, case_index)
        if isinstance(values, dict) and set(values) != {v.VarName for v in model.getVars()}:
            raise ValueError('Missing or unknown candidate variable names')
        checked = ctx['audit_model'](model, values=values)
        checked['decision_source'] = source
        if projection:checked['self_loop_projection']=projection
        if checked['passed']:
            checked['objective_recomputed'] = objective_value(model, values)
        if ctx.get('export_values'):
            if not checked['passed']:
                raise ValueError('Cannot export an infeasible point')
            ctx['exported_values'] = values if isinstance(values, dict) else {v.VarName: float(values[v.index]) for v in model.getVars()}
        return checked
    finally:
        gp.Model.optimize = old_opt
        gp.Model.dispose = old_dispose
        if model is not None:
            old_dispose(model)

def check_generic(ctx):
    pid, data, candidate = (ctx['problem_id'], ctx['data'], ctx['candidate'])
    entry = ctx['solver_path']
    adapter = ctx['pair_spec']['adapter']
    sys.path.insert(0, str(entry.parent))
    if not ctx.get('arbitrary_instance') and len(ctx['pair_spec'].get('model_counts', [])) != 1:
        raise ValueError('Multiple-model execution requires the reviewed dedicated replay adapter')
    for key in adapter.get('input_keys', []):
        data = data[key]

    def invoke():
        if adapter.get('kind') == 'cli':
            mapping = {'instance': str(ctx['instance_path']), 'output': str(ctx['scratch'] / 'unused_solver_output.json'), 'time_limit': '3600'}
            sys.argv = [str(entry)] + [str(x).format(**mapping) for x in adapter['arguments']]
            return runpy.run_path(str(entry), run_name='__main__')
        mod = ctx['load_module'](entry)
        fn = getattr(mod, adapter.get('function', 'solve'))
        kwargs = dict(adapter.get('kwargs', {}))
        kwargs.pop('warm_start_path', None)
        sig = inspect.signature(fn)
        for key in ('time_limit', 'time_limit_seconds', 'seconds', 'timelimit'):
            if key in sig.parameters and key not in kwargs:
                kwargs[key] = 3600
        return fn(str(ctx['instance_path']) if adapter.get('kind') == 'import_path' else data, **kwargs)
    check = audit_capture(ctx, invoke, candidate)
    return {'passed': check['passed'], 'method': 'gurobi_model_rows_replayed_without_optimization', 'checks': check}
