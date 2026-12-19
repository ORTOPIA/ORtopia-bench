#!/usr/bin/env python3

"""Exact canonical full-horizon unit commitment MILP (solver.py)."""

import argparse

import json

import math

import time

import gurobipy as gp

from gurobipy import GRB



# Every coded constraint is checked; the accompanying review maps the complete TeX.

from pathlib import Path as _ValidationPath

import importlib.util as _validation_import

_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))

_validation=_validation_import.module_from_spec(_validation_spec)

_validation_spec.loader.exec_module(_validation)







def require(data, path):

    value = data

    for part in path.split('.'):

        if not isinstance(value, dict) or part not in value:

            raise ValueError('Missing required field: ' + path)

        value = value[part]

    return value





def check(condition, message):

    if not condition:

        raise ValueError(message)





def numeric(value, path):

    check(type(value) in (int, float) and math.isfinite(value), path + ': expected finite JSON number (not boolean)')





def array(value, dims, path, integer=False):

    if not dims:

        numeric(value, path)

        if integer:

            check(type(value) is int and value >= 1, path + ': expected integer >= 1')

        return

    check(isinstance(value, list) and len(value) == dims[0], path + ': expected array of length ' + str(dims[0]))

    for j, v in enumerate(value):

        array(v, dims[1:], path + '[' + str(j) + ']', integer)





def validate(data):

    for field in ('instance_id', 'size', 'generator'):

        check(isinstance(require(data, 'metadata.' + field), str), 'metadata.' + field + ': expected string')

    check(require(data, 'metadata.size') in ('small', 'medium', 'large'), 'metadata.size: invalid tier')

    for field in ('scale', 'seed'):

        check(type(require(data, 'metadata.' + field)) is int, 'metadata.' + field + ': expected integer')

    check(require(data, 'metadata.scale') >= 1, 'metadata.scale must be >= 1')

    H = require(data, 'horizon.H')

    check(type(H) is int and H >= 1, 'horizon.H must be integer >= 1')

    dt = require(data, 'horizon.delta_t')

    numeric(dt, 'horizon.delta_t')

    check(dt > 0, 'horizon.delta_t must be positive')

    sets = {}

    for s in ('G', 'I', 'B', 'L', 'W', 'P', 'D'):

        v = require(data, 'sets.' + s)

        check(isinstance(v, list) and all(isinstance(x, str) and x for x in v), 'sets.' + s + ': expected nonempty string identifiers')

        check(len(set(v)) == len(v), 'sets.' + s + ': duplicate identifiers')

        sets[s] = v

    check(bool(sets['B']), 'sets.B must be nonempty')

    for s in ('G', 'W', 'P', 'D'):

        path = 'incidence.' + s + '_by_bus'

        obj = require(data, path)

        check(isinstance(obj, dict) and set(obj) == set(sets['B']), path + ': keys must be exactly sets.B')

        for b, v in obj.items():

            check(isinstance(v, list) and all(isinstance(x, str) and x in sets[s] for x in v), path + '[' + b + ']: invalid subset')

            check(len(set(v)) == len(v), path + '[' + b + ']: duplicate identifiers')

    for field in ('start_bus', 'end_bus'):

        v = require(data, 'network.' + field)

        check(isinstance(v, list) and len(v) == len(sets['L']) and all(isinstance(b, str) and b in sets['B'] for b in v), 'network.' + field + ': expected |L| bus identifiers')

    check(require(data, 'network.reference_bus') in sets['B'], 'network.reference_bus must belong to B')

    dims = {}

    for f in ('vertex_cost', 'vertex_output'):

        dims['thermal.' + f] = [len(sets['G']), len(sets['I'])]

    for f in ('minimum_up_time', 'minimum_down_time', 'minimum_output', 'maximum_output', 'ramp_up', 'ramp_down', 'startup_ramp', 'shutdown_ramp'):

        dims['thermal.' + f] = [len(sets['G'])]

    for f in ('charging_efficiency', 'discharging_efficiency', 'charging_capacity', 'discharging_capacity', 'minimum_state', 'maximum_state'):

        dims['storage.' + f] = [len(sets['P'])]

    for f in ('susceptance', 'flow_capacity'):

        dims['network.' + f] = [len(sets['L'])]

    dims.update({'initial.commitment': [len(sets['G'])], 'initial.thermal_output': [len(sets['G'])], 'initial.storage_state': [len(sets['P'])], 'wind.available_power': [len(sets['W']), H], 'loads.demand': [len(sets['D']), H], 'penalties.load_shedding': [], 'penalties.grid_shedding': []})

    for path, shape in dims.items():

        array(require(data, path), shape, path, path in ('thermal.minimum_up_time', 'thermal.minimum_down_time'))

    for f in ('charging_efficiency', 'discharging_efficiency'):

        check(all(v > 0 for v in require(data, 'storage.' + f)), 'storage.' + f + ': efficiencies must be positive')

    for field, window in (('startup_history', 'minimum_up_time'), ('shutdown_history', 'minimum_down_time')):

        path = 'initial.' + field

        obj = require(data, path)

        check(isinstance(obj, dict) and set(obj) == set(sets['G']), path + ': keys must be exactly sets.G')

        for j, g in enumerate(sets['G']):

            array(obj[g], [data['thermal'][window][j] - 1], path + '[' + g + ']')

    return sets, H, dt





def build(data, sets, H, dt):

    m = gp.Model('canonical_full_horizon_unit_commitment')

    m.Params.TimeLimit = 3600

    m.Params.Threads = 2

    T = range(1, H + 1)

    G, I, B, L, W, P, D = (sets[k] for k in ('G', 'I', 'B', 'L', 'W', 'P', 'D'))

    th, st, net, ini = (data[k] for k in ('thermal', 'storage', 'network', 'initial'))

    V = {}

    for name, ids in [('x', G), ('u', G), ('v', G), ('p', G), ('g', W), ('c', W), ('pc', P), ('pd', P), ('s', P), ('f', L), ('theta', B), ('ls', B), ('gs', B)]:

        V[name] = m.addVars(ids, T, lb=0 if name in ('x', 'u', 'v', 'pc', 'pd', 'g', 'c', 'ls', 'gs') else -GRB.INFINITY, vtype=GRB.BINARY if name == 'x' else GRB.CONTINUOUS, name=name)

    V['w'] = m.addVars(G, I, T, lb=0, name='w')

    x, u, v, p, w = (V[n] for n in ('x', 'u', 'v', 'p', 'w'))

    q = gp.quicksum

    m.setObjective(dt * (q(th['vertex_cost'][j][k] * w[g, i, t] for j, g in enumerate(G) for k, i in enumerate(I) for t in T) + q(data['penalties']['load_shedding'] * V['ls'][b, t] + data['penalties']['grid_shedding'] * V['gs'][b, t] for b in B for t in T)), GRB.MINIMIZE)

    for j, g in enumerate(G):

        UT, DT = th['minimum_up_time'][j], th['minimum_down_time'][j]

        for t in T:

            tag = '[' + str(j) + ',' + str(t) + ']'

            xp = ini['commitment'][j] if t == 1 else x[g, t - 1]

            pp = ini['thermal_output'][j] if t == 1 else p[g, t - 1]

            m.addConstr(x[g, t] - xp == u[g, t] - v[g, t], 'commitment_transition' + tag)

            m.addConstr(q(u[g, tau] if tau >= 1 else ini['startup_history'][g][tau + UT - 2] for tau in range(t - UT + 1, t + 1)) <= x[g, t], 'minimum_up_time' + tag)

            m.addConstr(q(v[g, tau] if tau >= 1 else ini['shutdown_history'][g][tau + DT - 2] for tau in range(t - DT + 1, t + 1)) <= 1 - x[g, t], 'minimum_down_time' + tag)

            m.addConstr(p[g, t] == q(th['vertex_output'][j][k] * w[g, i, t] for k, i in enumerate(I)), 'thermal_interpolation' + tag)

            m.addConstr(q(w[g, i, t] for i in I) == x[g, t], 'interpolation_normalization' + tag)

            m.addConstr(p[g, t] >= th['minimum_output'][j] * x[g, t], 'thermal_lower' + tag)

            m.addConstr(p[g, t] <= th['maximum_output'][j] * x[g, t], 'thermal_upper' + tag)

            m.addConstr(p[g, t] - pp <= xp * th['ramp_up'][j] + (1 - xp) * th['startup_ramp'][j], 'ramp_up' + tag)

            m.addConstr(pp - p[g, t] <= x[g, t] * th['ramp_down'][j] + (1 - x[g, t]) * th['shutdown_ramp'][j], 'ramp_down' + tag)

    for j, wind in enumerate(W):

        for t in T:

            m.addConstr(V['g'][wind, t] + V['c'][wind, t] == data['wind']['available_power'][j][t - 1], 'wind_availability[%d,%d]' % (j, t))

    for j, store in enumerate(P):

        for t in T:

            tag = '[%d,%d]' % (j, t)

            pc, pd, s = (V[n][store, t] for n in ('pc', 'pd', 's'))

            prev = ini['storage_state'][j] if t == 1 else V['s'][store, t - 1]

            m.addConstr(s == prev + dt * (st['charging_efficiency'][j] * pc - pd / st['discharging_efficiency'][j]), 'storage_transition' + tag)

            m.addConstr(pc <= st['charging_capacity'][j], 'charging_upper' + tag)

            m.addConstr(pd <= st['discharging_capacity'][j], 'discharging_upper' + tag)

            m.addConstr(s >= st['minimum_state'][j], 'storage_lower' + tag)

            m.addConstr(s <= st['maximum_state'][j], 'storage_upper' + tag)

    incoming, outgoing = {b: [] for b in B}, {b: [] for b in B}

    for j, line in enumerate(L):

        sb, eb = net['start_bus'][j], net['end_bus'][j]

        incoming[eb].append(line)

        outgoing[sb].append(line)

        for t in T:

            tag = '[%d,%d]' % (j, t)

            f = V['f'][line, t]

            m.addConstr(f == net['susceptance'][j] * (V['theta'][eb, t] - V['theta'][sb, t]), 'dc_line_flow' + tag)

            m.addConstr(f >= -net['flow_capacity'][j], 'line_lower' + tag)

            m.addConstr(f <= net['flow_capacity'][j], 'line_upper' + tag)

    for t in T:

        m.addConstr(V['theta'][net['reference_bus'], t] == 0, 'reference_angle[%d]' % t)

    demand_index = {d: j for j, d in enumerate(D)}

    inc = data['incidence']

    for j, b in enumerate(B):

        for t in T:

            tag = '[%d,%d]' % (j, t)

            demand = sum(data['loads']['demand'][demand_index[d]][t - 1] for d in inc['D_by_bus'][b])

            thermal = q(p[g, t] for g in inc['G_by_bus'][b])

            m.addConstr(V['ls'][b, t] <= demand, 'load_shedding_upper' + tag)

            m.addConstr(V['gs'][b, t] <= thermal, 'grid_shedding_upper' + tag)

            m.addConstr(thermal + q(V['g'][ww, t] for ww in inc['W_by_bus'][b]) + q(V['pd'][pp, t] for pp in inc['P_by_bus'][b]) + q(V['f'][ll, t] for ll in incoming[b]) + V['ls'][b, t] == demand + q(V['f'][ll, t] for ll in outgoing[b]) + q(V['pc'][pp, t] for pp in inc['P_by_bus'][b]) + V['gs'][b, t], 'nodal_balance' + tag)

    m.update()

    return m, V





def status_name(code):

    for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT'):

        if getattr(GRB, name, None) == code:

            return name

    return 'STATUS_' + str(code)





def safe_attr(m, attr):

    try:

        value = m.getAttr(attr)

        if isinstance(value, (int, float)) and math.isfinite(value):

            return value

    except (gp.GurobiError, AttributeError):

        pass

    return None





def main():

    parser = argparse.ArgumentParser()

    parser.add_argument('--instance', required=True)

    parser.add_argument('--output', required=True)

    parser.add_argument('--time-limit', default=3600, type=float)

    parser.add_argument('--validate-only', action='store_true')

    args = parser.parse_args()

    if args.time_limit != 3600:parser.error("Current collection requires3600seconds per instance")

    start = time.monotonic()

    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {}, 'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': {'raw_status': None, 'status_rechecks': [], 'diagnostics_skipped_due_to_budget': [], 'numerical_warnings': [], 'formulation_choice': 'Canonical full-horizon MILP. Canonical H>=1 and delta_t>0 take precedence over the specification-only 24-period specialization. No additional restrictions or costs.'}, 'error': None}

    meta = result['solver_metadata']

    m = None

    def remaining():

        return max(0.0, args.time_limit - (time.monotonic() - start) - 0.15)

    def callback(model, where):

        if where == GRB.Callback.MESSAGE:

            message = model.cbGet(GRB.Callback.MSG_STRING).strip()

            if any(word in message.lower() for word in ('warning', 'numerical', 'ill-condition', 'quad precision')):

                meta['numerical_warnings'].append(message)

        if remaining() <= 0:

            model.terminate()

    try:

        check(math.isfinite(args.time_limit) and args.time_limit > 0, '--time-limit must be finite and positive')

        with open(args.instance, encoding='utf-8') as f:

            data = json.load(f)

        require(data, 'metadata.instance_id')

        result['instance_id'] = data['metadata']['instance_id']

        if data.get('thermal_dispatch_encoding')=='metered_chp_devices_v1':
            import metered_thermal,sys
            if args.validate_only:
                result.update(status='VALIDATED',source_model=metered_thermal.dimensions(data))
            else:
                result=metered_thermal.solve(data,sys.modules[__name__],remaining())
                result['instance_id']=data['metadata']['instance_id']
            return
        sets, H, dt = validate(data)

        m, V = build(data, sets, H, dt)

        meta['gurobi_version'] = list(gp.gurobi.version())

        meta['coefficient_statistics'] = {}

        for attr in ('NumVars', 'NumConstrs', 'NumNZs', 'NumBinVars', 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):

            value = safe_attr(m, attr)

            if value is not None:

                meta['coefficient_statistics'][attr] = value

        try:

            m.Params.InfUnbdInfo = 1

        except gp.GurobiError as exc:

            meta['inf_unbd_info_error'] = str(exc)

        m.Params.TimeLimit = remaining()

        if args.validate_only:

            result['status'] = 'VALIDATED'

            meta['raw_status'] = m.Status

        else:

            m.optimize(callback)

            if m.Status == GRB.INF_OR_UNBD:

                meta['initial_status'] = {'raw_status': m.Status, 'status': status_name(m.Status)}

                if remaining() > 0.05:

                    m.Params.DualReductions = 0

                    m.reset()

                    limit = remaining()

                    m.Params.TimeLimit = limit

                    m.optimize(callback)

                    meta['status_rechecks'].append({'parameter_changes': {'DualReductions': 0, 'TimeLimit': limit}, 'raw_status': m.Status, 'status': status_name(m.Status), 'incumbent_found': m.SolCount > 0})

                else:

                    meta['diagnostics_skipped_due_to_budget'].append('INF_OR_UNBD recheck')

            meta['raw_status'] = m.Status

            result['status'] = status_name(m.Status)

            meta['sol_count'] = m.SolCount

            if m.SolCount > 0:

                result['validation']=_validation.audit_gurobi_model(m)

                result['decision_values']={v.VarName:v.X for v in m.getVars()}

                if not result['validation']['passed']:result['status']='validation_failed'

                result['objective_value'] = safe_attr(m, 'ObjVal')

                result['mip_gap'] = safe_attr(m, 'MIPGap')

                # Records retain all indices without ambiguous string concatenation.

                result['variables'] = {name: [{'indices': list(key), 'value': var.X} for key, var in family.items()] for name, family in V.items()}

                if remaining() > 0:

                    for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):

                        value = safe_attr(m, attr)

                        if value is not None:

                            meta[key] = value

                else:

                    meta['diagnostics_skipped_due_to_budget'].append('solution quality')

            if m.Status == GRB.INFEASIBLE:

                if remaining() > 0.1:

                    try:

                        m.Params.TimeLimit = remaining()

                        m.computeIIS(callback)

                        meta['iis_constraint_names'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]

                        meta['iis_variable_bounds'] = [{'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)} for v in m.getVars() if v.IISLB or v.IISUB]

                        meta['iis_minimal'] = bool(m.IISMinimal)

                    except Exception as exc:

                        meta['iis_error'] = str(exc)

                else:

                    meta['diagnostics_skipped_due_to_budget'].append('IIS')

            if m.Status == GRB.UNBOUNDED:

                if remaining() > 0.1:

                    try:

                        ray = m.getAttr('UnbdRay', m.getVars())

                        meta['unbounded_ray'] = [{'variable': v.VarName, 'value': r} for v, r in zip(m.getVars(), ray) if r != 0]

                    except (gp.GurobiError, AttributeError) as exc:

                        meta['unbounded_ray_unavailable'] = str(exc)

                else:

                    meta['diagnostics_skipped_due_to_budget'].append('unbounded ray')

    except Exception as exc:

        result['status'] = 'ERROR'

        result['error'] = type(exc).__name__ + ': ' + str(exc)

        if m is not None:

            meta['raw_status'] = safe_attr(m, 'Status')

    finally:

        result['runtime_seconds'] = time.monotonic() - start

        with open(args.output, 'w', encoding='utf-8') as f:

            json.dump(result, f, ensure_ascii=False, allow_nan=False)

            f.write('\n')





def solve(data):
    if data.get('thermal_dispatch_encoding')=='metered_chp_devices_v1':
        import metered_thermal,sys
        return metered_thermal.solve(data,sys.modules[__name__],3600)


    m,V=build(data,*validate(data))

    m.Params.TimeLimit=3600;m.Params.Threads=2

    m.optimize()

    validation=_validation.audit_gurobi_model(m) if m.SolCount else None

    return {'status':'validation_failed' if validation is not None and not validation['passed'] else status_name(m.Status).lower(),

            'objective_value':m.ObjVal if m.SolCount else None,

            'decision_values':{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},

            'validation':validation,'bound':safe_attr(m,'ObjBound'),'gap':safe_attr(m,'MIPGap') if m.SolCount else None}



if __name__ == '__main__':

    main()

