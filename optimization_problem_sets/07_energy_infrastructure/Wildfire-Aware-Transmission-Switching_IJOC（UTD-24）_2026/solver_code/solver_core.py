#!/usr/bin/env python3
"""solver.py: exact deterministic node-level formulation (12)."""
import argparse
import json
import math
import time
import gurobipy as gp
from gurobipy import GRB


def field(data, path):
    value = data
    for key in path.split('.'):
        if not isinstance(value, dict) or key not in value:
            raise ValueError('Missing required field: ' + path)
        value = value[key]
    return value


def number(x, path):
    if isinstance(x, bool) or not isinstance(x, (int, float)) or not math.isfinite(x):
        raise ValueError(path + ' must be a finite real scalar')
    return x


def array(data, path, length=None):
    x = field(data, path)
    if not isinstance(x, list) or (length is not None and len(x) != length):
        raise ValueError('%s must be an array of length %s' % (path, length))
    return x


def identifiers(x, path, universe=None):
    if not isinstance(x, list) or any(not isinstance(v, str) or not v for v in x):
        raise ValueError(path + ' must contain nonempty string identifiers')
    if len(set(x)) != len(x):
        raise ValueError(path + ' contains duplicate identifiers')
    if universe is not None and not set(x).issubset(universe):
        raise ValueError(path + ' contains unknown identifiers')
    return x


def validate(data):
    for path in ['metadata.instance_id', 'metadata.generator', 'metadata.size', 'node.id', 'node.parent_id']:
        x = field(data, path)
        if not isinstance(x, str) or (path.startswith('node.') and not x):
            raise ValueError(path + ' must be a string (nonempty for node identifiers)')
    if field(data, 'metadata.size') not in ['small', 'medium', 'large']:
        raise ValueError('Invalid metadata.size')
    for path in ['metadata.scale', 'metadata.seed']:
        if type(field(data, path)) is not int:
            raise ValueError(path + ' must be an integer')
    if field(data, 'metadata.scale') < 1:
        raise ValueError('metadata.scale must be positive')
    N = identifiers(array(data, 'sets.buses'), 'sets.buses')
    L = identifiers(array(data, 'sets.lines'), 'sets.lines')
    G = identifiers(array(data, 'sets.generators'), 'sets.generators')
    H = identifiers(array(data, 'sets.objective_generators'), 'sets.objective_generators', set(G))
    for path in ['topology.from_bus', 'topology.to_bus']:
        x = array(data, path, len(L))
        if any(not isinstance(v, str) or v not in set(N) for v in x):
            raise ValueError(path + ' must reference supplied buses')
    for i, row in enumerate(array(data, 'topology.bus_generators', len(N))):
        identifiers(row, 'topology.bus_generators[%d]' % i, set(G))
    for path in ['cost.load_shedding', 'angle.lower', 'angle.upper']:
        number(field(data, path), path)
    families = [('cost.generation', len(H)), ('bus.demand', len(N))]
    families += [('line.' + k, len(L)) for k in ['susceptance', 'availability', 'flow_lower', 'flow_upper', 'node_max_rating', 'node_nominal_rating']]
    families += [('generator.' + k, len(G)) for k in ['lower', 'upper', 'ramp_up', 'ramp_down', 'parent_generation']]
    for path, length in families:
        for i, v in enumerate(array(data, path, length)):
            number(v, '%s[%d]' % (path, i))
            if path == 'line.availability' and (type(v) is not int or v not in (0, 1)):
                raise ValueError('line.availability entries must be integers 0 or 1')
    M = [abs(b * (data['angle']['upper'] - data['angle']['lower'])) for b in data['line']['susceptance']]
    for v in M:
        number(v, 'Computed M')
    if 'derived' in data:
        if not isinstance(data['derived'], dict):
            raise ValueError('derived must be an object')
        if 'M' in data['derived']:
            for i, v in enumerate(array(data, 'derived.M', len(L))):
                number(v, 'derived.M')
                if v < 0 or not math.isclose(v, M[i], rel_tol=1e-12, abs_tol=0.0):
                    raise ValueError('derived.M[%d] disagrees with its defining rule' % i)
    return N, L, G, H, M


def build(data, indices):
    N, L, G, H, M = indices
    m = gp.Model('node_formulation_12')
    theta = m.addVars(N, lb=-GRB.INFINITY, name='theta')
    delta = m.addVars(N, lb=0, name='Delta')
    p = m.addVars(G, lb=0, name='p')
    f = m.addVars(L, lb=-GRB.INFINITY, name='f')
    z = m.addVars(L, vtype=GRB.BINARY, name='z')
    o = m.addVars(L, vtype=GRB.BINARY, name='o')
    m.setObjective(gp.quicksum(data['cost']['generation'][i]*p[g] for i, g in enumerate(H)) + data['cost']['load_shedding']*gp.quicksum(delta.values()), GRB.MINIMIZE)
    outgoing = {b: [] for b in N}
    incoming = {b: [] for b in N}
    for i, l in enumerate(L):
        outgoing[data['topology']['from_bus'][i]].append(l)
        incoming[data['topology']['to_bus'][i]].append(l)
    for i, b in enumerate(N):
        m.addConstr(theta[b] >= data['angle']['lower'], name='12b_angle_lower[%d]' % i)
        m.addConstr(theta[b] <= data['angle']['upper'], name='12b_angle_upper[%d]' % i)
        m.addConstr(gp.quicksum(f[l] for l in outgoing[b])-gp.quicksum(f[l] for l in incoming[b])+gp.quicksum(p[g] for g in data['topology']['bus_generators'][i])+delta[b] == data['bus']['demand'][i], name='12c_bus_balance[%d]' % i)
    a = data['line']
    for i, l in enumerate(L):
        m.addConstr(f[l] >= a['flow_lower'][i]*z[l], name='12d_capacity_lower[%d]' % i)
        m.addConstr(f[l] <= a['flow_upper'][i]*z[l], name='12d_capacity_upper[%d]' % i)
        m.addConstr(z[l] <= a['availability'][i], name='12e_availability[%d]' % i)
        dc = a['susceptance'][i]*(theta[data['topology']['from_bus'][i]]-theta[data['topology']['to_bus'][i]])-f[l]
        relax = (2-z[l]-a['availability'][i])*M[i]
        m.addConstr(dc+relax >= 0, name='12f_switched_dc_lower[%d]' % i)
        m.addConstr(dc-relax <= 0, name='12g_switched_dc_upper[%d]' % i)
        rating = (a['node_max_rating'][i]-a['node_nominal_rating'][i])*o[l]
        m.addConstr(f[l]-rating <= a['node_nominal_rating'][i], name='12k_overload_upper[%d]' % i)
        m.addConstr(f[l]+rating >= -a['node_nominal_rating'][i], name='12l_overload_lower[%d]' % i)
    a = data['generator']
    for i, g in enumerate(G):
        m.addConstr(p[g] >= a['lower'][i], name='12h_generation_lower[%d]' % i)
        m.addConstr(p[g] <= a['upper'][i], name='12h_generation_upper[%d]' % i)
        m.addConstr(p[g]-a['parent_generation'][i] <= a['ramp_up'][i], name='12i_upward_ramp[%d]' % i)
        m.addConstr(a['parent_generation'][i]-p[g] <= a['ramp_down'][i], name='12j_downward_ramp[%d]' % i)
    m.update()
    return m, {'theta': theta, 'Delta': delta, 'p': p, 'f': f, 'z': z, 'o': o}


def status_name(code):
    for name in ['LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT']:
        if getattr(GRB, name, None) == code:
            return name
    return 'STATUS_%d' % code


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    start = time.monotonic()
    remaining = lambda: max(0.0, args.time_limit-(time.monotonic()-start)-0.15)
    meta = {'raw_status': None, 'formulation': 'Complete directly solvable formulation (12); experimental use not explicitly established', 'status_rechecks': [], 'warnings': [], 'diagnostics_skipped_due_to_budget': []}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {}, 'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': meta, 'error': None}
    m = None
    try:
        if not math.isfinite(args.time_limit) or args.time_limit < 0:
            raise ValueError('--time-limit must be finite and nonnegative')
        with open(args.instance, encoding='utf-8') as stream:
            data = json.load(stream)
        result['instance_id'] = data['metadata']['instance_id']
        indices = validate(data)
        m, variables = build(data, indices)
        meta['gurobi_version'] = list(gp.gurobi.version())
        meta['coefficient_statistics'] = {}
        for attr in ['NumVars', 'NumConstrs', 'NumNZs', 'NumBinVars', 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound']:
            try:
                value = m.getAttr(attr)
                if math.isfinite(value):
                    meta['coefficient_statistics'][attr] = value
            except (gp.GurobiError, AttributeError):
                pass
        try:
            m.Params.InfUnbdInfo = 1
        except gp.GurobiError as exc:
            meta['warnings'].append(str(exc))
        def callback(model, where):
            if where == GRB.Callback.MESSAGE:
                text = model.cbGet(GRB.Callback.MSG_STRING).strip()
                if any(s in text.lower() for s in ['warning', 'numerical', 'violation', 'ill-conditioned']):
                    meta['warnings'].append(text)
            if remaining() <= 0:
                model.terminate()
        m.Params.TimeLimit = remaining()
        if args.validate_only:
            result['status'] = 'VALIDATED'
            meta['raw_status'] = int(m.Status)
        else:
            m.optimize(callback)
            if m.Status == GRB.INF_OR_UNBD:
                meta['initial_status'] = {'raw_status': int(m.Status), 'status': status_name(m.Status)}
                if remaining() > 0.1:
                    m.Params.DualReductions = 0
                    m.reset()
                    limit = remaining()
                    m.Params.TimeLimit = limit
                    m.optimize(callback)
                    meta['status_rechecks'].append({'parameter_changes': {'DualReductions': 0, 'TimeLimit': limit}, 'raw_status': int(m.Status), 'status': status_name(m.Status), 'incumbent_found': m.SolCount > 0})
                else:
                    meta['diagnostics_skipped_due_to_budget'].append('INF_OR_UNBD recheck')
            meta['raw_status'] = int(m.Status)
            result['status'] = status_name(m.Status)
            meta['sol_count'] = int(m.SolCount)
            if m.SolCount > 0:
                result['objective_value'] = m.ObjVal
                result['variables'] = {name: {key: var.X for key, var in family.items()} for name, family in variables.items()}
                for key, attr in [('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')]:
                    try:
                        v = m.getAttr(attr)
                        if math.isfinite(v):
                            meta[key] = v
                    except (gp.GurobiError, AttributeError):
                        pass
                try:
                    if math.isfinite(m.MIPGap):
                        result['mip_gap'] = m.MIPGap
                except (gp.GurobiError, AttributeError):
                    pass
            if m.Status == GRB.INFEASIBLE:
                if remaining() > 0.1:
                    try:
                        m.Params.TimeLimit = remaining()
                        m.computeIIS(callback)
                        meta['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]
                        meta['iis_bounds'] = [{'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)} for v in m.getVars() if v.IISLB or v.IISUB]
                        meta['iis_minimal'] = bool(m.IISMinimal)
                    except (gp.GurobiError, AttributeError) as exc:
                        meta['iis_error'] = str(exc)
                else:
                    meta['diagnostics_skipped_due_to_budget'].append('IIS')
            if m.Status == GRB.UNBOUNDED:
                if remaining() > 0.1:
                    try:
                        meta['unbounded_ray'] = {v.VarName: v.UnbdRay for v in m.getVars()}
                    except (gp.GurobiError, AttributeError) as exc:
                        meta['unbounded_ray_unavailable'] = str(exc)
                else:
                    meta['diagnostics_skipped_due_to_budget'].append('unbounded ray')
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = '%s: %s' % (type(exc).__name__, str(exc))
        if m is not None:
            try:
                meta['raw_status'] = int(m.Status)
            except (gp.GurobiError, AttributeError):
                pass
    finally:
        result['runtime_seconds'] = time.monotonic()-start
        with open(args.output, 'w', encoding='utf-8') as stream:
            json.dump(result, stream, ensure_ascii=False, allow_nan=False)
            stream.write('\n')
        if m is not None:
            m.dispose()


if __name__ == '__main__':
    main()
