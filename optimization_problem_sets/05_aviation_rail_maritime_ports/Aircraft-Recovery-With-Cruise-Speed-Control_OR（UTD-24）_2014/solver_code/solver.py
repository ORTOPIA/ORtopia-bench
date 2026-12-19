#!/usr/bin/env python3

"""solver.py: exact nonconvex quadratic/MAX/indicator fleet model."""

import argparse

import json

import math

import time

import traceback

import gurobipy as gp

from gurobipy import GRB



# Every coded constraint is checked; the accompanying review maps the complete TeX.

from pathlib import Path as _ValidationPath

import importlib.util as _validation_import

_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))

_validation=_validation_import.module_from_spec(_validation_spec)

_validation_spec.loader.exec_module(_validation)





CAT = {

    'MD83': (148, 14.46, [0.002439115, 0.093455678, 50.21840018, 1924.13809]),

    'B727 228': (134, 14.46, [0.004583469, 0.076100255, 115.8540941, 1923.548696]),

    'B737 500': (122, 14.32, [0.002761029, 0.049698524, 65.54794936, 1179.863088]),

    'B767 200ER': (181, 14.66, [0.006065562, 0.069875269, 178.995095, 2062.023495]),

    'A320 212': (180, 14.48, [0.00002579, 0.154734277, 0.37911718, 2274.703078]),

    'A320 111': (172, 14.25, [0.00005319, 0.159582672, 0.736282025, 2208.846074])

}





def require(ok, message):

    if not ok:

        raise ValueError(message)





def field(obj, path):

    cur = obj

    for part in path.split('.'):

        require(isinstance(cur, dict) and part in cur, 'Missing required field: ' + path)

        cur = cur[part]

    return cur





def number(x, path, nonnegative=False, positive=False, integer=False):

    require(isinstance(x, (int, float)) and not isinstance(x, bool) and math.isfinite(x), path + ': expected finite number')

    if integer:

        require(isinstance(x, int), path + ': expected integer')

    if nonnegative:

        require(x >= 0, path + ': must be nonnegative')

    if positive:

        require(x > 0, path + ': must be positive')

    return x





def keys(obj, expected, path):

    require(isinstance(obj, dict), path + ': expected object')

    require(set(obj) == set(expected), path + ': index keys mismatch; missing=' + repr(sorted(set(expected)-set(obj))) + ', extra=' + repr(sorted(set(obj)-set(expected))))





def members(x, path, universe=None, nonempty=False):

    require(isinstance(x, list) and all(isinstance(v, str) for v in x), path + ': expected array of string identifiers')

    require(len(set(x)) == len(x), path + ': duplicate identifiers')

    if universe is not None:

        require(set(x) <= set(universe), path + ': invalid membership')

    if nonempty:

        require(bool(x), path + ': must be nonempty')

    return x





def validate(inp):

    L = members(field(inp, 'sets.L'), 'sets.L')

    F = members(field(inp, 'sets.F'), 'sets.F')

    P = members(field(inp, 'sets.P'), 'sets.P')

    Ld = members(field(inp, 'sets.L_d'), 'sets.L_d', L)

    S, Lp = field(inp, 'sets.S'), field(inp, 'sets.L_p')

    keys(S, L, 'sets.S'); keys(Lp, P, 'sets.L_p')

    for l in L:

        members(S[l], 'sets.S.' + l, L)

    for l in L:

        for j in S[l]:

            require(l in S[j], 'sets.S: missing reverse arc ' + repr((j, l)))

    for p in P:

        members(Lp[p], 'sets.L_p.' + p, L, True)

    n, fo, lo = (field(inp, 'mappings.' + k) for k in ('n', 'f_original', 'l_o'))

    for obj, inds, path in ((n,L,'n'), (fo,L,'f_original'), (lo,P,'l_o')):

        keys(obj, inds, 'mappings.' + path)

    for l in L:

        require(n[l] in L, 'mappings.n.' + l + ': invalid successor')

        require(fo[l] in F, 'mappings.f_original.' + l + ': invalid type')

    for p in P:

        require(lo[p] in Lp[p], 'mappings.l_o.' + p + ': not in path')

    d = field(inp, 'data')

    for name in ('d', 'r', 'a', 'd_cr', 'ell_u', 'w', 'psg', 'sp', 'ell_bar', 'b'):

        obj = field(inp, 'data.' + name)

        inds = Ld if name == 'ell_bar' else F if name == 'b' else L

        keys(obj, inds, 'data.' + name)

        for i in inds:

            number(obj[i], 'data.' + name + '.' + i)

    for name in ('t_nc','v_o','v_u','c','h'):

        obj = field(inp, 'data.' + name)

        keys(obj, L, 'data.' + name)

        for l in L:

            inds = S[l] if name == 'h' else F

            keys(obj[l], inds, 'data.' + name + '.' + l)

            for f in inds:

                value = obj[l][f]

                path = 'data.' + name + '.' + l + '.' + f

                if name == 'c':

                    require(isinstance(value, list) and len(value) == 4, path + ': expected four coefficients')

                    for v in value:

                        number(v, path)

                else:

                    number(value, path)

    for name in ('p_fuel','p_CO2','kappa','C_max'):

        number(field(inp, 'data.' + name), 'data.' + name)

    for l in L:

        require(d['v_o'][l][fo[l]] > 0, 'Original assigned baseline speed must be positive')

    terms = []

    for l in L:

        f = fo[l]; v = d['v_o'][l][f]; c = d['c'][l][f]

        terms.append(d['d_cr'][l]*(c[0]*v*v+c[1]*v+c[2]/v**2+c[3]/v**3))

    B0 = math.fsum(terms)

    number(B0, 'computed B0')

    if 'B0' in inp.get('derived', {}):

        supplied = number(inp['derived']['B0'], 'derived.B0')

        require(math.isclose(B0, supplied, rel_tol=1e-9, abs_tol=1e-7), 'derived.B0 inconsistent with defining formula')

    return L,F,P,Ld,S,Lp,n,fo,lo,d,B0





def build(data):

    L,F,P,Ld,S,Lp,n,fo,lo,d,B0 = data

    E = [(l,j) for l in L for j in S[l]]

    pairs = [(l,f) for l in L for f in F]

    m = gp.Model('integrated_fleet_speed_swaps')

    m.Params.NonConvex = 2

    m.Params.Threads = 2

    V = {}

    V['z'] = m.addVars(pairs, vtype=GRB.BINARY, name='z')

    V['x'] = m.addVars(E, vtype=GRB.BINARY, name='x')

    for name in ('ell','v','t','q','U','R','H','B'):

        V[name] = m.addVars(pairs, lb=-GRB.INFINITY if name == 'B' else 0, name=name)

    for name in ('s','A','D'):

        V[name] = m.addVars(L, lb=-GRB.INFINITY if name == 'A' else 0, name=name)

    V['ell_scalar'] = m.addVars(Ld, lb=-GRB.INFINITY, name='ell_scalar')

    z,x,e,v,t,q,U,R,H,B,s,A,D,es = (V[k] for k in ('z','x','ell','v','t','q','U','R','H','B','s','A','D','ell_scalar'))

    Q = gp.quicksum

    m.setObjective(Q(d['w'][l]*D[l]+d['sp'][l]*s[l] for l in L) + (d['p_fuel']+d['p_CO2']*d['kappa'])*(Q(B[k] for k in pairs)-B0) + Q(d['h'][l][j]*x[l,j] for l,j in E), GRB.MINIMIZE)

    for l in L:

        m.addConstr(A[l] == d['d'][l]-d['r'][l]+Q(e[l,f]+t[l,f]+d['t_nc'][l][f]*z[l,f] for f in F), name='arrival_argument['+l+']')

        m.addGenConstrMax(D[l], [A[l]], constant=0, name='positive_part['+l+']')

        swap = Q(x[l,j] for j in S[l])

        m.addConstr(swap <= 1, name='flight_swap_limit['+l+']')

        m.addConstr(d['psg'][l]-Q(d['b'][f]*z[l,f] for f in F) >= s[l], name='passenger_capacity['+l+']')

        m.addConstr(Q(z[l,f] for f in F) == 1, name='one_type['+l+']')

        for f in F:

            k = (l,f); tag = '['+l+','+f+']'

            m.addQConstr(v[k]*q[k] == z[k], name='reciprocal_product'+tag)

            m.addQConstr(U[k] == v[k]*v[k], name='speed_square'+tag)

            m.addQConstr(R[k] == q[k]*q[k], name='reciprocal_square'+tag)

            m.addQConstr(H[k] == R[k]*q[k], name='reciprocal_cube'+tag)

            m.addGenConstrIndicator(z[k], 0, q[k] == 0, name='unassigned_reciprocal'+tag)

            c = d['c'][l][f]

            m.addConstr(B[k] == d['d_cr'][l]*(c[0]*U[k]+c[1]*v[k]+c[2]*R[k]+c[3]*H[k]), name='fuel_value'+tag)

            m.addQConstr(v[k]*t[k] == d['d_cr'][l]*z[k], name='cruise_distance'+tag)

            m.addConstr(e[k] <= d['ell_u'][l]*z[k], name='departure_bound'+tag)

            m.addConstr(v[k] >= d['v_o'][l][f]*z[k], name='lower_speed'+tag)

            m.addConstr(v[k] <= d['v_u'][l][f]*z[k], name='upper_speed'+tag)

            m.addConstr(z[n[l],f]-z[k] <= swap, name='successor_change_upper'+tag)

            m.addConstr(z[k]-z[n[l],f] <= swap, name='successor_change_lower'+tag)

            if f != fo[l]:

                m.addConstr(d['d'][n[l]]*z[n[l],f]+e[n[l],f] >= (d['d'][l]+d['a'][l]+d['t_nc'][l][f])*z[k]+e[k]+t[k], name='other_type_turnaround'+tag)

        for k in dict.fromkeys([l]+S[l]):

            f = fo[k]

            m.addConstr(d['d'][n[l]]*z[n[l],f]+e[n[l],f]+(d['r'][k]+d['ell_u'][k]+d['a'][k])*(1-z[n[l],f]) >= (d['d'][k]+d['a'][k]+d['t_nc'][k][f])*z[k,f]+e[k,f]+t[k,f], name='original_candidate_turnaround['+l+','+k+']')

    for l in Ld:

        m.addConstr(es[l] == d['ell_bar'][l], name='prescribed_scalar_delay['+l+']')

    m.addConstr(d['kappa']*Q(B[k] for k in pairs)-d['kappa']*B0 <= d['C_max'], name='incremental_emissions')

    for p in P:

        m.addConstr(Q(x[l,j] for l in Lp[p] for j in S[l]) <= 1, name='path_swap_limit['+p+']')

        m.addConstr(z[lo[p],fo[lo[p]]] == 1, name='path_initial_assignment['+p+']')

    for l,j in E:

        tag = '['+l+','+j+']'

        m.addConstr(x[l,j] == x[j,l], name='swap_symmetry'+tag)

        m.addConstr(z[n[j],fo[l]] >= x[l,j], name='swap_to_partner_successor'+tag)

        m.addConstr(z[n[l],fo[j]] >= x[l,j], name='swap_to_successor'+tag)

    m.update()

    return m,V





def status_name(code):

    for name in ('LOADED','OPTIMAL','INFEASIBLE','INF_OR_UNBD','UNBOUNDED','CUTOFF','ITERATION_LIMIT','NODE_LIMIT','TIME_LIMIT','SOLUTION_LIMIT','INTERRUPTED','NUMERIC','SUBOPTIMAL','INPROGRESS','USER_OBJ_LIMIT','WORK_LIMIT','MEM_LIMIT'):

        if getattr(GRB, name, None) == code:

            return name

    return 'STATUS_' + str(code)





def attr(m, name):

    try:

        value = m.getAttr(name)

        return value if not isinstance(value, float) or math.isfinite(value) else None

    except (gp.GurobiError, AttributeError):

        return None







def solve(inp):
    if inp.get('flight_rotation_assembly')=='annual_hub_rotations_v1':
        import airline_rotations
        return airline_rotations.solve(inp,3600)

    if inp.get('flight_rotation_assembly')=='full_load_convex_v1':
        from flight_speeds import solve_rotations
        return solve_rotations(inp)

    data = validate(inp)

    m, V = build(data)

    m.Params.TimeLimit = 3600

    m.Params.MIPGap = 0

    m.Params.DualReductions = 0

    m.optimize()

    r = {'status':status_name(m.Status).lower(), 'objective':attr(m,'ObjVal') if m.SolCount else None,

         'bound':attr(m,'ObjBound'), 'gap':attr(m,'MIPGap') if m.SolCount else None}

    if m.SolCount:

        r['validation']=_validation.audit_gurobi_model(m)

        r['decision_values']={v.VarName:v.X for v in m.getVars()}

        if not r['validation']['passed']:r['status']='validation_failed'

        r['general_constraint_checks'] = {

            'max_graph_abs_residual':max((abs(V['D'][l].X-max(V['A'][l].X,0)) for l in data[0]),default=0),

            'indicator_abs_residual':max((abs(V['q'][k].X) for k in V['z'] if V['z'][k].X < 0.5),default=0)}

    m.dispose()

    return r



def main():

    parser = argparse.ArgumentParser()

    parser.add_argument('--instance', required=True)

    parser.add_argument('--output', required=True)

    parser.add_argument('--time-limit', required=True, type=float)

    parser.add_argument('--validate-only', action='store_true')

    args = parser.parse_args()

    if args.time_limit != 3600:parser.error("Current collection requires3600seconds per instance")

    start = time.monotonic()

    result = dict(instance_id=None, status='ERROR', objective_value=None, variables={}, runtime_seconds=None, mip_gap=None, solver_metadata={'raw_status': None}, error=None)

    md = result['solver_metadata']

    m = None

    reserve = min(1.0, max(0.05, args.time_limit*0.02))

    def remaining():

        return max(0.0, args.time_limit-(time.monotonic()-start)-reserve)

    try:

        require(math.isfinite(args.time_limit) and args.time_limit > 0, '--time-limit must be finite and positive')

        with open(args.instance, encoding='utf-8') as stream:

            inp = json.load(stream)

        result['instance_id'] = inp.get('metadata', {}).get('instance_id')

        data = validate(inp)

        m,V = build(data)

        md.update(gurobi_version=list(gp.gurobi.version()), formulation='Retained exact quadratic/MAX/indicator reformulation; experimental use not established', parameters={'NonConvex': 2}, baseline_comparison_tolerance={'relative':1e-9,'absolute':1e-7}, status_rechecks=[], diagnostics_skipped_due_to_budget=[])

        warnings = []

        def callback(model, where):

            if where == GRB.Callback.MESSAGE:

                msg = model.cbGet(GRB.Callback.MSG_STRING).strip()

                if any(token in msg.lower() for token in ('warning','numerical','large matrix','large rhs','large bounds')):

                    warnings.append(msg)

        md['numerical_warnings'] = warnings

        stats = {}

        for name in ('NumVars','NumConstrs','NumQConstrs','NumGenConstrs','NumNZs','MinCoeff','MaxCoeff','MinQCCoeff','MaxQCCoeff','MinObjCoeff','MaxObjCoeff','MinRHS','MaxRHS','MinBound','MaxBound','ObjCon'):

            value = attr(m, name)

            if value is not None:

                stats[name] = value

        md['model_statistics'] = stats

        try:

            m.Params.InfUnbdInfo = 1

            md['parameters']['InfUnbdInfo'] = 1

        except gp.GurobiError as exc:

            md['inf_unbd_info_error'] = str(exc)

        if args.validate_only:

            result['status'] = 'VALIDATED'

            md['raw_status'] = int(m.Status)

        else:

            m.Params.TimeLimit = remaining()

            m.optimize(callback)

            if m.Status == GRB.INF_OR_UNBD:

                md['initial_status'] = {'raw_status': int(m.Status), 'status': status_name(m.Status)}

                if remaining() > 0.05:

                    m.Params.DualReductions = 0

                    m.reset()

                    m.Params.TimeLimit = remaining()

                    m.optimize(callback)

                    md['status_rechecks'].append({'parameter_changes': {'DualReductions':0,'TimeLimit':m.Params.TimeLimit}, 'raw_status':int(m.Status), 'status':status_name(m.Status), 'incumbent_found':m.SolCount > 0})

                else:

                    md['diagnostics_skipped_due_to_budget'].append('INF_OR_UNBD recheck')

            md['raw_status'] = int(m.Status)

            result['status'] = status_name(m.Status)

            md['sol_count'] = int(m.SolCount)

            if m.SolCount > 0:

                result['validation']=_validation.audit_gurobi_model(m)

                result['decision_values']={v.VarName:v.X for v in m.getVars()}

                if not result['validation']['passed']:result['status']='validation_failed'

                result['objective_value'] = attr(m, 'ObjVal')

                result['mip_gap'] = attr(m, 'MIPGap')

                for family, variables in V.items():

                    out = {}

                    for key,var in variables.items():

                        if isinstance(key, tuple):

                            out.setdefault(key[0], {})[key[1]] = var.X

                        else:

                            out[key] = var.X

                    result['variables'][family] = out

                for key,name in (('constr_vio','ConstrVio'),('bound_vio','BoundVio'),('int_vio','IntVio')):

                    value = attr(m,name)

                    if value is not None:

                        md[key] = value

            if m.Status == GRB.INFEASIBLE:

                if remaining() > 0.1:

                    try:

                        m.Params.TimeLimit = remaining()

                        m.computeIIS(callback)

                        md['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]

                        md['iis_quadratic_constraints'] = [c.QCName for c in m.getQConstrs() if c.IISQConstr]

                        md['iis_general_constraints'] = [c.GenConstrName for c in m.getGenConstrs() if c.IISGenConstr]

                        md['iis_bounds'] = [{'variable':v.VarName,'lower':bool(v.IISLB),'upper':bool(v.IISUB)} for v in m.getVars() if v.IISLB or v.IISUB]

                        md['iis_minimal'] = attr(m,'IISMinimal')

                    except Exception as exc:

                        md['iis_error'] = str(exc)

                else:

                    md['diagnostics_skipped_due_to_budget'].append('IIS')

            if m.Status == GRB.UNBOUNDED:

                if remaining() > 0.1:

                    try:

                        ray = m.getAttr('UnbdRay', m.getVars())

                        md['unbounded_ray'] = {v.VarName:a for v,a in zip(m.getVars(),ray)}

                    except gp.GurobiError as exc:

                        md['unbounded_ray_unavailable'] = str(exc)

                else:

                    md['diagnostics_skipped_due_to_budget'].append('unbounded ray extraction')

    except Exception as exc:

        result['status'] = 'ERROR'

        result['error'] = str(exc)

        md['exception_type'] = type(exc).__name__

        md['traceback'] = traceback.format_exc()

        if m is not None:

            md['raw_status'] = attr(m, 'Status')

    finally:

        result['runtime_seconds'] = time.monotonic()-start

        with open(args.output, 'w', encoding='utf-8') as stream:

            json.dump(result, stream, indent=2, allow_nan=False)

            stream.write('\n')





if __name__ == '__main__':

    main()

