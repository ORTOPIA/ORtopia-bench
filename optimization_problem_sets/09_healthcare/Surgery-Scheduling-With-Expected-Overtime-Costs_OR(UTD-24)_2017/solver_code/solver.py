#!/usr/bin/env python3
"""Exact canonical finite-sample scheduling MILP; diagonal indices are retained."""
import argparse
import json
import math
import time
import signal
from itertools import product
import gurobipy as gp
from gurobipy import GRB


def field(data, path):
    cur = data
    for part in path.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            raise ValueError('Missing required field: ' + path)
        cur = cur[part]
    return cur


def validate(p):
    if p.get("surgery_policy_layout")=="observable-first-duration-f64-v1" and "d" not in p:
        from surgery_samples import operating_arrays
        p=dict(p,d=operating_arrays(p)["d"].tolist())
    for key in ('instance_id', 'size', 'generator'):
        if not isinstance(field(p, 'metadata.' + key), str):
            raise ValueError('metadata.' + key + ' must be a string')
    if p['metadata']['size'] not in ('small', 'medium', 'large'):
        raise ValueError('Invalid metadata.size')
    for key in ('scale', 'seed'):
        if type(field(p, 'metadata.' + key)) is not int:
            raise ValueError('metadata.' + key + ' must be an integer')
    if p['metadata']['scale'] < 1:
        raise ValueError('metadata.scale must be positive')
    for key in ('I', 'A', 'R'):
        x = field(p, 'sets.' + key)
        if not isinstance(x, list) or any(not isinstance(t, str) for t in x) or len(set(x)) != len(x):
            raise ValueError('sets.' + key + ' must contain distinct string labels')
    ns = field(p, 'N_s')
    if type(ns) is not int or ns < 1:
        raise ValueError('N_s must be a positive integer')
    ni, na, nr = (len(p['sets'][k]) for k in ('I', 'A', 'R'))
    def array(x, dims, path, mode='real'):
        if dims:
            if not isinstance(x, list) or len(x) != dims[0]:
                raise ValueError(path + ': expected array length ' + str(dims[0]))
            for k, v in enumerate(x):
                array(v, dims[1:], path + '[' + str(k) + ']', mode)
        else:
            if type(x) not in (int, float) or not math.isfinite(x):
                raise ValueError(path + ': expected finite real number')
            if mode == 'binary' and (type(x) is not int or x not in (0, 1)):
                raise ValueError(path + ': expected integer 0 or 1')
            if mode == 'nonnegative' and x < 0:
                raise ValueError(path + ': expected nonnegative number')
    specs = {'d': ((ni, ns), 'nonnegative'), 'kappa_A': ((ni, na), 'binary'), 'kappa_R': ((ni, nr), 'binary')}
    for k in ('c_a', 'c_oa', 't_start', 't_end'):
        specs[k] = ((na,), 'real')
    for k in ('g', 'w'):
        specs[k] = ((na,), 'binary')
    for k in ('c_r', 'c_or'):
        specs[k] = ((nr,), 'real')
    for k in ('M', 'M_seq', 'M_anesth', 'M_room', 'T_end'):
        specs[k] = ((), 'real')
    for k, (dims, mode) in specs.items():
        array(field(p, k), dims, k, mode)


def build(p):
    m = gp.Model('canonical_finite_sample_scheduling')
    m.Params.Threads = 2
    I, A, R = (range(len(p['sets'][k])) for k in ('I', 'A', 'R'))
    N = range(1, p['N_s'] + 1)
    families = {}
    def variables(name, axes, binary=False):
        v = m.addVars(*axes, vtype=GRB.BINARY if binary else GRB.CONTINUOUS,
                      lb=0, ub=1 if binary else GRB.INFINITY, name=name)
        families[name] = v
        return v
    x = variables('x', (I, A), True)
    y = variables('y', (A,), True)
    z = variables('z', (I, R), True)
    v = variables('v', (R,), True)
    u = variables('u', (I, I), True)
    alpha = variables('alpha', (I, I, A), True)
    beta = variables('beta', (I, I, R), True)
    s = variables('s', (I,))
    S = variables('S', (I, N))
    OA = variables('O_A', (A, N))
    OR = variables('O_R', (R, N))
    q = gp.quicksum
    m.setObjective(q(p['c_r'][r]*v[r] for r in R) + q(p['c_a'][a]*y[a] for a in A)
                   + (q(p['c_oa'][a]*OA[a,n] for a,n in product(A,N))
                      + q(p['c_or'][r]*OR[r,n] for r,n in product(R,N)))/p['N_s'], GRB.MINIMIZE)
    def c(expr, name, *idx):
        m.addConstr(expr, name=name + '[' + ','.join(map(str, idx)) + ']')
    for a in A:
        c(y[a] <= p['w'][a], 'on_call_availability', a)
    for i in I:
        c(q(x[i,a] for a in A) == 1, 'anesthesiologist_assignment', i)
        c(q(z[i,r] for r in R) == 1, 'room_assignment', i)
        for a in A:
            c(x[i,a] <= p['g'][a]+y[a], 'anesthesiologist_availability', i,a)
            c(s[i] >= p['t_start'][a]-p['M']*(1-x[i,a]), 'scheduled_shift_start', i,a)
            c(x[i,a] <= p['kappa_A'][i][a], 'anesthesiologist_compatibility', i,a)
        for r in R:
            c(z[i,r] <= v[r], 'room_activation', i,r)
            c(z[i,r] <= p['kappa_R'][i][r], 'room_compatibility', i,r)
    # A surgery cannot precede itself. Source sequencing semantics and dual exclude i=j.
    for i in I:
        u[i,i].UB = 0
        for a in A: alpha[i,i,a].UB = 0
        for r in R: beta[i,i,r].UB = 0
    for i,j in product(I,I):
        if i == j:
            continue
        c(u[i,j]+u[j,i] <= 1, 'precedence_antisymmetry', i,j)
        for h in I:
            if h == i or h == j:
                continue
            c(u[i,h] >= u[i,j]+u[j,h]-1, 'precedence_transitivity', i,j,h)
        for a in A:
            pair = alpha[i,j,a]+alpha[j,i,a]
            c(alpha[i,j,a] <= u[i,j], 'anesthesiologist_precedence_link', i,j,a)
            c(pair <= x[i,a], 'anesthesiologist_pair_upper_i', i,j,a)
            c(pair <= x[j,a], 'anesthesiologist_pair_upper_j', i,j,a)
            c(pair >= x[i,a]+x[j,a]-1, 'anesthesiologist_pair_lower', i,j,a)
        for r in R:
            pair = beta[i,j,r]+beta[j,i,r]
            c(beta[i,j,r] <= u[i,j], 'room_precedence_link', i,j,r)
            c(pair <= z[i,r], 'room_pair_upper_i', i,j,r)
            c(pair <= z[j,r], 'room_pair_upper_j', i,j,r)
            c(pair >= z[i,r]+z[j,r]-1, 'room_pair_lower', i,j,r)
            for a in A:
                c(alpha[i,j,a] >= x[i,a]+x[j,a]+beta[i,j,r]-2, 'room_to_anesthesiologist_sequence', i,j,r,a)
                c(beta[i,j,r] >= z[i,r]+z[j,r]+alpha[i,j,a]-2, 'anesthesiologist_to_room_sequence', i,j,r,a)
        for n in N:
            c(S[j,n] >= S[i,n]+p['d'][i][n-1]-p['M_seq']*(1-u[i,j]), 'sample_sequencing', i,j,n)
    for i,n in product(I,N):
        c(S[i,n] >= s[i], 'actual_after_scheduled', i,n)
        for a in A:
            c(OA[a,n] >= S[i,n]+p['d'][i][n-1]-p['t_end'][a]-p['M_anesth']*(1-x[i,a]+y[a]), 'anesthesiologist_overtime', i,a,n)
        for r in R:
            c(OR[r,n] >= S[i,n]+p['d'][i][n-1]-p['T_end']-p['M_room']*(1-z[i,r]), 'room_overtime', i,r,n)
    m.update()
    return m, families


def status_name(code):
    for name in ('LOADED','OPTIMAL','INFEASIBLE','INF_OR_UNBD','UNBOUNDED','CUTOFF','ITERATION_LIMIT','NODE_LIMIT','TIME_LIMIT','SOLUTION_LIMIT','INTERRUPTED','NUMERIC','SUBOPTIMAL','INPROGRESS','USER_OBJ_LIMIT','WORK_LIMIT','MEM_LIMIT'):
        if getattr(GRB, name, None) == code:
            return name
    return 'STATUS_' + str(code)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', type=float, required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    start = time.monotonic()
    result = dict(instance_id=None, status='ERROR', objective_value=None, variables={}, runtime_seconds=None, mip_gap=None,
                  solver_metadata={'raw_status': None, 'status_rechecks': [], 'diagnostics_skipped': [],
                                   'formulation_choice': 'Complete final directly solvable finite-sample MILP; experimental use not established; literal Cartesian products retained.'}, error=None)
    md = result['solver_metadata']
    m = None
    def remaining():
        return max(0.0, args.time_limit - (time.monotonic()-start) - 0.15)
    def alarm_handler(signum, frame):
        raise TimeoutError('Total execution budget exhausted')
    try:
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be finite and positive')
        if hasattr(signal, 'setitimer'):
            signal.signal(signal.SIGALRM, alarm_handler)
            signal.setitimer(signal.ITIMER_REAL, args.time_limit + 1.0)
        with open(args.instance, encoding='utf-8') as f:
            p = json.load(f)
        result['instance_id'] = field(p, 'metadata.instance_id')
        validate(p)
        if p.get('expanded_duration_samples'):
            from surgery_samples import solve_surgery_samples
            result = dict(status='VALIDATED',objective_value=None) if args.validate_only else solve_surgery_samples(p,build,remaining())
            return
        m, families = build(p)
        md['gurobi_version'] = list(gp.gurobi.version())
        md['index_labels'] = p['sets']
        md['variable_indexing'] = 'Set positions are zero-based; sample indices are one-based. Variable dictionaries use Gurobi variable names.'
        md['coefficient_statistics'] = {}
        for attr in ('NumVars','NumConstrs','NumNZs','NumBinVars','MinCoeff','MaxCoeff','MinObjCoeff','MaxObjCoeff','MinRHS','MaxRHS','MinBound','MaxBound','ObjCon'):
            try:
                value = m.getAttr(attr)
                if math.isfinite(value):
                    md['coefficient_statistics'][attr] = value
            except (gp.GurobiError, AttributeError):
                pass
        warnings = []
        md['numerical_warnings'] = warnings
        def callback(model, where):
            if where == GRB.Callback.MESSAGE:
                message = model.cbGet(GRB.Callback.MSG_STRING).strip()
                if any(t in message.lower() for t in ('warning', 'numerical', 'large matrix', 'large rhs', 'large bounds')):
                    warnings.append(message)
            if remaining() <= 0:
                model.terminate()
        try:
            m.Params.InfUnbdInfo = 1
        except gp.GurobiError as e:
            md['inf_unbd_info_error'] = str(e)
        m.Params.TimeLimit = remaining()
        if args.validate_only:
            result['status'] = 'VALIDATED'
            md['raw_status'] = int(m.Status)
        else:
            m.optimize(callback)
            md['raw_status'] = int(m.Status)
            if m.Status == GRB.INF_OR_UNBD:
                md['initial_status'] = {'raw_status': int(m.Status), 'status': status_name(m.Status)}
                if remaining() > 0.1:
                    m.Params.DualReductions = 0
                    m.reset()
                    budget = remaining()
                    m.Params.TimeLimit = budget
                    m.optimize(callback)
                    md['status_rechecks'].append({'parameter_changes': {'DualReductions': 0, 'TimeLimit': budget}, 'raw_status': int(m.Status), 'status': status_name(m.Status), 'incumbent_found': m.SolCount > 0})
                else:
                    md['diagnostics_skipped'].append('INF_OR_UNBD recheck: budget exhausted')
            md['raw_status'] = int(m.Status)
            result['status'] = status_name(m.Status)
            md['sol_count'] = int(m.SolCount)
            if m.SolCount > 0:
                result['objective_value'] = m.ObjVal
                result['variables'] = {name: {var.VarName: var.X for var in fam.values()} for name, fam in families.items()}
                for attr, key in (('MIPGap','mip_gap'), ('ConstrVio','constr_vio'), ('BoundVio','bound_vio'), ('IntVio','int_vio')):
                    try:
                        value = m.getAttr(attr)
                        if math.isfinite(value):
                            if key == 'mip_gap':
                                result[key] = value
                            else:
                                md[key] = value
                    except (gp.GurobiError, AttributeError):
                        pass
            if m.Status == GRB.INFEASIBLE:
                if remaining() > 0.2:
                    try:
                        m.Params.TimeLimit = remaining()
                        m.computeIIS(callback)
                        md['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]
                        md['iis_bounds'] = [{'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)} for v in m.getVars() if v.IISLB or v.IISUB]
                        md['iis_minimal'] = bool(m.IISMinimal)
                    except Exception as e:
                        md['iis_error'] = str(e)
                else:
                    md['diagnostics_skipped'].append('IIS: budget exhausted')
    except Exception as e:
        result['status'] = 'ERROR'
        result['error'] = str(e)
        if m is not None:
            try:
                md['raw_status'] = int(m.Status)
            except Exception:
                pass
    finally:
        if hasattr(signal, 'setitimer'):
            signal.setitimer(signal.ITIMER_REAL, 0)
        result['runtime_seconds'] = time.monotonic()-start
        with open(args.output, 'w', encoding='utf-8') as f:
            json.dump(result, f, indent=2, allow_nan=False)
            f.write('\n')



def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}


def solve(p,time_limit=3600):
    validate(p)
    if p.get('expanded_duration_samples'):
        from surgery_samples import solve_surgery_samples
        return solve_surgery_samples(p,build,time_limit)
    m,families=build(p)
    m.Params.TimeLimit=3600
    m.Params.OutputFlag=1
    m.optimize()
    if m.Status==GRB.INF_OR_UNBD:
        m.Params.DualReductions=0
        m.reset();m.optimize()
    result={"status":status_name(m.Status),"objective_value":m.ObjVal if m.SolCount else None,
      "best_bound":m.ObjBound if m.IsMIP else None,"mip_gap":m.MIPGap if m.SolCount and m.IsMIP else None,
      "validation":_audit_model(m),"runtime_seconds":m.Runtime,
      "input_dimensions":{k:len(v) for k,v in p['sets'].items()},
      "data_limitation":"All current supplied instances have I empty; result is resource activation, not a nonempty surgery schedule." if not p['sets']['I'] else None}
    if not p['sets']['I'] and all(c>=0 for c in p['c_oa']+p['c_or']) and m.SolCount:
        value=sum(min(0,c) for c in p['c_r'])+sum(min(0,c)*w for c,w in zip(p['c_a'],p['w']))
        result['independent_analytic_optimum']=value
        result['independent_objective_error']=abs(value-m.ObjVal)
    return result

if __name__ == '__main__':
    main()
