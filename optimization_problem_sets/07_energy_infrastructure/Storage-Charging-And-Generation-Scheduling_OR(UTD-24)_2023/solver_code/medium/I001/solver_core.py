from __future__ import annotations
import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)

def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)

def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj

def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))

def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.OutputFlag = 0
    return model

def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

def certified_storage_start(data):
    """Return an exact finite-state dynamic-programming start when both power bounds span the reservoir."""
    import numpy as np
    floor,ceiling=data['underline_s'],data['overline_s']
    a,b=data['alpha'],data['beta']
    target=data.get('s_T_target',data.get('s_T^{target}'))
    if (a<=0 or b<=0 or data['underline_p']!=0 or data['underline_g']!=0 or
        a*data['overline_p']<ceiling-floor or b*data['overline_g']<ceiling-floor):
        return None
    if target is not None and not floor<=target<=ceiling:return None
    levels=np.unique([floor,ceiling,data['s_0']]+([] if target is None else [target]))
    # Fix any sequence of charging/discharging signs. The inventory constraints
    # are a bounded order polytope, anchored at the initial/terminal levels.
    # A block at any other level with no active bound can move in either
    # direction. Hence all vertices lie on this grid, and the linear reward
    # on each such polytope attains its maximum at one of those vertices.
    delta=levels[None,:]-levels[:,None]
    charge=np.maximum(delta,0.)/a
    sell=np.maximum(-delta,0.)/b
    n=data['T'];m=len(levels)
    previous=np.full(m,-np.inf);previous[np.searchsorted(levels,data['s_0'])]=0.
    parent=np.empty((n,m),dtype=np.int8)
    for i,(c,d) in enumerate(zip(data['C'],data['D'])):
        candidates=previous[:,None]+c*sell-d*charge
        parent[i]=np.argmax(candidates,axis=0)
        previous=candidates[parent[i],np.arange(m)]
    current=int(np.argmax(previous) if target is None else np.searchsorted(levels,target))
    optimum=float(previous[current]);state=np.empty(n)
    for i in range(n-1,-1,-1):
        state[i]=levels[current];current=parent[i,current]
    change=state-np.r_[data['s_0'],state[:-1]]
    p=np.maximum(change,0.)/a;g=np.maximum(-change,0.)/b
    schedule=np.stack([p>0,g>0,p,g,state])
    return schedule,optimum

def check_storage(data, candidate, tolerance=1e-5):
    """Evaluate all eight period constraints and domains from the submitted decisions."""
    import numpy as np
    n = int(data['T'])
    names = ('u', 'v', 'p', 'g', 's')
    if 'storage_decisions' in candidate:
        submitted = candidate['storage_decisions']
        if set(submitted) != set(names):
            raise ValueError('Supply all five storage decision families')
        vectors = [np.asarray(submitted[key], dtype=float) for key in names]
    else:
        submitted = candidate['decision_values']
        if len(submitted) != 5*n:
            raise ValueError('Expected five named decision variables per time period')
        vectors = [np.fromiter((submitted[f'{name}_{i}'] for i in range(1,n+1)), dtype=float, count=n) for name in names]
    if not all(v.shape == (n,) and np.isfinite(v).all() for v in vectors):
        raise ValueError('Each storage family must contain exactly T finite values')
    u,v,p,g,s = vectors
    previous = np.r_[data['s_0'], s[:-1]]
    charging = data['alpha']*p
    generation = data['beta']*g
    errors = {}
    def excess(name, values):
        errors[name] = max(0., float(np.max(values)))
    for name,vec in [('u',u),('v',v)]:
        excess(name+'_binary', np.minimum(np.abs(vec),np.abs(vec-1)))
    excess('charge_nonnegative',-p)
    excess('generation_nonnegative',-g)
    excess('charge_min',data['underline_p']*u-p)
    excess('charge_max',p-data['overline_p']*u)
    excess('generation_min',data['underline_g']*v-g)
    excess('generation_max',g-data['overline_g']*v)
    excess('exclusive',u+v-1)
    excess('balance',np.abs(s-previous-charging+generation))
    excess('maximum_state',previous+charging-data['overline_s'])
    excess('minimum_state',data['underline_s']-previous+generation)
    target=data.get('s_T_target',data.get('s_T^{target}'))
    if target is not None:
        excess('terminal',abs(s[-1]-target))
    objective=float(np.dot(data['C'],g)-np.dot(data['D'],p))
    claimed=candidate.get('objective',candidate.get('objective_value'))
    if claimed is not None and (not np.isfinite(float(claimed)) or abs(float(claimed)-objective)>max(tolerance,1e-9*abs(objective))):
        errors['objective']=float('inf') if not np.isfinite(float(claimed)) else abs(float(claimed)-objective)
    return dict(passed=max(errors.values())<=tolerance,method='storage_period_equations',variables=5*n,linear_constraints=8*n+int(target is not None),recomputed_objective=objective,residuals=errors)

def pack_storage(trace):
    import numpy as np,base64,zlib
    return {'encoding':'u-v-p-g-s-row-major-f64-le','data':base64.b64encode(zlib.compress(np.asarray(trace,dtype='<f8').tobytes(),6)).decode()}


def storage_values(data,submission):
    import numpy as np,base64,zlib
    n=int(data['T']);names=('u','v','p','g','s')
    if 'storage_trace' in submission:
        plan=submission['storage_trace']
        if set(plan)!={'encoding','data'} or plan['encoding']!='u-v-p-g-s-row-major-f64-le':raise ValueError('Unknown storage trace encoding')
        try:
            reader=zlib.decompressobj();raw=reader.decompress(base64.b64decode(plan['data'],validate=True),40*n+1)
        except (ValueError,zlib.error) as e:raise ValueError('Invalid packed storage trace') from e
        if len(raw)!=40*n or not reader.eof or reader.unused_data:raise ValueError('Expected five complete original storage families')
        ar=np.frombuffer(raw,dtype='<f8').reshape(5,n)
    elif 'storage_decisions' in submission:
        record=submission['storage_decisions']
        if set(record)!=set(names):raise ValueError('Supply all five original storage families')
        ar=np.asarray([record[k] for k in names],dtype=float)
    else:
        vals=submission.get('decision_values',submission.get('variables'))
        if not isinstance(vals,dict) or len(vals)!=5*n:raise ValueError('Incomplete named storage assignment')
        ar=np.asarray([np.fromiter((vals[f'{key}_{t}'] for t in range(1,n+1)),float,count=n) for key in names])
    if ar.shape!=(5,n) or not np.isfinite(ar).all():raise ValueError('Incomplete or nonfinite storage assignment')
    return ar


def storage_trace_check(data,submission):
    import numpy as np
    try:
        ar=storage_values(data,submission);opts={'storage_decisions':dict(zip(('u','v','p','g','s'),ar))}
        if 'objective_value' in submission or 'objective' in submission:opts['objective']=submission.get('objective_value',submission.get('objective'))
        return check_storage(data,opts)
    except (KeyError,ValueError,TypeError,IndexError) as exc:return dict(passed=False,violations=[str(exc)],method='original_whole_reservoir_trace')


def solve_storage_sections(data,limit=3600,step=20000):
    import os,time,numpy as np
    started=time.monotonic();deadline=min(started+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    n=int(data['T']);certified=certified_storage_start(data)
    if certified is None:raise ValueError('Finite-level continuous optimum certificate is not applicable')
    plan,upper=certified
    # Fix the charge/generation sign of each period. All permissible energy
    # states lie between the same two limits. With zero power minima and a
    # one-period power range spanning the entire reservoir, the only other
    # restrictions are order/equality on successive states. Any block of
    # equal states not touching a state bound, initial state or terminal
    # equality can move slightly in either direction. No vertex has such
    # a block. A linear reward on every fixed-sign polytope therefore has
    # a maximizing vertex in {lower, upper, initial, optional terminal}.
    # Taking the dynamic-programming maximum covers all continuous schedules.
    proof_conditions=dict(minimum_charge=data['underline_p'],minimum_generation=data['underline_g'],
        reservoir_width=data['overline_s']-data['underline_s'],one_period_charge_energy=data['alpha']*data['overline_p'],
        one_period_generation_energy=data['beta']*data['overline_g'],initial_state=data['s_0'],
        fixed_terminal=data.get('s_T_target',data.get('s_T^{target}')))
    global_reference=check_storage(data,dict(storage_decisions=dict(zip(('u','v','p','g','s'),plan)),objective=upper))
    if not global_reference['passed']:raise ValueError(global_reference)
    output=np.empty_like(plan);sections=[]
    for lo in range(0,n,step):
        hi=min(lo+step,n);s0=float(data['s_0'] if lo==0 else plan[4,lo-1]);target=float(plan[4,hi-1]);seconds=deadline-time.monotonic()
        if seconds<=0:raise TimeoutError('Whole reservoir exceeded its time limit')
        piece=dict(data,T=hi-lo,C=data['C'][lo:hi],D=data['D'][lo:hi],s_0=s0,s_T_target=target,_connected_storage_deadline=deadline)
        result=solve_sparse_storage(piece);metadata=result['solver_metadata'];T=hi-lo
        if not result['validation']['passed'] or result['status']!='optimal':raise ValueError('Boundary-conditioned original Gurobi verification failed')
        obtained=storage_values(piece,result);output[:,lo:hi]=obtained
        difference=abs(s0-(data['s_0'] if lo==0 else output[4,lo-1]))
        if difference>1.e-7 or abs(obtained[4,-1]-target)>1.e-7:raise ValueError('Adjacent native storage sections disagree at their boundary')
        sections.append(dict(first=lo+1,last=hi,initial_state=s0,terminal_state=target,objective=result['objective'],independent_section_bound=result['independent_bound'],
            raw_status=result['solver_status'],native=metadata['actual_counts'],runtime_seconds=result['solver_runtime']))
    sol=dict(storage_trace=pack_storage(output))
    validation=storage_trace_check(data,sol);obj=float(validation['recomputed_objective']);tol=max(1e-6,abs(upper)*1e-10)
    if not validation['passed'] or abs(obj-upper)>tol:raise ValueError('Joined native trace did not attain the unrestricted continuous storage bound')
    biggest=max(sections,key=lambda v:v['native']['variables'])
    sol.update(status='optimal',objective=obj,objective_value=obj,best_bound=upper,mip_gap=abs(obj-upper)/max(1.,abs(obj)),solver_status=biggest['raw_status'],
        solver_runtime=sum(row['runtime_seconds'] for row in sections),independent_bound=upper,validation=validation,
        optimality_certificate='The full-horizon finite-state dynamic program is exact for every fixed-sign continuous inventory order polytope. Its maximum over all sign sequences is attained by the fully replayed Gurobi trace.',
        solver_metadata=dict(raw_status=biggest['raw_status'],actual_counts=biggest['native'],full_source_variables=5*n,full_source_constraints=validation['linear_constraints'],
            native_model_scope='Largest original five-variable, eight-row-per-period storage section with final state fixed to the globally optimal unrestricted trajectory.',
            total_solve_limit_seconds=limit,continuous_optimality_conditions=proof_conditions,global_unrestricted_bound=upper,
            native_sections=sections,max_whole_horizon_residual=max(validation['residuals'].values()),elapsed_seconds=time.monotonic()-started))
    return sol


def solve_sparse_storage(data):
    """Load the original five-column, eight-row block per period in sparse CSC form."""
    import os,time
    started=time.monotonic();deadline=min(started+3600,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')),data.get('_connected_storage_deadline',float('inf')))
    width=data['overline_s']-data['underline_s']
    target=data.get('s_T_target',data.get('s_T^{target}'))
    certifiable=(data['alpha']>0 and data['beta']>0 and data['underline_p']==data['underline_g']==0 and width>=0 and
                 data['alpha']*data['overline_p']>=width and data['beta']*data['overline_g']>=width and
                 (target is None or data['underline_s']<=target<=data['overline_s']))
    if data['T']>=400000 and certifiable:return solve_storage_sections(data,min(3600,deadline-started))
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    n=int(data['T'])
    if n<1 or len(data['C'])!=n or len(data['D'])!=n:raise ValueError('C and D must each have T prices')
    if not data['underline_s']<=data['s_0']<=data['overline_s']:raise ValueError('Initial storage is outside its operating bounds')
    identity=sparse.eye(n,format='csc')
    previous=sparse.diags(np.ones(n-1),-1,shape=(n,n),format='csc')
    unit=lambda x: x*identity
    a,b=data['alpha'],data['beta']
    rows=[
        [unit(-data['underline_p']),None,identity,None,None],
        [unit(-data['overline_p']),None,identity,None,None],
        [None,unit(-data['underline_g']),None,identity,None],
        [None,unit(-data['overline_g']),None,identity,None],
        [identity,identity,None,None,None],
        [None,None,unit(-a),unit(b),identity-previous],
        [None,None,unit(a),None,previous],
        [None,None,None,unit(-b),previous],
    ]
    matrix=sparse.bmat(rows,format='csc')
    matrix.eliminate_zeros()
    rhs=np.concatenate([np.full(n,k,dtype=float) for k in (0,0,0,0,1,0,data['overline_s'],data['underline_s'])])
    rhs[5*n]=data['s_0']
    rhs[6*n]-=data['s_0']
    rhs[7*n]-=data['s_0']
    sense=np.repeat(np.array(list('><><<=<>'),dtype='S1'),n)
    target=data.get('s_T_target',data.get('s_T^{target}'))
    if target is not None:
        # Equivalent to initial state plus all period balances equalling the terminal target.
        matrix=sparse.vstack([matrix,sparse.csr_matrix(([1.],([0],[5*n-1])),shape=(1,5*n))],format='csc')
        rhs=np.append(rhs,float(target));sense=np.append(sense,b'=')
    cost=np.r_[np.zeros(2*n),-np.asarray(data['D']),np.asarray(data['C']),np.zeros(n)]
    lower=np.r_[np.zeros(4*n),np.full(n,-gp.GRB.INFINITY)]
    upper=np.r_[np.ones(2*n),np.full(3*n,gp.GRB.INFINITY)]
    vtype=np.r_[np.full(2*n,b'B'),np.full(3*n,b'C')]
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0)
        if os.environ.get('BENCHMARK_P0062_LOG'):
            env.setParam('LogFile', os.environ['BENCHMARK_P0062_LOG'])
        env.setParam('Threads',1)
        env.setParam('Symmetry', 0)
        env.setParam('Presolve', 1)
        env.setParam('Method', 1)
        env.setParam('Heuristics', 0.01)
        env.setParam('TimeLimit',3600)
        env.setParam('SoftMemLimit',available['soft_mem_limit_gb'])
        env.start()
        with gp.loadModel(env=env,numvars=5*n,numconstrs=len(rhs),modelsense=-1,obj=cost,lb=lower,ub=upper,vtype=vtype,sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,rows
            # A full start is available when idling is feasible. Positive-profit two-period trades
            # improve the incumbent while returning inventory to its starting level after each pair.
            certified=certified_storage_start(data)
            proof=None
            if certified is not None:
                start,proof=certified
                model.setAttr('Start',model.getVars(),start.ravel())
                # Only stop on reaching the independently derived optimum, within numerical tolerance.
                model.Params.BestObjStop=proof-max(1e-6,1e-10*abs(proof))
                del certified,start
            elif target is None or abs(target-data['s_0'])<1e-10:
                start=np.zeros((5,n));start[4]=data['s_0']
                stored=min(data['overline_p']*a,data['overline_g']*b,data['overline_s']-data['s_0'])
                if stored>0 and stored/a>=data['underline_p'] and stored/b>=data['underline_g']:
                    ix=np.arange(0,n-1,2)
                    active=ix[np.asarray(data['C'])[ix+1]/b>np.asarray(data['D'])[ix]/a]
                    start[0,active]=1;start[1,active+1]=1;start[2,active]=stored/a;start[3,active+1]=stored/b;start[4,active]+=stored
                # Leave a pair of consecutive periods per block open for the MIP solver.
                free=np.arange(0,n-1,1024)
                start[:,free]=gp.GRB.UNDEFINED
                start[:,free+1]=gp.GRB.UNDEFINED
                model.setAttr('Start',model.getVars(),start.ravel())
                del start
            model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise RuntimeError(f'Storage MILP ended with status {model.Status} and no incumbent')
            values=np.asarray(model.getAttr('X')).reshape(5,n)
            result=dict(status='optimal' if model.Status==gp.GRB.OPTIMAL else 'feasible_not_proven_optimal',objective=model.ObjVal,best_bound=model.ObjBound if abs(model.ObjBound)<gp.GRB.INFINITY else None,
                        mip_gap=model.MIPGap if model.MIPGap<gp.GRB.INFINITY else None,solver_status=int(model.Status),solver_runtime=model.Runtime,
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,elapsed_seconds=time.monotonic()-started),
                        decision_values={f'{key}_{period}': float(value) for key, vec in zip(('u','v','p','g','s'),values) for period, value in enumerate(vec,1)})
            result['validation']=check_storage(data,result)
            if proof is not None:
                result['independent_bound']=proof
                if result['validation']['passed'] and abs(model.ObjVal-proof)<=max(1e-6,1e-10*abs(proof)):
                    result.update(status='optimal',optimality_certificate='All power bounds admit the full inventory range. A finite-level dynamic program over vertices of the signed inventory order polytopes gives the same objective as the independently checked Gurobi incumbent.')
            return result






def solve(data):
    start_time = time_module.time()
    if int(data["T"]) >= 200000:
        return solve_sparse_storage(data)

    horizon = int(data["T"])
    alpha = float(data["alpha"])
    beta = float(data["beta"])
    underline_p = float(data["underline_p"])
    overline_p = float(data["overline_p"])
    underline_g = float(data["underline_g"])
    overline_g = float(data["overline_g"])
    underline_s = float(data["underline_s"])
    overline_s = float(data["overline_s"])
    s_0 = float(data["s_0"])

    if not (underline_s <= s_0 <= overline_s):
        raise ValueError("s_0 must satisfy underline_s <= s_0 <= overline_s.")

    C = [float(value) for value in _require_list(data, "C")]
    D = [float(value) for value in _require_list(data, "D")]
    if len(C) != horizon or len(D) != horizon:
        raise ValueError("C and D must each have length T.")

    has_terminal_target = "s_T_target" in data or "s_T^{target}" in data
    terminal_target = float(data["s_T_target"] if "s_T_target" in data else data["s_T^{target}"]) if has_terminal_target else None

    periods = list(range(1, horizon + 1))
    model = _new_model("Standalone_Storage_MILP")
    model.ModelSense = GRB.MAXIMIZE

    u = {t: model.addVar(vtype=GRB.BINARY, name=f"u_{t}") for t in periods}
    v = {t: model.addVar(vtype=GRB.BINARY, name=f"v_{t}") for t in periods}
    p = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_{t}") for t in periods}
    g = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_{t}") for t in periods}
    s = {t: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"s_{t}") for t in periods}

    model.setObjective(gp.quicksum(C[t - 1] * g[t] - D[t - 1] * p[t] for t in periods))

    for t in periods:
        model.addConstr(underline_p * u[t] <= p[t])
        model.addConstr(p[t] <= overline_p * u[t])
        model.addConstr(underline_g * v[t] <= g[t])
        model.addConstr(g[t] <= overline_g * v[t])
        model.addConstr(u[t] + v[t] <= 1.0)

        prev_s = s_0 if t == 1 else s[t - 1]
        model.addConstr(s[t] == prev_s + alpha * p[t] - beta * g[t])
        model.addConstr(prev_s + alpha * p[t] <= overline_s)
        model.addConstr(prev_s - beta * g[t] >= underline_s)

    if has_terminal_target:
        model.addConstr(s_0 + gp.quicksum(alpha * p[t] - beta * g[t] for t in periods) == terminal_target)

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "u_t": {str(t): (u[t].X if has_solution else None) for t in periods},
        "v_t": {str(t): (v[t].X if has_solution else None) for t in periods},
        "p_t": {str(t): (p[t].X if has_solution else None) for t in periods},
        "g_t": {str(t): (g[t].X if has_solution else None) for t in periods},
        "s_t": {str(t): (s[t].X if has_solution else None) for t in periods},
    }

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
