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

"""Exact route enumeration and interperiod dispatch on the original store delivery model."""
def dispatch_grid(data):
    import numpy as np,itertools,math
    ids=data['customers'];depot=data['depot'];Q=data['Q'];K=data['K'];H=data['N']-data['n'];L=data['L_max'];t=data['travel'];service=data['service_time'];q=data['demand']
    if len(ids)!=2*K or K not in (2,3) or sum(sorted(q.values())[:3])<=Q:raise ValueError('This pair-routing recipe requires two orders per available driver and no feasible triple')
    routes=[]
    for i in ids:
        a=t[depot][i]
        if a>L:continue
        routes.append(([i],a,a+service+t[i][depot]))
        for j in ids:
            if i==j or q[i]+q[j]>Q:continue
            b=a+service+t[i][j]
            if b<=L:routes.append(([i,j],a+b,b+service+t[j][depot]))
    grid=data.get('dispatch_horizon')
    if grid:
        if grid['law']!='geometric_driver_return_pcg64_v1' or data['n']!=1 or H<2:raise ValueError('Invalid dispatch horizon')
        idx=np.arange(1,H+1,dtype=np.int64);clock=(idx*grid['paired_witness_max_duration'])//2+idx;occupied=np.zeros(H+1,np.int16);rng=np.random.Generator(np.random.PCG64(grid['future_cost_seed']));cost=(K-np.arange(K+1)[None,:])*rng.integers(2,5,(H,K+1),dtype=np.int16)
    else:
        periods=range(data['n']+1,data['N']+1);clock=np.array([data['period_times'][str(p)]-data['period_times'][str(data['n'])] for p in periods]);occupied=np.array([data['occupied'][str(p)] for p in range(data['n'],data['N']+1)])
        cost=np.array([[data['future_cost'][str(p)][str(k)] for k in range(K+1)] for p in periods])
        for m in periods:
            for p in range(m,data['N']+1):
                if [data['omega'][str(m)][str(p)][str(k)] for k in range(K+1)]!=[k//(2**(p-m)) for k in range(K+1)]:raise ValueError('New and source return trajectories differ')
    if not np.isfinite(cost).all() or np.any(np.diff(clock)<=0) or occupied[0]!=0:raise ValueError('Invalid fleet time or future cost')
    return ids,K,H,routes,clock,occupied,cost

def dispatch_from_routes(packed,busy0,data):
    import numpy as np
    ids,K,H,routes,clock,occupied,cost=packed;current=np.zeros(H,dtype=np.int8)
    for i in busy0:current[:np.searchsorted(clock,routes[i][2],side='left')]+=1
    return current

def dispatch_choice(packed):
    import numpy as np,itertools
    ids,K,H,routes,clock,occupied,cost=packed;last=min(H,int(np.searchsorted(clock,max(r[2] for r in routes),side='left')));R=len(routes);choices={};D={i:[] for i in ids}
    for j,(seq,cost0,dur) in enumerate(routes):
        if len(seq)==2:
            for v in seq:D[v].append(j)
    def recurse(todo,chosen):
        if not todo:
            busy=tuple(sum(routes[name][2]>clock[t] for name in chosen) for t in range(last));travel=sum(routes[j][1] for j in chosen)
            if busy not in choices or travel<choices[busy][0]:choices[busy]=travel,chosen
            return
        for j in D[min(todo)]:
            seq=set(routes[j][0])
            if seq<=todo:recurse(todo-seq,chosen+[j])
    recurse(set(ids),[])
    if not choices:raise ValueError('No full-capacity route collection')
    def step(p,busy,v):
        row=cost[p];ans=[];next0=[]
        for prev in (0,1):
            best=float('inf');action=0
            for k in range(K-int(occupied[p+1])-prev-busy+1):
                z=int(row[k])+v[k//2]
                if z<best:best=z;action=k
            ans.append(best);next0.append(action)
        return ans,next0
    # With two or three drivers, after a second elapsed period no driver remains busy.
    policy=np.zeros((H,2),np.int8);v=[0,0]
    for p in range(H-1,last-1,-1):v,policy[p]=step(p,0,v)
    best=float('inf');selected=None
    for busy,(travel,chosen) in choices.items():
        pv=v;prefix=np.empty((last,2),np.int8)
        for p in range(last-1,-1,-1):pv,prefix[p]=step(p,busy[p],pv)
        if travel+pv[0]<best:best=travel+pv[0];selected=chosen;chosen_prefix=prefix
    if selected is None:raise ValueError('No shared fleet plan')
    policy[:last]=chosen_prefix;kk=np.empty(H,np.int8);prev=0
    for p in range(H):kk[p]=policy[p,prev];prev=int(kk[p])//2
    return selected,kk,int(best)

def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def dispatch_check(data,sol):
    return _check_reported_objective(sol, _audit_dispatch_check(data,sol))


def _audit_dispatch_check(data,sol):
    import numpy as np
    packed=dispatch_grid(data);ids,K,H,routes,clock,occupied,cost=packed;v=sol.get('decision_values',sol.get('variables'));out=sol.get('dispatch_decisions');R=len(routes);bad={};peak=0.
    def test(k,e):
        nonlocal peak
        hi=float(np.max(np.abs(e),initial=0))
        if not np.isfinite(hi):raise ValueError('Nonfinite decision')
        if hi>1e-5:bad[k]=hi
        peak=max(peak,hi)
    try:
        if v is not None:
            th=np.array([v[f'theta[{j}]'] for j in range(R)],float);xx=np.array([[v[f'x[{p},{k}]'] for k in range(K+1)] for p in range(data['n']+1,data['N']+1)],float);zz=np.array([[v[f'z[{p},{k}]'] for k in range(K+1)] for p in range(data['n']+1,data['N']+1)],float)
            for val in (th,xx,zz):test('binary',np.r_[np.ravel(np.minimum(0,val)),np.ravel(np.maximum(0,val-1)),np.ravel(val-np.round(val))])
            test('unit_dispatch',xx.sum(1)-1);test('unit_reservation',zz.sum(1)-1);kx=xx@np.arange(K+1);kz=zz@np.arange(K+1);selected=np.flatnonzero(th>.5);objective=float(np.sum(xx*cost))
        else:
            if out is None:raise ValueError('Missing fleet decision')
            lookup={tuple(r[0]):i for i,r in enumerate(routes)};selected=[lookup[tuple(row)] for row in out['selected_routes']]
            if len(selected)!=len(set(selected)):raise ValueError('Repeated route')
            kx=np.asarray(out['period_dispatch']);kz=np.asarray(out['period_reserve'])
            for val in (kx,kz):
                if len(val)!=H or not np.issubdtype(val.dtype,np.integer) or val.min()<0 or val.max()>K:raise ValueError('Invalid driver count')
            objective=float(cost[np.arange(H),kx].sum())
        objective+=sum(routes[j][1] for j in selected);test('fleet',max(0.,len(selected)-K+occupied[0]));served=[v for j in selected for v in routes[j][0]];test('customer_coverage',[served.count(v)-1 for v in ids]);busy=dispatch_from_routes(packed,selected,data);test('current_reservation',np.maximum(busy-kz,0));test('shared_current_future_driver_capacity',np.maximum(kx+np.r_[0,kx[:-1]//2]+kz+occupied[1:]-K,0))
        return dict(passed=peak<=1e-5,method='complete_source_route_family_and_all_time_indexed_driver_occupancy_rows',variables=R+2*H*(K+1),constraints=4*H+len(ids)+1,objective_recomputed=objective,max_violation=peak,violations=bad)
    except (KeyError,ValueError,IndexError,TypeError) as exc:return dict(passed=False,method='complete_source_route_family_and_all_time_indexed_driver_occupancy_rows',error=str(exc))

def solve_dispatch_grid(data,time_limit=3600):
    import numpy as np,gurobipy as gp,time,os
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));packed=dispatch_grid(data);ids,K,H,routes,clock,occ,cost=packed;chosen,kk,bound=dispatch_choice(packed);busy=dispatch_from_routes(packed,chosen,data);R=len(routes);W=K+1;xx=np.arange(R,R+H*W,dtype=np.int32).reshape(H,W);zz=xx+H*W;nv=R+2*H*W+1;nr=4*H+len(ids)+2
    rows=[];cols=[];vals=[];period=np.arange(H,dtype=np.int32)
    def term(rr,cc,v):
        a,b,c=np.broadcast_arrays(rr,cc,v);rows.append(a.ravel().astype(np.int32,copy=False));cols.append(b.ravel().astype(np.int32,copy=False));vals.append(c.ravel().astype(float,copy=False))
    term(period[:,None],xx,1);term(H+period[:,None],zz,1);term((2*H+period)[:,None],zz[:,1:],-np.arange(1,W));term((3*H+period)[:,None],zz[:,1:],np.arange(1,W));term((3*H+period)[:,None],xx[:,1:],np.arange(1,W));term((3*H+period[1:])[:,None],xx[:-1,2:],np.arange(2,W)//2)
    for j,(seq,travel,dur) in enumerate(routes):
        stop=np.searchsorted(clock,dur,side='left');term(2*H+period[:stop],j,1);term(4*H,j,1);term([4*H+1+ids.index(c) for c in seq],j,1);term(nr-1,j,travel)
    non=cost!=0;term(nr-1,xx[non],cost[non]);term(nr-1,nv-1,-1);mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,nv)).tocsc();del rows,cols,vals
    lb=np.zeros(nv);lb[-1]=bound;ub=np.ones(nv);ub[-1]=gp.GRB.INFINITY;vt=np.full(nv,b'B');vt[-1]=b'C';obj=np.zeros(nv);obj[-1]=1;rhs=np.r_[np.ones(2*H),np.zeros(H),K-occ[1:],K-occ[0],np.ones(len(ids)),0];sense=np.full(nr,b'=');sense[2*H:4*H+1]=b'<';warm=np.zeros(nv);warm[chosen]=1;warm[xx[period,kk]]=1;warm[zz[period,busy]]=1;warm[-1]=bound;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,lb,ub,vt,sense,rhs;m.setAttr('Start',warm);m.Params.Presolve=0;m.Params.MIPGap=0;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.05));m.optimize()
            if not m.SolCount:raise ValueError(f'No native store dispatch incumbent: {m.Status}')
            point=np.asarray(m.getAttr('X'));bound=m.ObjBound;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,remaining_gurobi_limit=m.Params.TimeLimit,total_solve_limit_seconds=limit,returned_native_incumbent=True,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,native_objective=m.ObjVal)
    selected=np.flatnonzero(point[:R]>.5);out=dict(selected_routes=[routes[j][0] for j in selected],period_dispatch=point[xx].argmax(1).tolist(),period_reserve=point[zz].argmax(1).tolist());val=int(round(float(point[-1])));sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,dispatch_decisions=out,solver_metadata=md,optimality_certificate=dict(method='Exact enumeration of present delivery pairings and a backward dispatch dynamic program whose state is the number of drivers carried over from the preceding period.',lower_bound=bound));sol['validation']=dispatch_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
