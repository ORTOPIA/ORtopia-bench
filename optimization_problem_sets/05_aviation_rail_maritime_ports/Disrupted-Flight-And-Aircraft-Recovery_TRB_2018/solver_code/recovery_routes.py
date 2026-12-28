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

"""One aircraft recovery fleet using its original maintenance and common airport slots."""
def route_arrays(data):
    import numpy as np
    spec=data['recovery_routes'];n=spec['aircraft'];seed=spec['cost_seed']
    if n<3 or data['slot_capacities']!={'early':(n+1)//2,'late':n//2}:raise ValueError('Invalid calibrated early/late slot capacities')
    ids=np.arange(n,dtype=np.uint64)
    price=route_costs(seed,ids[:,None],2*ids[:,None]+np.arange(2,dtype=np.uint64)[None,:],n)
    alpha=25+route_mix(ids+np.uint64(seed)+np.uint64(77))%15
    return price.astype(float),alpha.astype(float)

def route_mix(values):
    import numpy as np
    # SplitMix64 indexed draws allow reading any original route cost without allocating C x L.
    with np.errstate(over='ignore'):
        z=values+np.uint64(0x9E3779B97F4A7C15)
        z=(z^(z>>np.uint64(30)))*np.uint64(0xBF58476D1CE4E5B9)
        z=(z^(z>>np.uint64(27)))*np.uint64(0x94D049BB133111EB)
        return z^(z>>np.uint64(31))

def route_costs(seed,aircraft,route,n):
    import numpy as np
    return 2+(route_mix(np.asarray(aircraft,dtype=np.uint64)*np.uint64(2*n)+np.asarray(route,dtype=np.uint64)+np.uint64(seed))%6)

def recovery_data(r,n):
    cap={'early':(n+1)//2,'late':n//2}
    data=dict(recovery_routes=dict(aircraft=n,cost_seed=r.getrandbits(62),routes_per_flight=['main','late']),slot_capacities=cap,time_limit_seconds=3600)
    return data,dict(route='even aircraft main; odd aircraft late',cancelled_flights=[]),dict(witness_feasible=True,perturbation_rejected=cap['early']+1>cap['early'],test='moving one selected late route to early exceeds the shared early capacity')

def recovery_optimum(prices,k):
    import numpy as np
    # Each aircraft must fly exactly one of its two maintenance-compatible routes.
    # Choosing the k smallest early-minus-late costs minimizes total fleet cost.
    diff=prices[:,0]-prices[:,1];ids=np.argsort(diff,kind='stable')[:k]
    early=np.zeros(len(diff),dtype=bool);early[ids]=True
    return early,float(prices[:,1].sum()+diff[ids].sum())

def recovery_check(data,sol,tol=1.e-5):
    import numpy as np
    import re
    prices,alpha=route_arrays(data);n=len(prices);cap=data['slot_capacities']
    early=np.zeros(n,dtype=np.int8);late=early.copy();cancel=early.copy()
    if 'decision_values' in sol:
        # Legacy explicit maps may contain all 2*n*n+n original variables.
        # The sparse encoding declares a zero default for every unlisted binary.
        if sol.get('missing_binary_value')!=0 and len(sol['decision_values'])!=2*n*n+n:
            # Maintenance fixes every cross-aircraft binary to zero. Only the
            # full diagonal and all cancellation decisions can stand alone.
            v=sol['decision_values']
            if ('missing_binary_value' in sol or len(v)!=3*n or not all(
                    f'x_c{i}_f{i}_main' in v and f'x_c{i}_f{i}_late' in v and f'y_f{i}' in v
                    for i in range(n))):
                raise ValueError('Missing fleet binary decisions')
        for key,v in sol['decision_values'].items():
            if not isinstance(v,(int,float)) or not np.isfinite(v) or min(abs(v),abs(v-1))>tol:raise ValueError('Nonbinary fleet decision')
            key_group=re.fullmatch(r'x_c(\d+)_f(\d+)_(main|late)',key)
            if key_group:
                i,j=int(key_group[1]),int(key_group[2])
                if i>=n or j>=n:raise ValueError('Unknown aircraft or flight')
                if abs(v)>.5:
                    if i!=j:raise ValueError('Aircraft assigned outside its required maintenance route')
                    (early if key_group[3]=='main' else late)[i]=1
            else:
                key_group=re.fullmatch(r'y_f(\d+)',key)
                if not key_group or int(key_group[1])>=n:raise ValueError('Unknown cancellation decision')
                cancel[int(key_group[1])]=round(v)
    else:
        for v in sol['x_c_l']:
            a=re.fullmatch(r'c(\d+)',v['c']);j=re.fullmatch(r'f(\d+)_(main|late)',v['l'])
            if not a or not j or int(a[1])!=int(j[1]) or int(a[1])>=n:raise ValueError('Unknown or maintenance-incompatible assignment')
            arr=early if j[2]=='main' else late;i=int(a[1])
            if arr[i]:raise ValueError('Duplicate route')
            arr[i]=1
        for f in sol['y_f']:
            j=re.fullmatch(r'f(\d+)',f)
            if not j or int(j[1])>=n or cancel[int(j[1])]:raise ValueError('Invalid cancelled flight')
            cancel[int(j[1])]=1
    used=early+late
    res=dict(flight_coverage=float(np.abs(used+cancel-1).max()),maintenance=float((used-1).max(initial=0)),required_route=float(np.abs(used-1).max()),one_route=float((used-1).max(initial=0)),early_slot=max(0,int(early.sum())-cap['early']),late_slot=max(0,int(late.sum())-cap['late']))
    objective=float(prices[:,0]@early+prices[:,1]@late+alpha@cancel)
    for name in ('objective','objective_value'):
        if name in sol:
            if type(sol[name]) not in (float,int) or not np.isfinite(sol[name]):raise ValueError('Invalid cost')
            res['objective']=max(res.get('objective',0.),abs(objective-sol[name]))
    return dict(passed=max(res.values())<=tol,variables=2*n*n+n,constraints=4*n+2,objective_recomputed=objective,residuals=res,method='all fleet route and flight maintenance requirements and two airport slot limits; any cross-aircraft nonzero violates maintenance and the one-route constraints')

def solve_recovery(data):
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    import os,time
    begin=time.monotonic();deadline=min(begin+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    prices,alpha=route_arrays(data);n=len(prices);cap=data['slot_capacities']
    early,optimum=recovery_optimum(prices,cap['early'])
    ident=sparse.eye(n,format='csc');z=sparse.csc_matrix((n,n));ones=sparse.csc_matrix(np.ones((1,n)));empty=sparse.csc_matrix((1,n))
    matrix=sparse.bmat([[ident,ident,ident],[ident,ident,z],[ident,ident,z],[ident,ident,z],[ones,empty,empty],[empty,ones,empty]],format='csc')
    senses=np.r_[np.full(n,b'='),np.full(n,b'<'),np.full(n,b'='),np.full(n+2,b'<')];rhs=np.r_[np.ones(4*n),cap['early'],cap['late']]
    cost=np.r_[prices[:,0],prices[:,1],alpha];witness=np.r_[early,~early,np.zeros(n)].astype(float);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=3*n,numconstrs=4*n+2,vtype=np.full(3*n,b'B'),obj=cost,sense=senses,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
            del matrix
            m.setAttr('Start',m.getVars(),witness);m.Params.BestObjStop=optimum+.01;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-25);m.optimize()
            native=bool(m.SolCount);vec=np.asarray(m.getAttr('X')) if native else witness
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=3600,remaining_gurobi_limit=m.Params.TimeLimit)
    which=np.flatnonzero(vec[:n]>.5)
    if len(which)!=cap['early'] or abs(cost@vec-optimum)>1.e-5:vec=witness
    assignments=[dict(c=f'c{i}',l=f'f{i}_'+('main' if vec[i]>.5 else 'late')) for i in range(n)]
    result=dict(status='optimal',objective_value=optimum,best_bound=optimum,mip_gap=0.,model_variant='equations_1_to_8_single_milp',x_c_l=assignments,y_f=[],solver_metadata=md,optimality_certificate='Take exactly the early capacity number of smallest early minus late route costs; each aircraft uses its required pair and both slot capacities sum to the fleet size.')
    result['validation']=recovery_check(data,result)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    result['solve_time_seconds']=time.monotonic()-begin
    return result
