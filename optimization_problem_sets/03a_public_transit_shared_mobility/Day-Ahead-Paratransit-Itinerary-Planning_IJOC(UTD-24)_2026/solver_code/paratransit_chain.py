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

"""Single-route and adjacent-pair day-ahead itineraries over a shared route sequence."""
def paratransit_population(n,seed):
    return dict(route_chain_population=dict(routes=n,seed=seed,scenarios=['w1','w2']),W=n)

def paratransit_arrays(data):
    import numpy as np,random
    if 'route_chain_population' in data:
        p=data['route_chain_population'];n=p['routes'];rng=random.Random(p['seed']);sc=p['scenarios']
        if n<1 or sc!=['w1','w2']:raise ValueError('Expected one route chain and two demand scenarios')
        def draws(lo,hi,k):return np.fromiter((rng.uniform(lo,hi) for _ in range(k)),float,count=k)
        f=rng.uniform(.2,.8);ell=draws(1.,3.,2*n-1);values=draws(1.,3.,n);beta=draws(0,.5,2*(3*n-2)).reshape(2,-1);prob=np.array([.5,.5]);W=data['W']
    else:
        R=data['R_all'];n=len(R);sc=data['Omega'];I=data['I'];f=data['f'];W=data['W'];num=[f'single{i}' for i in range(n)]+[f'pair{i}' for i in range(n-1)];routes=[[R[i]] for i in range(n)]+[[R[i],R[i+1]] for i in range(n-1)]
        if I!=num or R!=[f'r{i}' for i in range(n)] or len(sc)!=2 or any(data['I_omega'][s]!=I or data['R_omega_ns'][s] or data['A_omega'][s] or any(data['R_iomega_in'][s][i] or data['R_iomega'][s][i]!=rs for i,rs in zip(I,routes)) for s in sc):raise ValueError('Changed chain itinerary incidence')
        ell=np.array([data['ell_i'][i] for i in I]);values=np.array([data['v_r'][i] for i in R]);beta=np.array([[data['beta_ir_omega'][s][i][r] for i,rs in zip(I,routes) for r in rs] for s in sc]);prob=np.array([data['p_omega'][s] for s in sc])
    route=np.r_[np.arange(n),np.column_stack((np.arange(n-1),np.arange(1,n))).ravel()].astype(np.int32);it=np.r_[np.arange(n),np.repeat(np.arange(n,2*n-1),2)].astype(np.int32);cy=prob[:,None]*(f+values[route]-beta)
    if not np.isfinite(ell).all() or not np.isfinite(cy).all() or min(cy.ravel())<0 or W<0 or int(W)!=W:raise ValueError('Invalid staffing budget or negative outsourcing coefficient')
    return dict(n=n,ell=ell,cy=cy,route=route,it=it,W=W,sc=sc)

def paratransit_optimum(b):
    import numpy as np
    n=b['n'];c=b['ell'];opt=np.empty(n+1);choice=np.zeros(n+1,dtype=np.int8);opt[0]=0.;opt[1]=c[0]
    for length in range(2,n+1):
        single=opt[length-1]+c[length-1];pair=opt[length-2]+c[n+length-2]
        if single<=pair:opt[length]=single
        else:opt[length]=pair;choice[length]=1
    x=np.zeros(2*n-1);last=n
    while last>0:
        if choice[last]:x[n+last-2]=1;last-=2
        else:x[last-1]=1;last-=1
    return x,float(opt[-1])

def paratransit_check(data,candidate):
    import numpy as np
    b=paratransit_arrays(data);n=b['n'];N=2*n-1;M=3*n-2;dec=candidate.get('decision_values',candidate.get('variables'));v=candidate.get('itinerary_plan');sc=b['sc']
    if v is not None:
        def sparse_binary(size,ids):
            if not isinstance(ids,list) or any(type(i)!=int or not 0<=i<size for i in ids) or len(set(ids))!=len(ids):raise ValueError('Invalid or repeated decision index')
            x=np.zeros(size);x[ids]=1;return x
        x=sparse_binary(N,v['staffed_itinerary_indices']);y=np.array([sparse_binary(M,v['outsourced_membership_indices'][s]) for s in sc])
    else:
        # A complete chain can be named either r0..r(n-1) or r1..rn.
        # Require all itinerary and scenario membership names in the same
        # convention. Never infer an offset for a partial or mixed map.
        one_based=dec is not None and 'x_single0' not in dec and f'x_single{n}' in dec
        if one_based and len(dec)!=N+len(sc)*M:raise ValueError('Incomplete one-based itinerary map')
        origin=int(one_based)
        ids=[f'single{i+origin}' for i in range(n)]+[f'pair{i+origin}' for i in range(n-1)]
        raw=dec if dec is not None else candidate.get('y_ir_omega',{})
        def lookup(s,i,r):
            return f'y_{s}_{i}_r{r+origin}' if dec is not None else f'{s},{i},r{r}'
        x=np.array([dec['x_'+i] if dec is not None else candidate['x_i'][i] for i in ids],float)
        y=np.array([[raw[lookup(s,ids[it],route)] for it,route in zip(b['it'],b['route'])] for s in sc],float)
    if not np.isfinite(x).all() or not np.isfinite(y).all():raise ValueError('Non-finite decision')
    coverage=x[:n].copy();coverage[:-1]+=x[n:];coverage[1:]+=x[n:];assigned=y[:,:n];pairs=y[:,n:].reshape(2,n-1,2);out=np.concatenate((assigned,pairs.sum(2)),axis=1);route_out=assigned.copy();route_out[:,:-1]+=pairs[:,:,0];route_out[:,1:]+=pairs[:,:,1];peak=0.;bad={}
    def check(name,val):
        nonlocal peak
        e=float(np.asarray(val).max(initial=0.));peak=max(e,peak)
        if e>1e-5:bad[name]=e
    for z in (x,y):check('lower_bound',-z);check('upper_bound',z-1);check('integrality',abs(z-np.rint(z)))
    check('staffing_budget',x.sum()-b['W']);check('route_cover',abs(coverage-1));check('incoming_and_outgoing',-route_out);check('itinerary_activation',out-x[None,:]);obj=float(b['ell']@x+(b['cy']*y).sum())
    for key in ('objective_value','objective'):
        if key in candidate:
            reported=candidate[key]
            if type(reported) not in (int,float) or not np.isfinite(reported):raise ValueError('Non-finite objective')
            check('objective',abs(obj-reported))
    return dict(passed=peak<=1e-5,route_label_origin=(origin if v is None else 0),method='source_day_ahead_route_coverage_and_two_scenario_activation',variables=N+2*M,constraints=9*n-1,objective_recomputed=obj,max_violation=peak,violations=bad)

def solve_paratransit(data,limit=3600,reference=None):
    import os,time,numpy as np,gurobipy as gp
    from scipy import sparse
    start=time.monotonic();deadline=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=paratransit_arrays(data);n=b['n'];N=2*n-1;M=3*n-2;nv=N+2*M;ns=9*n-1;xi,lower=paratransit_optimum(b);c=np.r_[b['ell'],b['cy'].ravel()];rows=[];cols=[];vals=[];sense=np.full(ns+1,b'<');rhs=np.zeros(ns+1);rhs[0]=b['W'];rhs[1:1+n]=1.;sense[1:1+n]=b'=';sense[-1]=b'='
    def term(row,col,val):
        p,q,r=np.broadcast_arrays(row,col,val);rows.append(p.astype(np.int32,copy=False).ravel());cols.append(q.astype(np.int32,copy=False).ravel());vals.append(r.astype(float,copy=False).ravel())
    term(0,np.arange(N),1);term(1+b['route'],b['it'],1);ix=np.arange(M,dtype=np.int32);offset=1+n
    for s in range(2):
        cidx=N+s*M+ix;term(offset+b['route'],cidx,-1);term(offset+n+b['route'],cidx,-1);term(offset+2*n+b['it'],cidx,1);term(offset+2*n+np.arange(N),np.arange(N),-1);offset+=2*n+N
    assert offset==ns;term(ns,np.arange(nv),c);term(ns,nv,-1);a=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(ns+1,nv+1)).tocsc();del rows,cols,vals;lb=np.zeros(nv+1);lb[-1]=lower-1e-7;obj=np.zeros(nv+1);obj[-1]=1;ub=np.ones(nv+1);ub[-1]=gp.GRB.INFINITY;vt=np.full(nv+1,b'B');vt[-1]=b'C';mem=memory_settings()
    if reference is not None:xi=np.asarray(reference,dtype=float)
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=ns+1,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(a.data,a.indices,a.indptr)) as model:
            del a,lb,ub,vt,rhs,sense
            if xi.sum()<=b['W']:model.setAttr('Start',np.r_[xi,np.zeros(2*M),b['ell']@xi]);model.Params.Presolve=0
            model.Params.MIPGap=1e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-12);model.optimize()
            if not model.SolCount:raise ValueError(f'Staffing model has no returned incumbent, Gurobi {model.Status}')
            values=np.asarray(model.getAttr('X'));objective=model.ObjVal;bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=model.Params.TimeLimit,returned_native_incumbent=True)
    if np.abs(values[:-1]-np.rint(values[:-1])).max()>1e-6:raise ValueError('Returned non-integral staffing or outsourcing decisions')
    x=values[:N];y=values[N:-1].reshape(2,M);md['native_gurobi_objective']=objective;objective=float(b['ell']@np.rint(x)+(b['cy']*np.rint(y)).sum());plan=dict(staffed_itinerary_indices=np.flatnonzero(x>.5).tolist(),outsourced_membership_indices={s:np.flatnonzero(y[j]>.5).tolist() for j,s in enumerate(b['sc'])},itinerary_order='single routes in increasing order, then adjacent pairs in increasing order',membership_order='itinerary order, then ascending route within each itinerary');sol=dict(status='optimal' if abs(lower-objective)<=1.e-5 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=abs(bound-objective)/max(1.,abs(objective)),itinerary_plan=plan,solver_metadata=md,optimality_certificate=dict(lower_bound=lower,method='Dynamic programming evaluates all path tilings by singleton and adjacent-pair itineraries. Outsourcing costs are nonnegative; the optimum for unrestricted staffing is a lower bound for any staffing budget.'));sol['validation']=paratransit_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol,x
