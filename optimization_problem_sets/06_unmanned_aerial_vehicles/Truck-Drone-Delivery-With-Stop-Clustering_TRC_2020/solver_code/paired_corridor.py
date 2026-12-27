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

"""Single truck tour through paired drone-service locations in a narrow corridor."""
def corridor_data(data):
    import numpy as np
    p=data['parameters'];coords=np.asarray([[z['A_l'],z['B_l']] for z in data['locations']],float);n=len(coords);K=p['K'];F=np.asarray(p['F_l'],float);pairs=coords.reshape(-1,2,2)
    if not n==2*K or K<2 or p['G']!=1 or F.shape!=(n,) or min(p['C_D1'],p['C_D2'],p['C_T'])<0 or not np.isfinite(coords).all():raise ValueError('Invalid paired-service instance')
    delta=coords[:,None,:]-coords[None,:,:];eu=np.sqrt((delta**2).sum(2));man=np.abs(delta).sum(2);del delta
    allowed=eu<=F[:,None];own=np.repeat(np.arange(K),2);gap=(pairs[1:,0,0]-pairs[:-1,1,0]).min();span=np.ptp(coords[:,1]);offset=pairs[:,1,0]-pairs[:,0,0]
    if (offset<=0).any() or not (pairs[:,1,1]==pairs[:,0,1]).all() or (F[1::2]<offset).any() or (allowed&(own[:,None]!=own[None,:])).any() or gap<=span or gap<=0:raise ValueError('Pair ranges or corridor width do not meet the exact tour conditions')
    return dict(n=n,K=K,F=F,eu=eu,man=man,offset=offset,p=p)

def corridor_tour(b):
    import numpy as np
    K=b['K'];D=b['man'][::2,::2];v=np.full((K,K),np.inf);v[0,1]=D[0,1];back=np.zeros(K,dtype=int)
    for j in range(2,K):
        v[:j-1,j]=v[:j-1,j-1]+D[j-1,j];options=v[:j-1,j-1]+D[:j-1,j];k=int(options.argmin());v[j-1,j]=options[k];back[j]=k
    # Recover two increasing paths and insert the final closing edge.
    es=[(K-2,K-1)];i,j=K-2,K-1
    while j>1:
        if i<j-1:es.append((j-1,j));j-=1
        else:k=back[j];es.append((k,j));i,j=k,j-1
    es.append((0,1));adj=[[] for _ in range(K)]
    for i,j in es:adj[i].append(j);adj[j].append(i)
    path=[0];prev=-1
    for _ in range(K-1):
        a=path[-1];j=next((k for k in adj[a] if k!=prev),adj[a][0]);path.append(j);prev=a
    stop=np.asarray(path)*2;tour=float(v[K-2,K-1]+D[K-2,K-1]);return stop,tour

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


def corridor_check(data,sol):
    return _check_reported_objective(sol, _audit_corridor_check(data,sol))


def _audit_corridor_check(data,sol):
    import numpy as np
    b=corridor_data(data);n,K=b['n'],b['K'];z=np.arange(n);dv=sol.get('decision_values',sol.get('variables'));p=b['p']
    if dv is not None:
        x=np.array([[dv[f'x[{i},{j}]'] for j in z] for i in z],float);y=np.array([[dv[f'y[{i},{j}]'] for j in z] for i in z],float);g=float(dv['g']);u=np.array([dv[f'u[{i}]'] for i in range(1,n)],float)
    else:
        plan=sol['corridor_route'];g=float(plan['g']);u=np.asarray(plan['u'],float);x=np.zeros((n,n));y=x.copy()
        for k,a in enumerate((x,y)):
            raw=np.asarray(plan[('x_nonzero','y_nonzero')[k]])
            if raw.ndim!=2 or raw.shape[1]!=2 or not np.issubdtype(raw.dtype,np.integer) or (raw<0).any() or (raw>=n).any() or len(np.unique(raw,axis=0))!=len(raw):raise ValueError('Invalid corridor sparse binary entries')
            a[tuple(raw.T)]=1
    if u.shape!=(n-1,) or not all(np.isfinite(q).all() for q in (x,y,u,np.array(g))):raise ValueError('Invalid corridor decision dimensions')
    bad={};peak=0.
    def check(k,q,equal=False):
        nonlocal peak
        e=float((np.abs(q) if equal else np.asarray(q)).max(initial=0));peak=max(peak,e)
        if e>1e-5:bad[k]=e
    for key,var,lo,hi in [('x',x,0,1),('y',y,0,1),('u',u,1,K-1),('g',g,0,1)]:check(key+'_domain',np.maximum(lo-var,var-hi));check(key+'_integrality',var-np.rint(var),True)
    diag=x.diagonal();check('focal_limit',diag.sum()-K);check('focal_link',x-diag[None,:]);check('assignment',x.sum(1)-1,True);check('depot',x[0,0]-1,True);check('cluster_size',x.sum(0)-g-1);check('range',x*b['eu']-b['F'][:,None]);check('truck_self_arcs',y.diagonal(),True);check('out_degree',y.sum(1)-diag,True);check('in_degree',y.sum(0)-diag,True);mtz=u[:,None]-u[None,:]+(K-1)*y[1:,1:]+(K-3)*y[1:,1:].T-K+2;np.fill_diagonal(mtz,0);check('mtz',mtz);obj=float(p['C_D1']*g+2*p['C_D2']*np.sum(x*b['eu'])+p['C_T']*np.sum(y*b['man']))
    return dict(passed=peak<=1e-5,method='all_assignment_radius_focal_truck_degree_and_lifted_mtz_equations',variables=2*n*n+n,constraints=3+4*n+n*n+n*(n-1)+(n-1)*(n-2),objective_recomputed=obj,max_violation=peak,violations=bad)

def solve_corridor(data,limit=3600):
    import numpy as np,os,time,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=corridor_data(data);n,K,p=b['n'],b['K'],b['p'];stop,tour=corridor_tour(b);lower=p['C_D1']+2*p['C_D2']*b['offset'].sum()+p['C_T']*tour;N=n*n;x=np.arange(N,dtype=np.int32).reshape(n,n);y=x+N;g=2*N;u=g+np.arange(1,n,dtype=np.int32);nv=2*N+n;idx=np.arange(n);diag=x.diagonal();sd=np.ones((n,n),bool);np.fill_diagonal(sd,False);non=np.nonzero(sd);nm=np.nonzero(sd[1:,1:]);rows=[];cols=[];vals=[];rhs=[];sign=[];i=0
    def add(q,v,s):
        nonlocal i
        r=np.arange(i,i+q,dtype=np.int32);i+=q;rhs.append(np.broadcast_to(v,(q,)).astype(float,copy=False));sign.append(np.full(q,s));return r
    def term(row,col,val):
        z,c,v=np.broadcast_arrays(row,col,val);rows.append(z.astype(np.int32,copy=False).ravel());cols.append(c.astype(np.int32,copy=False).ravel());vals.append(v.astype(float,copy=False).ravel())
    r=add(1,K,b'<');term(r,diag,1);r=add(N,0,b'<').reshape(n,n);term(r,x,1);term(r,diag[None,:],-1);r=add(n,1,b'=');term(r[:,None],x,1);r=add(1,1,b'=');term(r,x[0,0],1);r=add(n,1,b'<');term(r[None,:],x,1);term(r,g,-1);r=add(1,1,b'<');term(r,g,1);r=add(n*(n-1),b['F'][non[0]],b'<');term(r,x[non],b['eu'][non]);r=add(n,0,b'=');term(r[non[0]],y[non],1);term(r,diag,-1);r=add(n,0,b'=');term(r[non[1]],y[non],1);term(r,diag,-1);j,k=nm;r=add(len(j),K-2,b'<');term(r,u[j],1);term(r,u[k],-1);term(r,y[j+1,k+1],K-1);term(r,y[k+1,j+1],K-3);r=add(1,0,b'=');term(r,g,p['C_D1']);term(r,x[non],2*p['C_D2']*b['eu'][non]);term(r,y[non],p['C_T']*b['man'][non]);term(r,nv,-1)
    a=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(i,nv+1)).tocsc();a.eliminate_zeros();del rows,cols,vals;rhs=np.concatenate(rhs);sign=np.concatenate(sign);lb=np.zeros(nv+1);ub=np.ones(nv+1);vt=np.full(nv+1,b'B');vt[g:]=b'I';vt[-1]=b'C';ub[y.diagonal()]=0;lb[u]=1;ub[u]=K-1;lb[-1]=lower-1.e-7;ub[-1]=gp.GRB.INFINITY;obj=np.zeros(nv+1);obj[-1]=1;warm=np.zeros(nv+1);warm[x[idx,(idx//2)*2]]=1;warm[y[stop,np.roll(stop,-1)]]=1;warm[g]=1;warm[u]=1;warm[u[stop[1:]-1]]=np.arange(1,K);warm[-1]=lower;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=i,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sign,rhs=rhs,constr_csc=(a.data,a.indices,a.indptr)) as m:
            del a,rhs,sign,lb,ub,vt;m.setAttr('Start',warm);m.Params.Presolve=0;m.Params.MIPGap=1e-8;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-15);m.optimize()
            if not m.SolCount:raise ValueError(f'No returned road corridor incumbent: {m.Status}')
            point=np.asarray(m.getAttr('X'));bound=m.ObjBound;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),runtime_seconds=m.Runtime,nonzeros=m.NumNZs,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit,native_objective=m.ObjVal)
    if np.abs(point[:-1]-np.rint(point[:-1])).max()>1e-6:raise ValueError('Noninteger returned route')
    xx=np.rint(point[x]);yy=np.rint(point[y]);gg=round(point[g]);objective=float(p['C_D1']*gg+2*p['C_D2']*np.sum(xx*b['eu'])+p['C_T']*np.sum(yy*b['man']));sol=dict(status='optimal' if abs(objective-lower)<1e-5 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=abs(bound-objective)/max(1.,abs(objective)),solver_metadata=md,corridor_route=dict(x_nonzero=np.argwhere(xx>.5).tolist(),y_nonzero=np.argwhere(yy>.5).tolist(),g=gg,u=np.rint(point[u]).astype(int).tolist()),optimality_certificate=dict(lower_bound=float(lower),truck_distance=tour,method='Disjoint range components and K stops force one focal point per pair. Any tour crossing an interpair gap four or more times admits a two-edge uncrossing: the horizontal saving exceeds all possible additional vertical travel. The bitonic tour dynamic program minimizes the remaining route, while choosing the leftmost last focal point minimizes horizontal span.'));sol['validation']=corridor_check(data,sol);sol['verification']=sol['validation']
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
