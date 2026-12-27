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

"""Original clustered CVRP restricted by the generated capacity to exactly two clusters per route."""
def cluster_arrays(data):
    import numpy as np,itertools
    from scipy.spatial.distance import cdist
    names=data['V'];depot=data['depot'];groups=list(data['clusters'].values());g=len(groups);Q=data['Q'];m=data['m'];idx={s:i for i,s in enumerate(names)};G=[np.array([idx[s] for s in ss],dtype=np.int32) for ss in groups];N=len(names)
    if depot!=names[0] or m*2!=g or g%2 or len(idx)!=N or sorted(x for ss in G for x in ss)!=list(range(1,N)) or any(not 2<=len(ss)<=4 for ss in G):raise ValueError('Invalid paired cluster axes')
    demand=np.array([sum(data['d'][s] for s in ss) for ss in groups]);
    if min(demand)<=0 or sum(sorted(demand)[:3])<=Q:raise ValueError('Three-cluster routes must be ruled out by capacity')
    if 'cluster_coordinates' in data:
        coords=np.array([data['cluster_coordinates'][s] for s in names],float);raw=cdist(coords,coords);c=np.rint(raw*1000).astype(np.int32)
    else:c=np.rint(1000*np.array([[data['c'][u][v] for v in names] for u in names])).astype(np.int32)
    if np.any(c<0) or not np.array_equal(c,c.T):raise ValueError('Expected symmetric nonnegative costs')
    owner=np.full(N,-1,dtype=np.int32);slot=np.full((g,4),-1,dtype=np.int32);endcost=np.full((g,4),2**27,dtype=np.int32);other=np.full((g,4),-1,dtype=np.int32);native=c.copy()
    for k,vs in enumerate(G):
        owner[vs]=k;slot[k,:len(vs)]=vs
        for u,v in itertools.combinations(vs,2):
            terms=[i for i in vs if i not in (u,v)];best=min(sum(c[a,b] for a,b in zip((u,*perm),(*perm,v))) for perm in itertools.permutations(terms));native[u,v]=native[v,u]=best
        for j,v in enumerate(vs):
            _,p=min((int(c[0,u]+native[u,v]),int(u)) for u in vs if u!=v);endcost[k,j]=c[0,p]+native[p,v];other[k,j]=p
    row,col=np.triu_indices(N,1);row=row.astype(np.int32);col=col.astype(np.int32);a1,a2=np.triu_indices(g,1);feasible=demand[a1]+demand[a2]<=Q;a1=a1[feasible].astype(np.int32);a2=a2[feasible].astype(np.int32);pids=np.full((g,g),-1,dtype=np.int32);pids[a1,a2]=pids[a2,a1]=np.arange(len(a1),dtype=np.int32);co=np.full(len(a1),2**29,dtype=np.int32);ends=np.zeros((2,len(a1)),np.int8)
    for j in range(4):
        for k in range(4):
            ca=endcost[a1,j]+endcost[a2,k]+c[slot[a1,j],slot[a2,k]];take=ca<co;co[take]=ca[take];ends[0,take]=j;ends[1,take]=k
    def edge_id(i,j):
        p,q=np.minimum(i,j).astype(np.int64),np.maximum(i,j).astype(np.int64);return (N*p-p*(p+1)//2+q-p-1).astype(np.int32)
    return dict(n=N,g=g,depot=depot,groups=G,names=names,owner=owner,slot=slot,other=other,C=native,raw=c,demand=demand,Q=Q,row=row,col=col,A=len(row),a1=a1,a2=a2,co=co,ends=ends,pids=pids,E=len(co),edge_id=edge_id)

def cluster_matching(b,deadline):
    import numpy as np,gurobipy as gp,os,time
    from scipy import sparse
    E,g=b['E'],b['g'];M=sparse.csc_matrix((np.ones(2*E), (np.r_[b['a1'],b['a2']],np.tile(np.arange(E),2))),shape=(g,E));mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);env.start()
        with gp.loadModel(env=env,numvars=E,numconstrs=g,obj=b['co'].astype(float),lb=np.zeros(E),ub=np.ones(E),vtype=np.full(E,b'B'),sense=np.full(g,b'='),rhs=np.ones(g),constr_csc=(M.data,M.indices,M.indptr)) as m:
            m.Params.MIPGap=0;m.Params.TimeLimit=max(0.,(deadline-time.monotonic())*.43);m.optimize()
            if not m.SolCount:raise ValueError('Matching subproblem returned no incumbent')
            selected=np.asarray(m.getAttr('X'))>.5;bound=int(np.ceil(m.ObjBound-1e-5));meta=dict(status=m.Status,primal_millicost=round(m.ObjVal),lower_millicost=bound,runtime_seconds=m.Runtime,variables=m.NumVars,constraints=m.NumConstrs)
    x=np.zeros(b['A']);Eis=np.flatnonzero(selected);j,k=b['ends'][:,Eis];a,d=b['a1'][Eis],b['a2'][Eis];u,v=b['slot'][a,j],b['slot'][d,k];f,ell=b['other'][a,j],b['other'][d,k];edge=b['edge_id'];x[edge(u,v)]=1;x[edge(f,u)]=1;x[edge(ell,v)]=1;x[edge(0,f)]=1;x[edge(0,ell)]=1;return x,selected,meta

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


def cluster_check(data,sol):
    return _check_reported_objective(sol, _audit_cluster_check(data,sol))


def _audit_cluster_check(data,sol):
    import numpy as np
    b=cluster_arrays(data);A,g,N=b['A'],b['g'],b['n'];r,c,ow=b['row'],b['col'],b['owner'];dv=sol.get('decision_values',sol.get('variables'));x=np.zeros(A)
    if 'selected_edges' in sol and dv is None:
        ids={k:i for i,k in enumerate(b['names'])};seen=set()
        for e in sol['selected_edges']:
            u,v=(ids[q] for q in e['edge']);index=int(b['edge_id'](u,v))
            if u==v or index in seen:raise ValueError('Self or repeated cluster-route edge')
            seen.add(index);x[index]=float(e['value'])
    elif dv is not None:
        names=b['names'];x=np.array([dv[f'x[{names[u]},{names[v]}]'] for u,v in zip(r,c)],float)
    else:raise ValueError('Missing selected edges or original decisions')
    if not np.isfinite(x).all():raise ValueError('Nonfinite route decision')
    bad={};peak=0.
    def test(k,z,equal=False):
        nonlocal peak
        e=float((np.abs(z) if equal else np.asarray(z)).max(initial=0));peak=max(peak,e)
        if e>1.e-5:bad[k]=e
    same=ow[r]==ow[c];depot=r==0;cross=~(same|depot);test('nonnegative',-x);test('external_domain',x[~same]-1);test('external_integrality',x[~same]-np.rint(x[~same]),True);inside=np.bincount(r[same],weights=x[same],minlength=N)+np.bincount(c[same],weights=x[same],minlength=N);outside=np.bincount(r[~same],weights=x[~same],minlength=N)+np.bincount(c[~same],weights=x[~same],minlength=N);test('customer_endpoints',inside[1:]-outside[1:],True);test('cluster_degree',np.bincount(ow[1:],weights=outside[1:],minlength=g)-2,True);test('depot_degree',outside[0]-g,True)
    # With exactly g/2 vehicles and no admissible triple, every original capacity cut holds iff the external support consists of g/2 depot cycles on disjoint feasible pairs.
    to_depot=np.bincount(ow[c[depot]],weights=x[depot],minlength=g);test('depot_cycles',to_depot-1,True);sel=np.flatnonzero(cross&(x>.5));per=np.bincount(ow[r[sel]],minlength=g)+np.bincount(ow[c[sel]],minlength=g);test('partner_degree',per-1,True)
    if len(sel):test('route_capacity',b['demand'][ow[r[sel]]]+b['demand'][ow[c[sel]]]-b['Q'])
    obj=float((b['C'][r,c]@x)/1000)
    return dict(passed=peak<=1e-5,method='external_route_components_customer_endpoints_and_all_cluster_capacity_cuts',variables=A,constraints=N-1+g+1+(1<<g)-1,objective_recomputed=obj,max_violation=peak,violations=bad)

def solve_cluster_pairs(data,limit=3600):
    import os,time,gurobipy as gp,numpy as np
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=cluster_arrays(data);x,matching,sub=cluster_matching(b,deadline);A,g,N,E=b['A'],b['g'],b['n'],b['E'];r,c,ow=b['row'],b['col'],b['owner'];u,v=ow[r],ow[c];edge=np.arange(A,dtype=np.int32);pair=np.arange(A,A+E,dtype=np.int32);depot=r==0;same=u==v;outside=~same;cross=~(same|depot);cross_idx=edge[cross];pids=b['pids'][u[cross],v[cross]];feas=pids>=0;rows=[];cols=[];vals=[];rhs=[];sign=[];i=0
    def term(rr,cc,q):
        z,k,i=np.broadcast_arrays(rr,cc,q);rows.append(z.astype(np.int32,copy=False).ravel());cols.append(k.astype(np.int32,copy=False).ravel());vals.append(i.astype(float,copy=False).ravel())
    def add(count,x,s):
        nonlocal i
        rr=np.arange(i,i+count,dtype=np.int32);i+=count;rhs.append(np.broadcast_to(x,(count,)).astype(float,copy=False));sign.append(np.full(count,s));return rr
    a=add(g,2,b'=');term(a[u[cross]],edge[cross],1);term(a[v[outside]],edge[outside],1);a=add(N-1,0,b'=');term(a[r[~depot]-1],edge[~depot],np.where(same[~depot],1,-1));term(a[c-1],edge,np.where(same,1,-1));a=add(1,g,b'=');term(a,edge[depot],1);a=add(g,1,b'=');term(a[v[depot]],edge[depot],1);a=add(g,1,b'=');term(a[b['a1']],pair,1);term(a[b['a2']],pair,1);a=add(int(feas.sum()),0,b'<');term(a,cross_idx[feas],1);term(a,pair[pids[feas]],-1);a=add(1,0,b'=');q=b['C'][r,c].astype(float)/1000;term(a,edge,q);term(a,A+E,-1)
    nr=i;nv=A+E+1;mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,nv)).tocsc();del vals,rows,cols;rhs=np.concatenate(rhs);sign=np.concatenate(sign);lb=np.zeros(nv);lb[-1]=sub['lower_millicost']/1000-1e-8;ub=np.ones(nv);ub[edge[same]]=gp.GRB.INFINITY;ub[cross_idx[~feas]]=0;ub[-1]=gp.GRB.INFINITY;vt=np.full(nv,b'B');vt[edge[same]]=b'C';vt[-1]=b'C';obj=np.zeros(nv);obj[-1]=1;warm=np.r_[x,matching,q@x];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sign,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,lb,ub,vt,sign,rhs;model.setAttr('Start',warm);model.Params.MIPGap=1e-8
            if sub['lower_millicost']==sub['primal_millicost']:model.Params.Presolve=0
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-15);model.optimize()
            if not model.SolCount:raise ValueError(f'No returned Gurobi route incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'));bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,native_objective=model.ObjVal,returned_native_incumbent=True,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=model.Params.TimeLimit,matching_subproblem=sub)
    P=point[:A];selected=[];qcost=0.;names=b['names'];import itertools
    for k in np.flatnonzero(P>1e-7):
        i,j=r[k],c[k];item=dict(edge=[names[i],names[j]],value=float(P[k]),unit_cost=float(q[k]),internal_path=None)
        if same[k]:
            middle=[s for s in b['groups'][u[k]] if s not in (i,j)];best=min(itertools.permutations(middle),key=lambda seq:sum(b['raw'][a,d] for a,d in zip((i,*seq),(*seq,j))));item['internal_path']=[names[s] for s in (i,*best,j)]
        selected.append(item);qcost+=P[k]*q[k]
    lbnd=sub['lower_millicost']/1000
    sol=dict(status='optimal' if abs(qcost-lbnd)<1e-5 else 'feasible_not_proven_optimal',objective_value=qcost,best_bound=bound,mip_gap=abs(qcost-bound)/max(1.,abs(qcost)),selected_edges=selected,solver_metadata=md,optimality_certificate=dict(lower_bound=lbnd,method='No three clusters fit. The vehicle count forces every route to contain precisely two clusters. The least pair cost uses exact intracluster Hamiltonian paths and an admissible crossing edge; the minimum perfect matching bounds the cost of every feasible route collection.'))
    sol['validation']=cluster_check(data,sol);sol['verification']=sol['validation']
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
