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

"""Sparse implementation of the original capacitated routing MILP with both MTZ families."""
def routing_data(data):
    import numpy as np
    from scipy.spatial.distance import cdist
    d=data['mathematical_model_data'];nodes=d['V'];n=len(nodes)-1
    if nodes!=list(range(n+1)) or d['G'].get('type')!='complete_undirected_graph':raise ValueError('Expected indexed complete graph')
    def item(obj,i):return obj[i] if isinstance(obj,list) or i in obj else obj[str(i)]
    q=np.array([item(d['q'],i) for i in nodes],float);Q=float(d['q_bar']);fleet=d['m']
    if not isinstance(fleet,int) or fleet<1 or q[0]!=0 or not np.isfinite(q).all() or min(q)<0 or max(q)>Q:raise ValueError('Invalid routing capacity data')
    if 'distance_matrix' in d:cost=np.array([[item(item(d['distance_matrix'],i),j) for j in nodes] for i in nodes],float);np.fill_diagonal(cost,0)
    else:
        metric=d['distance_metric']
        if metric['type']!='euclidean_2d':raise ValueError('Unsupported metric')
        xy=np.array([item(d['coordinates'],i) for i in nodes],float);cost=cdist(xy,xy)
        if metric['rounded']:cost=np.floor(cost+.5)
    if not np.isfinite(cost).all() or min(cost.ravel())<0:raise ValueError('Invalid travel costs')
    return n,q,Q,fleet,cost

def routing_path_point(routes,n,q,Q,fleet,cost):
    import numpy as np
    used=set();load=np.zeros(n);order=np.zeros(n);total=0.;arcs=[]
    if len(routes)>fleet:raise ValueError('Fleet limit exceeded')
    for route in routes:
        if len(route)<3 or route[0]!=0 or route[-1]!=0:raise ValueError('Every route must start and finish at the depot')
        cumulative=0
        for p,customer in enumerate(route[1:-1],1):
            if type(customer) is not int or customer<1 or customer>n or customer in used:raise ValueError('Invalid or duplicate customer')
            used.add(customer);cumulative+=q[customer];load[customer-1]=cumulative;order[customer-1]=p
        if cumulative>Q+1e-6:raise ValueError('Route exceeds vehicle capacity')
        for i,j in zip(route,route[1:]):
            arcs.append(i*n+j-int(j>i));total+=cost[i,j]
    if len(used)!=n:raise ValueError('Missing customer')
    return arcs,load,order,float(total)

def routing_routes(point,tail,head,n):
    import numpy as np
    chosen=np.flatnonzero(point>.5);nxt={int(tail[k]):int(head[k]) for k in chosen if tail[k]};routes=[]
    for j in head[chosen[tail[chosen]==0]]:
        route=[0];seen=set();cur=int(j)
        while cur:
            if cur in seen or cur not in nxt:raise ValueError('Broken path in arc assignment')
            route.append(cur);seen.add(cur);cur=nxt[cur]
        routes.append(route+[0])
    if sum(len(r)-1 for r in routes)!=len(chosen):raise ValueError('Disconnected or surplus route arc')
    return routes

def routing_indices(n):
    import numpy as np
    tail=np.repeat(np.arange(n+1,dtype=np.int32),n);head=np.tile(np.arange(n,dtype=np.int32),n+1);head+=head>=tail
    return tail,head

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


def routing_check(data,candidate):
    return _check_reported_objective(candidate, _audit_routing_check(data,candidate))


def _audit_routing_check(data,candidate):
    import numpy as np
    n,q,Q,fleet,cost=routing_data(data);tail,head=routing_indices(n);A=len(tail);dec=candidate.get('decision_values',candidate.get('variables'));routes=candidate.get('routes')
    try:
        if dec is not None:
            x=np.array([dec[f'x[{i},{j}]'] for i,j in zip(tail,head)],float);load=np.array([dec[f'load[{i}]'] for i in range(1,n+1)],float);order=np.array([dec[f'order[{i}]'] for i in range(1,n+1)],float)
            if not np.isfinite(x).all() or max(np.abs(x-np.rint(x)).max(),-x.min(),x.max()-1)>1e-6:raise ValueError('Nonbinary arc')
            routes=routing_routes(x,tail,head,n)
        elif routes is None:raise ValueError('Missing routes or full variable assignment')
        arcs,computed_load,computed_order,obj=routing_path_point(routes,n,q,Q,fleet,cost)
        if dec is None:
            load=computed_load;order=computed_order;x=np.zeros(A);x[arcs]=1
        mask=(tail!=0)&(head!=0);i=tail[mask]-1;j=head[mask]-1
        if not np.isfinite(load).all() or not np.isfinite(order).all():raise ValueError('Nonfinite routing variable')
        violation=max(0.,(q[1:]-load).max(),(load-Q).max(),(1-order).max(),(order-n).max(),(load[i]+q[j+1]-Q*(1-x[mask])-load[j]).max(),(order[i]+1-n*(1-x[mask])-order[j]).max())
        return dict(passed=bool(violation<=1e-5),method='every_directed_arc_customer_degree_route_capacity_and_both_MTZ_families',objective_recomputed=obj,max_violation=float(violation),variables=A+2*n,constraints=2*n*n+2)
    except (KeyError,ValueError,TypeError,IndexError) as exc:
        return dict(passed=False,method='every_directed_arc_customer_degree_route_capacity_and_both_MTZ_families',error=str(exc))

def routing_warm(data,n,q,Q,fleet,cost):
    import numpy as np
    d=data['mathematical_model_data']
    original=d.get('initial_routes',[])
    candidates=[original] if original else []
    if 'coordinates' in d:
        coords=d['coordinates'];xy=np.array([coords[str(i)] if str(i) in coords else coords[i] for i in range(n+1)]);v=xy[1:]-xy[0];angle=np.arctan2(v[:,1],v[:,0]);sorted_ids=np.argsort(angle)+1
        for seed in range(min(20,n)):
            ids=np.roll(sorted_ids,seed*n//min(20,n));rr=[];row=[];load=0
            for c in ids:
                if load+q[c]>Q:
                    rr.append(row);row=[];load=0
                row.append(int(c));load+=q[c]
            if row:rr.append(row)
            if len(rr)<=fleet:
                rr=[[0,*r,0] for r in rr];candidates.append(rr)
    if not candidates:raise ValueError('No feasible start was supplied')
    def value(routes):return sum(cost[a,b] for r in routes for a,b in zip(r,r[1:]))
    r=min(candidates,key=value)
    # Small tour reordering uses dynamic programming on the actual travel metric.
    def order(row):
        if len(row)<2:return list(row)
        if len(row)>11:return list(row)
        m=len(row);size=1<<m;dp=np.full((size,m),np.inf);prev=np.full((size,m),-1,np.int8)
        for j in range(m):dp[1<<j,j]=cost[0,row[j]]
        for mask in range(1,size):
            for j in range(m):
                bit=1<<j
                if not mask&bit or mask==bit:continue
                before=mask^bit;v=dp[before]+cost[np.asarray(row),row[j]];k=int(v.argmin());dp[mask,j]=v[k];prev[mask,j]=k
        j=int((dp[-1]+cost[np.asarray(row),0]).argmin());result=[];mask=size-1
        while mask:result.append(row[j]);k=int(prev[mask,j]);mask^=1<<j;j=k
        return result[::-1]
    return [[0,*order(row[1:-1]),0] for row in r]

def solve_routing_sparse(data,time_limit=3600):
    import os,time,numpy as np,gurobipy as gp
    from scipy import sparse
    from scipy.optimize import linear_sum_assignment
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));n,q,Q,fleet,cost=routing_data(data);warm_routes=routing_warm(data,n,q,Q,fleet,cost);warm_arcs,load,order,warm_cost=routing_path_point(warm_routes,n,q,Q,fleet,cost);tail,head=routing_indices(n);A=len(tail);arc=np.arange(A,dtype=np.int32);inter=(tail!=0)&(head!=0);ci=tail[inter];cj=head[inter];C=int(inter.sum());nvar=A+2*n+1;nr=2*n+2+2*C+1
    # A relaxed transportation assignment permits arbitrary disjoint customer cycles.
    # At least ceil(total demand / capacity) depot copies must serve a customer.
    used_min=int(np.ceil(sum(q)/Q-1e-10));M=n+fleet
    assignment=np.zeros((M,M));assignment[:n,:n]=cost[1:,1:];np.fill_diagonal(assignment[:n,:n],np.inf)
    assignment[n:,:n]=cost[0,1:];assignment[:n,n:]=cost[1:,0,None];assignment[n:n+used_min,n:]=np.inf
    ai,aj=linear_sum_assignment(assignment);lower=float(assignment[ai,aj].sum())
    if 'distance_matrix' not in data['mathematical_model_data'] and not data['mathematical_model_data']['distance_metric']['rounded']:
        lower=max(lower,float(2*q@cost[0]/Q))
    if lower>warm_cost+1e-6:raise ValueError('Routing relaxation exceeds feasible start')
    rows=[];cols=[];vals=[]
    def term(rr,cc,value):
        r,c,v=np.broadcast_arrays(rr,cc,value);rows.append(r.astype(np.int32,copy=False).ravel());cols.append(c.astype(np.int32,copy=False).ravel());vals.append(v.astype(float,copy=False).ravel())
    term(tail[tail!=0]-1,arc[tail!=0],1);term(n+head[head!=0]-1,arc[head!=0],1)
    term(2*n,arc[tail==0],1);term(2*n+1,arc[tail==0],1);term(2*n+1,arc[head==0],-1)
    rr=np.arange(2*n+2,2*n+2+C,dtype=np.int32);term(rr,A+ci-1,1);term(rr,A+cj-1,-1);term(rr,arc[inter],Q);rr=rr+C;term(rr,A+n+ci-1,1);term(rr,A+n+cj-1,-1);term(rr,arc[inter],n)
    term(nr-1,arc,cost[tail,head]);term(nr-1,nvar-1,-1)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,nvar)).tocsc();del vals,rows,cols
    lb=np.r_[np.zeros(A),q[1:],np.ones(n),max(0,lower-1e-7)];ub=np.r_[np.ones(A),np.full(n,Q),np.full(n,n),gp.GRB.INFINITY];rhs=np.r_[np.ones(2*n),fleet,0.,Q-q[cj],np.full(C,n-1),0.];sense=np.full(nr,b'<');sense[:2*n]=b'=';sense[2*n+1]=sense[-1]=b'=';vt=np.full(nvar,b'B');vt[A:]=b'C';obj=np.zeros(nvar);obj[-1]=1;warm=np.r_[np.zeros(A),load,order,warm_cost];warm[warm_arcs]=1;memory=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',memory['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nvar,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,lb,ub,vt,sense,rhs;model.setAttr('Start',warm);model.Params.MIPGap=0;model.Params.Method=1;model.Params.NodefileStart=.5
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(20.,limit*.05));model.optimize()
            if not model.SolCount:raise ValueError(f'No native routing incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'))[:A];routes=routing_routes(point,tail,head,n);bound=max(lower,model.ObjBound);md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,native_incumbents=model.SolCount,peak_allocated_GB=model.MaxMemUsed,host_memory=memory,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=limit,returned_native_incumbent=True,native_objective=model.ObjVal)
    actual=routing_path_point(routes,n,q,Q,fleet,cost)[-1];sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=actual,best_bound=bound,mip_gap=max(0.,actual-bound)/max(1.,abs(actual)),routes=routes,solver_metadata=md,assignment_and_radial_lower_bound=lower);sol['validation']=routing_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
