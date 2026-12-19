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

"""One shared bicycle truck route collection under distinct station demand scenarios."""
def bicycle_population(base,n,rng,scenarios):
    import math
    if not 2<=n<=16 or scenarios<1 or scenarios>5**n:raise ValueError('Distinct sampled needs require 2..16 stations and no more than 5**stations scenarios')
    coords=[(rng.uniform(0,50),rng.uniform(0,50)) for _ in range(n+1)];cost=[[round(1+math.dist(coords[i],coords[j]),3) if i!=j else 0 for j in range(n+1)] for i in range(n+1)];return dict(bicycle_population=dict(stations=n,station_coordinates=coords,arc_cost=cost,demand_codes=rng.sample(range(5**n),scenarios),demand_encoding='station index i=1..n: (-1 if odd else +1) times (3 + base-5 digit i-1)'),parameters=dict(Q=8*n,delta=.1,c_min=min(x for row in cost for x in row if x>0),varepsilon=.2))

def bicycle_arrays(data):
    import numpy as np,math
    if 'bicycle_population' in data:
        p=data['bicycle_population'];n=p['stations'];C=np.asarray(p['arc_cost'],float);codes=np.asarray(p['demand_codes'],dtype=np.int64);D=np.column_stack([((codes//5**i)%5+3)*(-1 if i%2==0 else 1) for i in range(n)]);W=len(codes);prob=np.full(W,1/W);H=np.full(n,20.);stock=np.full(n,10.)
        if (codes<0).any() or (codes>=5**n).any() or len(np.unique(codes))!=W:raise ValueError('Invalid or duplicated generated demand codes')
    else:
        v=data['sets']['V0'];sc=data['sets']['Omega'];n=len(v);W=len(sc);C=np.array([[0 if i==j else data['c'][f'({i},{j})'] for j in range(n+1)] for i in range(n+1)]);D=np.array([[data['scenarios'][str(w)]['q'][str(j)] for j in v] for w in sc]);prob=np.array([data['scenarios'][str(w)]['p'] for w in sc]);H=np.array([data['stations'][str(j)]['H'] for j in v]);stock=np.array([data['stations'][str(j)]['d'] for j in v]);
        if v!=list(range(1,n+1)) or sc!=list(range(1,W+1)):raise ValueError('Changed station or scenario axes')
    params=data['parameters'];Q=params['Q'];ep=params['varepsilon']*params['c_min'];delta=params['delta'];arcs=[(i,j) for i in range(n+1) for j in range(n+1) if i!=j];inds={e:k for k,e in enumerate(arcs)};cost=C[tuple(np.array(arcs).T)];minus=np.minimum(np.ceil(delta*H),stock);plus=np.minimum(np.ceil(delta*H),H-stock)
    if C.shape!=(n+1,n+1) or n<2 or not 1<=W or min(cost)<0 or min(prob)<0 or abs(prob.sum()-1)>1e-8 or not np.isfinite(C).all() or not np.isfinite(D).all() or Q<0 or ep<0:raise ValueError('Invalid bicycle instance')
    if any(C[i,j]>C[i,0]+C[0,j]+1e-10 for i in range(1,n+1) for j in range(1,n+1) if i!=j):raise ValueError('Depot shortcut cannot certify the unrestricted route lower bound')
    return dict(n=n,A=len(arcs),W=W,arcs=arcs,inds=inds,cost=cost,C=C,D=D,prob=prob,Q=Q,ep=ep,minus=minus,plus=plus)

def bicycle_optimum(b):
    import numpy as np
    n,C=b['n'],b['C'];N=1<<n;val=np.full((N,n),np.inf);prev=np.full((N,n),-1,dtype=np.int16)
    for j in range(n):val[1<<j,j]=C[0,j+1]
    for state in range(1,N):
        remaining=[k for k in range(n) if not state&(1<<k)]
        for j in range(n):
            if state&(1<<j):
                for k in remaining:
                    nxt=state|(1<<k);cost=val[state,j]+C[j+1,k+1]
                    if cost<val[nxt,k]:val[nxt,k]=cost;prev[nxt,k]=j
    last=int(np.argmin(val[-1]+C[1:,0]));lower=float(val[-1,last]+C[last+1,0]);route=[];state=N-1
    while state:route.append(last+1);i=int(prev[state,last]);state-=1<<last;last=i
    return route[::-1],lower

def bicycle_traffic(b,route):
    import numpy as np
    n,A,W=b['n'],b['A'],b['W'];visit=[0,*route,0];edges=[b['inds'][ij] for ij in zip(visit,visit[1:])];x=np.zeros(A);x[edges]=1;trajectory=np.column_stack((np.zeros(W),b['D'][:,np.asarray(route)-1].cumsum(axis=1)));trajectory-=trajectory.min(axis=1)[:,None];f=np.zeros((A,W));f[edges]=trajectory.T;return x,f

def bicycle_read(b,sol):
    import numpy as np
    n,A,W=b['n'],b['A'],b['W'];d=sol.get('decision_values',sol.get('variables'));p=sol.get('bike_flows')
    if p is None:
        x=np.array([d[f'x[{i},{j}]'] for i,j in b['arcs']],float);f=np.array([[d[f'f[{i},{j},{w}]'] for w in range(1,W+1)] for i,j in b['arcs']],float);s=np.array([[[d[f'{name}[{j},{w}]'] for w in range(1,W+1)] for j in range(1,n+1)] for name in ('s_minus','s_plus')],float)
    else:
        def vectors(seq,k):
            if len(seq)!=k:raise ValueError('Incorrect number of scenario profiles')
            return np.array([np.full(W,q['constant']) if isinstance(q,dict) else q for q in seq],float)
        x=np.asarray(p['route_arcs'],float);f=vectors(p['flows_by_arc'],A);s=np.array([vectors(p[k],n) for k in ('s_minus','s_plus')]);
    if x.shape!=(A,) or f.shape!=(A,W) or s.shape!=(2,n,W) or not all(np.isfinite(u).all() for u in (x,f,s)):raise ValueError('Invalid bicycle decisions')
    return x,f,s

def bicycle_check(data,sol):
    import numpy as np
    b=bicycle_arrays(data);x,f,ss=bicycle_read(b,sol);n,A,W=b['n'],b['A'],b['W'];src,dst=np.array(b['arcs']).T;peak=0.;viol={}
    def test(name,val,equal=False):
        nonlocal peak
        z=np.abs(val) if equal else np.asarray(val);e=float(z.max(initial=0));peak=max(peak,e)
        if e>1.e-5:viol[name]=e
    test('route_lower',-x);test('route_upper',x-1);test('route_integrality',x-np.rint(x),True);test('flow_nonnegative',-f);test('truck_capacity',f-b['Q']*x[:,None]);test('slack_nonnegative',-ss);test('pickup_slack_limit',ss[0]-b['minus'][:,None]);test('delivery_slack_limit',ss[1]-b['plus'][:,None]);succ={}
    for j in range(1,n+1):
        i1=src==j;i2=dst==j;test('out_degree',sum(x[i1])-1,True);test('in_degree',sum(x[i2])-1,True);test('station_balance',f[i1].sum(0)-f[i2].sum(0)-b['D'][:,j-1]-ss[0,j-1]+ss[1,j-1],True);z=np.flatnonzero(i1&(x>.5));succ[j]=int(dst[z[0]]) if len(z)==1 else 0
    for (i,j),k in b['inds'].items():
        if 0<i<j:test('opposite_arcs',x[k]+x[b['inds'][(j,i)]]-1)
    for j in succ:
        seen=set();cur=j
        while cur and cur not in seen:seen.add(cur);cur=succ[cur]
        if cur:test('connected_to_depot',1);break
    obj=float(b['cost']@x+b['ep']*(ss.sum((0,1))@b['prob']));claimed=float(sol.get('objective_value',sol.get('objective')))
    if not np.isfinite(claimed):raise ValueError('Nonfinite bicycle objective')
    test('objective',obj-claimed,True);subsets=(1<<n)-1-n-n*(n-1)//2
    return dict(passed=peak<=1.e-5,method='all_station_degrees_subtour_family_scenario_truck_flow_and_shortage_limits',variables=A+W*(A+2*n),constraints=2*n+n*(n-1)+W*(A+3*n)+subsets,max_violation=peak,violations=viol,objective_recomputed=obj)

def solve_selected_route(b, route, travel_bound, limit):
    import time, os
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    start=time.monotonic()
    deadline=min(start+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    n,w=b["n"],b["W"]
    nodes=[0,*route,0]
    edges=np.array([b["inds"][pair] for pair in zip(nodes,nodes[1:])])
    demand=b["D"][:,np.asarray(route)-1].T
    traj=np.vstack((np.zeros(w),np.cumsum(demand,axis=0)))
    traj-=traj.min(axis=0)
    if traj.max()>b["Q"]+1e-8:return None
    # Fix the route only after the travel lower bound is attained with zero lost service.
    shape=(n,w)
    rows=np.arange(n*w,dtype=np.int32).reshape(shape)
    flowcols=(n+1)*w
    nv=flowcols+2*n*w
    ii=rows.ravel()
    columns=np.concatenate((ii,ii+w,flowcols+ii,flowcols+n*w+ii))
    matrix=sparse.coo_matrix((np.repeat([-1.,1.,-1.,1.],n*w),
                             (np.tile(ii,4),columns)),shape=(n*w,nv)).tocsc()
    upper=np.concatenate((np.full(flowcols,b["Q"],float),np.repeat(b["minus"][np.asarray(route)-1],w),
                          np.repeat(b["plus"][np.asarray(route)-1],w)))
    penalty=np.tile(b["prob"]*w*b["ep"],2*n)
    costs=np.concatenate((np.zeros(flowcols),penalty))
    warm=np.concatenate((traj.ravel(),np.zeros(2*n*w)))
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=n*w,obj=costs,ub=upper,rhs=demand.ravel(),
                          sense=np.full(n*w,b'='),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,columns,costs,upper
            model.Params.Method=0;model.Params.LPWarmStart=1
            model.setAttr("PStart",warm);model.setAttr("DStart",np.zeros(n*w))
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise RuntimeError(f"No incumbent for bike redistribution, native status {model.Status}")
            point=np.asarray(model.getAttr("X"))
            objective=travel_bound+float(model.ObjVal)/w
            metadata=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                          solver_seconds=model.Runtime,runtime_seconds=model.Runtime,host_memory=mem,returned_native_incumbent=True)
    route_arcs=np.zeros(b["A"]);route_arcs[edges]=1
    flows=[dict(constant=0.) for _ in range(b["A"])]
    def encode(part):
        return dict(constant=float(part[0])) if np.all(part==part[0]) else part.tolist()
    selected=point[:flowcols].reshape(n+1,w)
    for edge,load in zip(edges,selected):flows[int(edge)]=encode(load)
    inverse=np.argsort(route)
    slacks=point[flowcols:].reshape(2,n,w)
    payload=dict(route_arcs=route_arcs.tolist(),flows_by_arc=flows,s_minus=[encode(q) for q in slacks[0,inverse]],
                 s_plus=[encode(q) for q in slacks[1,inverse]],arc_order="ordered depot and station pairs",scenario_order="demand_codes order")
    a=b["A"]
    sec=2**n-1-n-n*(n-1)//2
    metadata.update(source_variables=a+w*(a+2*n),source_constraints=2*n+n*(n-1)+w*(a+3*n)+sec,
                    reduced_model=metadata["actual_counts"],total_solve_limit_seconds=limit)
    return dict(status="optimal" if abs(objective-travel_bound)<=1e-5 else "feasible_not_proven_optimal",
                objective_value=objective,best_bound=travel_bound,maximum_truck_load=float(selected.max()),
                solver_metadata=metadata,bike_flows=payload,optimality_certificate=dict(lower_bound=travel_bound,
                method="Held-Karp minimizes common route travel. Zero lost-service penalties meet its global bound for these demands; Gurobi determines feasible loads and shortages for the selected route."))

def solve_bicycle(data,limit=3600,ref=None):
    if data.get("bicycle_population",{}).get("route_projection")=="held-karp-recourse-v1":
        spec=bicycle_arrays(data)
        route,bound=bicycle_optimum(spec)
        selected=solve_selected_route(spec,route,bound,limit)
        if selected is not None:
            selected["validation"]=bicycle_check(data,selected)
            if not selected["validation"]["passed"]:raise ValueError(selected["validation"])
            return selected,None
    import numpy as np,gurobipy as gp,os,time,itertools
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=bicycle_arrays(data);n,A,W=b['n'],b['A'],b['W'];route,lower=bicycle_optimum(b);xi,flow=bicycle_traffic(b,route);initial=float(flow.max())<=b['Q'];arc_to=b['inds'];f=np.arange(A,A+A*W,dtype=np.int32).reshape(A,W);sm=np.arange(f.max()+1,f.max()+1+n*W,dtype=np.int32).reshape(n,W);sp=sm+n*W;nv=int(sp.max()+1);rows=[];cols=[];vals=[];rhs=[];sign=[];i=0
    def term(r,c,val):
        a,x,z=np.broadcast_arrays(r,c,val);rows.append(a.astype(np.int32,copy=False).ravel());cols.append(x.astype(np.int32,copy=False).ravel());vals.append(z.astype(float,copy=False).ravel())
    def add(count,v,sg):
        nonlocal i
        ix=np.arange(i,i+count,dtype=np.int32);i+=count;rhs.append(np.broadcast_to(v,(count,)).astype(float,copy=False));sign.append(np.full(count,sg));return ix
    src,dst=np.array(b['arcs']).T;edges=np.arange(A,dtype=np.int32);r=add(n,1,b'=');term(r[dst[dst>0]-1],edges[dst>0],1);r=add(n,1,b'=');term(r[src[src>0]-1],edges[src>0],1)
    for edge,k in arc_to.items():
        j,h=edge
        if j>0 and h>0:r=add(1,1,b'<');term(r,[k,arc_to[h,j]],1)
    for count in range(3,n+1):
        for sub in itertools.combinations(range(1,n+1),count):
            r=add(1,count-1,b'<');term(r,[arc_to[j,k] for j in sub for k in sub if j!=k],1)
    r=add(A*W,0,b'<').reshape(A,W);term(r,f,1);term(r,edges[:,None],-b['Q']);r=add(n*W,b['D'].T.ravel(),b'=').reshape(n,W);term(r[src[src>0]-1],f[src>0],1);term(r[dst[dst>0]-1],f[dst>0],-1);term(r,sm,-1);term(r,sp,1)
    for j,upper in ((sm,b['minus']),(sp,b['plus'])):r=add(n*W,np.repeat(upper,W),b'<');term(r,j.ravel(),1)
    cost=np.zeros(nv);cost[:A]=b['cost'];cost[sm]=cost[sp]=b['ep']*b['prob'];r=add(1,0,b'=');z=np.flatnonzero(cost);term(r,z,cost[z]);term(r,nv,-1);a=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(i,nv+1)).tocsc();del vals,rows,cols;rhs=np.concatenate(rhs);sign=np.concatenate(sign);ub=np.full(nv+1,gp.GRB.INFINITY);ub[:A]=1;lb=np.zeros(nv+1);lb[-1]=lower-1e-8;obj=np.zeros(nv+1);obj[-1]=1;vt=np.full(nv+1,b'C');vt[:A]=b'B';warm=np.zeros(nv+1);warm[:A]=xi;warm[f]=flow;warm[-1]=lower;mem=memory_settings()
    if ref is not None:warm=ref;initial=True
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=i,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sign,rhs=rhs,constr_csc=(a.data,a.indices,a.indptr)) as model:
            del a,sign,rhs,ub,lb,vt
            if initial:model.setAttr('Start',warm);model.Params.Presolve=0
            model.Params.MIPGap=1e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-15);model.optimize()
            if not model.SolCount:raise ValueError(f'No returned bike-rebalancing incumbent, status {model.Status}')
            point=np.asarray(model.getAttr('X'));native_obj=model.ObjVal;bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,native_objective=native_obj,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=model.Params.TimeLimit)
    def pack(z):return [dict(constant=float(row[0])) if np.all(row==row[0]) else row.tolist() for row in z]
    objective=float(cost@point[:-1]);sol=dict(status='optimal' if abs(lower-objective)<=1e-5 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=abs(objective-bound)/max(1.,abs(objective)),bike_flows=dict(arc_order='lexicographic ordered pairs of distinct depot 0 and stations 1..n',scenario_order='demand_codes order',route_arcs=point[:A].tolist(),flows_by_arc=pack(point[f]),s_minus=pack(point[sm]),s_plus=pack(point[sp])),solver_metadata=md,optimality_certificate=dict(lower_bound=lower,method='Connecting distinct depot tours directly can only decrease travel cost for the supplied metric. Held-Karp dynamic programming gives the least cost of one tour visiting every station; each original unmet-demand penalty is nonnegative.'),maximum_truck_load=float(point[f].max()));sol['validation']=bicycle_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol,point
