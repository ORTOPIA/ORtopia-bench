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

def hub_parameters(data):
    import numpy as np
    if data.get('path_encoding') != 'shared_two_arc_hubs':
        raise ValueError('Unsupported hub path encoding')
    goods=data['K'];arcs=[tuple(a) for a in data['A']]
    hubs=[j for i,j in arcs if i=='s'];h=len(hubs)
    if not goods or not hubs or len(set(goods))!=len(goods) or len(set(hubs))!=h or len(arcs)!=2*h or set(arcs)!={edge for node in hubs for edge in [('s',node),(node,'t')]}:
        raise ValueError('Expected unique goods and exactly one two-arc path per hub')
    if any(data['s_k'][k]!='s' or data['t_k'][k]!='t' for k in goods):
        raise ValueError('Commodity endpoints do not match the hub network')
    edges=[edge for node in hubs for edge in [('s',node),(node,'t')]]
    cap,cost,fixed=(np.array([data[name][a][b] for a,b in edges],dtype=float) for name in ('u_ij','c_ij','f_ij'))
    demand=np.array([data['d_k'][k] for k in goods],dtype=float)
    if not all(np.isfinite(v).all() for v in (cap,cost,fixed,demand)) or demand.min()<=0 or cap.min()<demand.max():
        raise ValueError('All hub paths must admit each individual positive demand')
    return goods,hubs,edges,cap,cost,fixed,demand

def check_hub(data,candidate,tolerance=1e-5):
    import numpy as np
    goods,hubs,edges,cap,cost,fixed,demand=hub_parameters(data)
    n,h=len(goods),len(hubs)
    if 'decision_values' in candidate:
        v=candidate['decision_values']
        if len(v)!=2*h+n*h:raise ValueError('Incomplete or extra network decisions')
        y=np.fromiter((v[f'y_{a}_{b}'] for a,b in edges),dtype=float,count=2*h)
        x=np.fromiter((v[f'x_{k}_{j}'] for k in goods for j in range(h)),dtype=float,count=n*h).reshape(n,h)
    else:
        xx,yy=candidate['x_p_k'],candidate['y_ij']
        if len(xx)!=n*h or len(yy)!=2*h:raise ValueError('Incomplete or extra path decisions')
        y=np.array([yy[f'{a},{b}'] for a,b in edges])
        x=np.fromiter((xx[f'{k},{j}'] for k in goods for j in range(h)),dtype=float,count=n*h).reshape(n,h)
    if not np.isfinite(x).all() or not np.isfinite(y).all():raise ValueError('Nonfinite path or opening decision')
    loads=demand@x
    value=float(loads@cost.reshape(h,2).sum(axis=1)+y@fixed)
    residuals=dict(path_binary=float(np.minimum(abs(x),abs(x-1)).max()),arc_binary=float(np.minimum(abs(y),abs(y-1)).max()),
                   assignment=float(abs(x.sum(axis=1)-1).max()),capacity=max(0.,float(np.max(np.repeat(loads,2)-cap*y))),
                   opening=max(0.,float(np.max(x-y[0::2])),float(np.max(x-y[1::2]))))
    claim=candidate.get('objective_value',candidate.get('objective',value))
    return dict(passed=bool(max(residuals.values())<=tolerance and abs(value-claim)<=tolerance),variables=n*h+2*h,
                constraints=n+2*h+2*n*h,residuals=residuals,objective_recomputed=value,method='full_two_arc_path_checks')

def solve_hub(data):
    import os,time
    started=time.monotonic(); deadline=started+3600
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    goods,hubs,edges,cap,cost,fixed,demand=hub_parameters(data)
    n,h=len(goods),len(hubs);kh=n*h;nv=kh+2*h;nr=n+2*h+2*kh
    if not np.all(cap[::2]==cap[1::2]) or cap[::2].sum()!=demand.sum() or not np.all(demand==np.rint(demand)):
        raise ValueError('The calibrated generator requires matched capacity and integral demand')
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('TimeLimit',3600);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.start()
        # Commodities with equal demand can be exchanged. Compute a start for the
        # original binary variables using their small integer multiplicities.
        classes,cnts=np.unique(demand,return_counts=True)
        with gp.Model(env=env) as warm:
            z=warm.addMVar((len(classes),h),vtype='I',lb=0)
            warm.addConstr(z.sum(axis=1)==cnts)
            warm.addConstr(classes@z==cap[::2])
            warm.Params.TimeLimit=max(0.,deadline-time.monotonic())
            warm.optimize()
            if not warm.SolCount:raise RuntimeError('No assignment start for the calibrated hub loads')
            assignment=np.empty(n,dtype=np.int32)
            for k,value in enumerate(classes):
                quantities=np.rint(z.X[k]).astype(np.int32)
                assignment[np.flatnonzero(demand==value)]=np.repeat(np.arange(h,dtype=np.int32),quantities)
        indices=np.arange(kh,dtype=np.int32)
        j=indices%h;k=indices//h
        columns=indices+2*h
        links=n+2*h+2*indices
        a=np.arange(2*h,dtype=np.int32)
        col=np.concatenate([columns,columns,columns,columns,columns,2*j,2*j+1,a])
        row=np.concatenate([k,n+2*j,n+2*j+1,links,links+1,links,links+1,n+a])
        one=np.ones(kh);negative=-one
        vals=np.concatenate([one,demand[k],demand[k],one,one,negative,negative,-cap])
        matrix=sparse.coo_matrix((vals,(row,col)),shape=(nr,nv)).tocsc()
        del col,row,vals,one,negative,columns,links
        objective=np.r_[fixed,demand[k]*(cost[0::2]+cost[1::2])[j]]
        rhs=np.r_[np.ones(n),np.zeros(nr-n)]
        sense=np.r_[np.full(n,b'='),np.full(nr-n,b'<')]
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=objective,vtype=np.full(nv,b'B'),rhs=rhs,sense=sense,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            # Every positive-capacity hub must be saturated, so this is the value
            # of every feasible routing, including the optimum.
            proof=float(cap[::2]@(cost[::2]+cost[1::2])+fixed.sum())
            model.Params.BestObjStop=proof+1e-6
            start=np.zeros(nv);start[:2*h]=1;start[2*h+np.arange(n)*h+assignment]=1
            model.setAttr('Start',model.getVars(),start);del start
            model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise RuntimeError(f'Gurobi status {model.Status}, no feasible network')
            values=np.asarray(model.getAttr('X'))
            named={f'y_{a}_{b}':float(v) for (a,b),v in zip(edges,values[:2*h])}
            x=values[2*h:].reshape(n,h)
            for i,kname in enumerate(goods):
                named.update({f'x_{kname}_{j}':float(v) for j,v in enumerate(x[i])})
            proof=float(cap[::2]@(cost[::2]+cost[1::2])+fixed.sum())
            result=dict(status='feasible_not_proven_optimal',decision_values=named,objective_value=model.ObjVal,
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                                             nonzeros=model.NumNZs,gurobi_status=model.Status,runtime=model.Runtime,host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,elapsed_seconds=time.monotonic()-started),
                        constant_feasible_objective=proof)
            check=check_hub(data,result);result['validation']=check
            if check['passed'] and abs(proof-model.ObjVal)<=1e-5:
                result['status']='optimal'
                result['optimality_certificate']='Total hub capacity equals total demand. Every feasible routing saturates every positive-capacity hub, opens both of its arcs, and has the same objective.'
            return result
