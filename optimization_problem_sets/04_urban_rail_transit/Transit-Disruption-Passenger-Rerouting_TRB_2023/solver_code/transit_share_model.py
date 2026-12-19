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

"""Sparse robust transit route-share model with the original shared demand uncertainty ball."""
def transit_shares(count,rng):
    return dict(**({'route_share_layout':'route-and-dual-f64-v1'} if count>=111112 else {}),encoding='diagonal_shared_demand_ball',od_pairs=count,periods=['morning','noon','evening'],modes=['rail','bus','transfer'],seed=rng.getrandbits(63),rho=.9,Gamma=1.09,demand_factors=[.94,1.06],total_factors=[.955,1.045]),dict(equal_modal_shares=1/3),dict(od_pairs=count,routes_per_od=3)

def share_parameters(data):
    import numpy as np
    h=len(data['periods']);k=data['od_pairs'];n=h*k;rng=np.random.Generator(np.random.PCG64(data['seed']))
    if data['modes']!=['rail','bus','transfer'] or k<1 or h!=3:raise ValueError('Unexpected transportation demand axes')
    diagonal=rng.uniform(1.,3.,n);demand=rng.uniform(12.,60.,n);slopes=rng.uniform(.9,3.6,(n,3))
    return diagonal,demand,slopes

def share_indices(n):
    import numpy as np
    return np.arange(3*n,dtype=np.int32).reshape(n,3),np.arange(3*n,5*n,dtype=np.int32).reshape(2,n),np.arange(5*n,5*n+6,dtype=np.int32).reshape(2,3),5*n+6,np.arange(5*n+7,11*n+7,dtype=np.int32).reshape(6,n),11*n+7

def share_names(n):
    for i in range(3*n):yield f'p[{i}]'
    for name,size in [('u1',n),('u2',n),('v1',3),('v2',3)]:
        for i in range(size):yield f'{name}[{i}]'
    yield 'u3'
    for b in range(6):
        for i in range(n):yield f'y[{b},{i}]'
    yield 'norm_y1'

def share_costs(data,demand,slopes):
    import numpy as np
    n=len(demand);p,u,v,s,y,zz=share_indices(n);cost=np.zeros(zz+1)
    low,high=data['demand_factors'];tl,th=data['total_factors'];group=demand.reshape(3,-1).sum(axis=1)
    cost[p]=demand[:,None]*slopes;cost[u[0]]=(high-1)*demand;cost[u[1]]=(1-low)*demand
    cost[v[0]]=(th-1)*group;cost[v[1]]=(1-tl)*group;cost[s]=(data['Gamma']-1)*demand.sum();cost[zz]=data['rho']
    return cost

def supporter(data,diagonal,demand,slopes):
    import numpy as np
    n=len(diagonal);p,u,v,s,y,zz=share_indices(n);x=np.zeros(zz+1);rows=np.arange(n);best=slopes.argmin(axis=1);x[p[rows,best]]=1
    x[y[0]]=diagonal*slopes[rows,best];x[zz]=np.linalg.norm(x[y[0]]);z=x[y[0]]/x[zz];price=data['rho']*diagonal*z
    c=share_costs(data,demand,slopes);grp=price.reshape(3,-1).sum(axis=1)
    margin=min(float(np.min(c[u[0]]-price)),float(np.min(c[u[1]]+price)),float(np.min(c[v[0]]-grp)),float(np.min(c[v[1]]+grp)),float(c[s]-price.sum()))
    # z is a unit supporting direction. After eliminating the six equalities,
    # all five nonnegative dual blocks have the reduced costs computed here.
    # Within each route simplex, the cheapest slope also minimizes (d+price)*slope.
    return x,z,margin,float(c@x)

def encode_route_shares(vector):
    import base64
    import zlib
    import numpy as np
    return base64.b64encode(zlib.compress(np.asarray(vector,dtype='<f8').tobytes(),6)).decode('ascii')


def decode_route_shares(text,count):
    import base64
    import zlib
    import numpy as np
    if type(text)!=str:
        raise ValueError('Packed original route and dual coordinates must be a string')
    payload=base64.b64decode(text,validate=True)
    decomp=zlib.decompressobj()
    try:raw=decomp.decompress(payload,8*count+1)
    except zlib.error as exc:raise ValueError('Invalid compressed route coordinates') from exc
    if len(raw)!=8*count or not decomp.eof or decomp.unused_data or decomp.unconsumed_tail:
        raise ValueError('Incorrect size or trailing packed route coordinates')
    out=np.frombuffer(raw,dtype='<f8')
    if not np.isfinite(out).all():raise ValueError('Nonfinite route or dual coordinate')
    return out


def check_shares(data,candidate,tol=1e-5):
    import numpy as np
    diag,d,slopes=share_parameters(data);n=len(d);p,u,v,s,y,zz=share_indices(n)
    if data.get('route_share_layout')=='route-and-dual-f64-v1' and 'route_share_primal' in candidate:
        try:x=decode_route_shares(candidate['route_share_primal'],zz+1)
        except (ValueError,TypeError,ArithmeticError) as exc:
            return dict(passed=False,method='original_route_share_robust_counterpart',error=str(exc))
    else:
        names=candidate['decision_values']
        if len(names)!=zz+1:raise ValueError('Incomplete route shares or uncertainty duals')
        x=np.fromiter((names[k] for k in share_names(n)),dtype=float,count=zz+1)
    if not np.isfinite(x).all():raise ValueError('Nonfinite transit decision')
    share=x[p];du=x[u];dv=x[v];v1=np.repeat(dv[0],n//3);v2=np.repeat(dv[1],n//3);yval=x[y];w=x[s];nz=x[zz]
    maxabs=lambda o:float(np.max(abs(o),initial=0))
    residual=dict(nonnegative=max(0.,float(-min(share.min(),du.min(),dv.min(),w,nz))),share_bound=float(np.max(share-1,initial=0)),simplex=maxabs(share.sum(axis=1)-1),
       demand_upper=maxabs(yval[1]-diag*du[0]),demand_lower=maxabs(yval[2]+diag*du[1]),total_upper=maxabs(yval[3]-diag*v1),total_lower=maxabs(yval[4]+diag*v2),joint=maxabs(yval[5]-diag*w),balance=maxabs(yval.sum(axis=0)-diag*(slopes*share).sum(axis=1)),norm=float(abs(np.linalg.norm(yval[0])-nz)))
    objective=float(share_costs(data,d,slopes)@x);residual['objective']=abs(objective-float(candidate.get('objective',candidate.get('objective_value',objective))))
    return dict(passed=bool(max(residual.values())<=tol),variables=zz+1,constraints=7*n+1,residuals=residual,objective_recomputed=objective,method='original_route_share_robust_counterpart')

def solve_shares(data):
    import numpy as np,gurobipy as gp,os,time
    from scipy import sparse
    started=time.monotonic();deadline=min(started+3600,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    diag,d,slopes=share_parameters(data);n=len(d);p,u,v,s,y,zz=share_indices(n);nr=7*n;nv=zz+1;rr=[];cc=[];vv=[]
    def add(r,c,z):
        r,c,z=np.broadcast_arrays(r,c,z);rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(z.astype(float,copy=False).ravel())
    bars=np.arange(n,dtype=np.int32);g=bars//(n//3);eq=bars[None,:]+n*np.arange(7,dtype=np.int32)[:,None]
    add(eq[:5],y[1:],1.)
    for row,col,val in [(0,u[0],-diag),(1,u[1],diag),(2,v[0,g],-diag),(3,v[1,g],diag),(4,s,-diag)]:add(eq[row],col,val)
    add(eq[5],y,1.);add(eq[5,:,None],p,-diag[:,None]*slopes);add(eq[6,:,None],p,1.)
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc();del rr,cc,vv
    lower=np.zeros(nv);lower[y]=-gp.GRB.INFINITY;upper=np.full(nv,gp.GRB.INFINITY);upper[p]=1
    start,z,margin,lower_bound=supporter(data,diag,d,slopes);cost=share_costs(data,d,slopes);rhs=np.r_[np.zeros(6*n),np.ones(n)];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=cost,lb=lower,ub=upper,sense=np.full(nr,b'='),rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix;vars_=model.getVars();yvars=vars_[y[0,0]:y[0,-1]+1]
            model.addGenConstrNorm(vars_[zz],yvars,2.0,name='norm_definition')
            model.addConstr(vars_[zz]>=gp.LinExpr(z.tolist(),yvars),name='norm_support')
            model.setAttr('Start',vars_,start);model.update()
            if margin>=0:model.Params.BestObjStop=lower_bound+1e-7
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            native=bool(model.SolCount)
            x=np.asarray(model.getAttr('X')) if native else start
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs),linear_rows=model.NumConstrs,general_rows=model.NumGenConstrs,nonzeros=model.NumNZs,returned_native_incumbent=native,host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
    if data.get('route_share_layout')=='route-and-dual-f64-v1':
        obj=float(cost@x)
        result=dict(status='optimal' if (native and meta['raw_status']==2) or (margin>=0 and abs(obj-lower_bound)<=1e-7) else 'feasible_not_proven_optimal',
            route_share_primal=encode_route_shares(x),objective=obj,solver_metadata=meta,support_reduced_cost_min=margin,best_bound=lower_bound if margin>=0 else None)
        result['validation']=check_shares(data,result)
        if not result['validation']['passed']:raise ValueError(result['validation'])
        return result
    obj=float(cost@x);named={key:float(val) for key,val in zip(share_names(n),x)};plan={f'{h},od{od},{name}':float(x[p[j*data["od_pairs"]+od,m]]) for j,h in enumerate(data['periods']) for od in range(data['od_pairs']) for m,name in enumerate(data['modes'])}
    result=dict(status='optimal' if (native and meta['raw_status']==2) or (margin>=0 and abs(obj-lower_bound)<=1e-7) else 'feasible_not_proven_optimal',decision_values=named,objective_value=obj,path_proportions=plan,solver_metadata=meta,support_reduced_cost_min=margin,best_bound=lower_bound if margin>=0 else None)
    result['validation']=check_shares(data,result)
    if result['status']=='optimal' and margin>=0 and abs(obj-lower_bound)<=1e-7:result['optimality_certificate']='A unit support direction for the joint uncertainty ball yields nonnegative reduced costs for every nonnegative uncertainty dual and a minimum route coefficient attained in every OD-period simplex.'
    return result
