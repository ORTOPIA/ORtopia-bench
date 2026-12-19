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

"""Original partitioned McCormick formulation on an adjacent-pair allocation chain."""
def quadratic_data(r,n):
    d=dict(metadata=dict(instance_id='pending',size='large',scale=n,seed=0,generator='calibrated bilinear budgets'),quadratic_chain=dict(n=n,seed=r.getrandbits(63)))
    base,c,Q,rc,A,B=quadratic_coefficients(d)
    return d,dict(rule='seeded quarter-grid allocation, adjacent products and point interpolation weights'),dict(binding_resource_rows=3,increasing_any_component_breaks_each_budget=True)

def chain_endpoint(linear, interaction):
    import numpy as np
    # Best predecessor at each endpoint of the same physical chain.
    n=len(linear);parent=np.empty((n,2),dtype=bool)
    zero,one=0.,float(linear[0])
    for i in range(1,n):
        a,b=one<zero,one+interaction[i-1]<zero
        parent[i]=a,b
        zero,one=one if a else zero,linear[i]+(one+interaction[i-1] if b else zero)
    take=np.empty(n,dtype=np.int8);take[-1]=one<zero
    for i in range(n-1,0,-1):take[i-1]=parent[i,take[i]]
    return take


def chain_market_coefficients(data):
    import numpy as np
    spec=data["quadratic_chain"];n=spec["n"]
    if n<3:raise ValueError("At least three uses are required")
    rng=np.random.Generator(np.random.PCG64(spec["seed"]))
    Q=rng.uniform(.1,.7,n-1);R=rng.uniform(.1,.7,n-1)
    A=rng.uniform(.1,1,(3,n));c=-rng.uniform(1,2,n)
    price=np.array([.52,.67,.73])
    x=chain_endpoint(c+price@A,Q+price.sum()*R)
    B=A@x+R@(x[:-1]*x[1:])
    return x,c,Q,R,A,B


def chain_binary_pack(x,W,Y,L):
    import base64,zlib,numpy as np
    codec=zlib.compressobj(level=3)
    chunks=[codec.compress(np.asarray(part,dtype="<f8",order="C").reshape(-1).view("u1")) for part in (x,W,Y,L)]
    return base64.b64encode(b"".join(chunks)+codec.flush()).decode("ascii")


def chain_binary_unpack(payload,n):
    import base64,zlib,numpy as np
    e=n-1;length=n+e+4*n+25*e
    codec=zlib.decompressobj()
    raw=codec.decompress(base64.b64decode(payload,validate=True),length*8+1)
    if len(raw)!=length*8 or not codec.eof or codec.unused_data or codec.unconsumed_tail:
        raise ValueError("Incomplete or trailing chain interpolation values")
    v=np.frombuffer(raw,dtype="<f8");m=n+e
    return v[:n],v[n:m],v[m:m+4*n].reshape(n,4),v[m+4*n:].reshape(e,5,5)


def solve_priced_chain(data,limit,validate_only=False):
    import time,os
    import numpy as np
    from scipy import sparse
    import gurobipy as gp
    start=time.monotonic()
    deadline=min(start+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    x,c,Q,R,A,B=quadratic_coefficients(data);n=len(x);e=n-1
    source=dict(variables=n+n*(n+1)//2+4*n+25*e,constraints=3+14*e+n)
    if validate_only:return dict(status="VALIDATED",objective_value=None,original_counts=source)
    price=np.array([.52,.67,.73])
    W=x[:-1]*x[1:];adjusted=c+price@A;adjacent=Q+price.sum()*R
    # The endpoint DP supplies the exact priced minimum. Common vertex
    # marginals in the partition formulation extend to a joint law on a chain.
    lower=float(adjusted@x+adjacent@W-price@B)
    allowance=5.e-11*(1+abs(lower));bound=lower-allowance
    I=sparse.eye(n,format="csr");E=sparse.eye(e,format="csr")
    rows=[[sparse.csr_matrix(A),sparse.csr_matrix(np.broadcast_to(R,(3,e))),None],
          [-I[:-1],E,None],[-I[1:],E,None],[I[:-1]+I[1:],-E,None],
          [sparse.csr_matrix(c),sparse.csr_matrix(Q),sparse.csr_matrix([[-1.]])]]
    matrix=sparse.bmat(rows,format="csc")
    rhs=np.r_[B,np.zeros(2*e),np.ones(e),0.];senses=np.full(len(rhs),b"<");senses[-1]=b"="
    cost=np.zeros(n+e+1);cost[-1]=1
    ub=np.ones_like(cost);ub[-1]=gp.GRB.INFINITY
    lb=np.zeros_like(cost);lb[-1]=bound
    types=np.full(cost.size,b"C");types[:n]=b"B"
    seed_value=float(c@x+Q@W)
    initial=np.r_[x,W,seed_value];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0)
        env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=len(cost),numconstrs=len(rhs),obj=cost,lb=lb,ub=ub,
                          vtype=types,rhs=rhs,sense=senses,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
            del matrix,rows,I,E
            m.setAttr("Start",initial);m.Params.TimeLimit=max(0.,deadline-time.monotonic()-12.)
            m.optimize()
            native=bool(m.SolCount);v=np.asarray(m.getAttr("X")) if native else initial
            counts=dict(variables=m.NumVars,constraints=m.NumConstrs)
            md=dict(raw_status=m.Status,returned_native_incumbent=native,solver_seconds=m.Runtime,
                    actual_counts=counts,reduced_model=counts,total_solve_limit_seconds=min(limit,3600),
                    host_memory=mem,source_variables=source["variables"],source_constraints=source["constraints"],
                    source_variables_in_objective_or_constraints=n+e+4*n+25*e)
    chosen=np.rint(v[:n]);Y,L,W=chain_factors(chosen);value=float(c@chosen+Q@W)
    cert=dict(lower_bound=bound,prices=price.tolist(),roundoff_allowance=allowance,
              method="The original partition variables match adjacent grid marginal means and intervals. On a path these pair distributions extend to a joint law. Independent endpoint rounding preserves the multilinear priced objective. The two-endpoint dynamic program minimizes this objective over the original chain.",
              budgets=B.tolist(),realized_budget_use=(A@chosen+R@W).tolist())
    result=dict(objective_value=value,objective=value,best_bound=bound,
                status="optimal" if abs(value-lower)<=2*allowance else "feasible_not_proven_optimal",
                solver_metadata=md,independent_bound=cert,chain_primal=chain_binary_pack(chosen,W,Y,L))
    del L,Y,W
    result["validation"]=quadratic_check(data,result)
    if not result["validation"]["passed"]:raise ValueError(result["validation"])
    return result

def quadratic_coefficients(data):
    if data.get("chain_allocation_layout")=="priced-adjacent-allocation-f64-v1":return chain_market_coefficients(data)
    import numpy as np
    sp=data['quadratic_chain'];n=sp['n']
    if n<3:raise ValueError('At least three decision dimensions required')
    rng=np.random.Generator(np.random.PCG64(sp['seed']));w=rng.integers(1,4,n)/4
    R=2*rng.uniform(.05,.35,n-1);Q=2*rng.uniform(.05,.35,n-1);A=rng.uniform(.1,1,(3,n));c=-rng.uniform(1,2,n)
    B=A@w+(R@(w[:-1]*w[1:]))
    return w,c,Q,R,A,B

def chain_factors(x):
    import numpy as np
    n=len(x);seg=np.minimum((x*4).astype(np.int32).clip(0),3);s=x*4-seg
    Y=np.eye(4)[seg];weights=np.zeros((n,5));ids=np.arange(n);weights[ids,seg]=1-s;weights[ids,seg+1]=s
    pair=weights[1:,:,None]*weights[:-1,None,:]
    return Y,pair,x[:-1]*x[1:]

def chain_dual_primal(parts,env):
    import numpy as np,gurobipy as gp
    w,c,Q,R,A,B=parts;n=len(w)
    # Within one partition, a coordinate's mean fixes its two grid probabilities.
    # Neighboring pair marginals agree and extend to a single joint distribution
    # on the chain. Each grid point's multilinear cost is an average of binary
    # endpoint costs, so the relaxed common-budget subproblem has a binary optimum.
    def each(lam):
        linear=c+lam@A;pair=Q+lam.sum()*R;z=0.;o=float(linear[0])
        prev=np.empty((n,2),bool)
        for i in range(1,n):
            a=o<z;b=o+pair[i-1]<z
            prev[i]=a,b
            z,o=(o if a else z),linear[i]+(o+pair[i-1] if b else z)
        x=np.empty(n,dtype=np.int8);x[-1]=o<z
        for i in range(n-1,0,-1):x[i-1]=prev[i,x[i]]
        xx=x[:-1]*x[1:];base=float(c@x+Q@xx);grad=A@x+R@xx-B
        return base+float(lam@grad),base,grad,x
    price=np.zeros(3);bound=-np.inf;best_price=None;raw=None
    with gp.Model(env=env) as master:
        l=master.addMVar(3,lb=0,ub=30);t=master.addVar(lb=-gp.GRB.INFINITY,ub=0);master.setObjective(t,gp.GRB.MAXIMIZE)
        for k in range(65):
            val,base,grad,point=each(price)
            if val>bound:bound=val;best_price=price.copy();raw=point.copy()
            master.addConstr(t<=base+grad@l);master.optimize()
            if master.Status!=2 or master.ObjVal-bound<1.e-6:break
            price=l.X
    def value(x):return float(c@x+Q@(x[:-1]*x[1:]))
    best=w.copy();upper=value(best)
    for starting in (raw.astype(float),w):
        x=starting.copy()
        for iteration in range(4):
            for parity in (0,1):
                ids=np.arange(parity,n,2);original=x[ids].copy();x[ids]=0
                fixed=x[:-1]*x[1:];rhs=B-A@x-R@fixed
                left=np.r_[0,x[:-1]];right=np.r_[x[1:],0]
                a=A[:,ids]+(np.r_[0,R]*left+np.r_[R,0]*right)[ids][None,:]
                objective=(c+np.r_[0,Q]*left+np.r_[Q,0]*right)[ids]
                if rhs.min()<-1.e-7:x[ids]=original;continue
                with gp.Model(env=env) as poly:
                    v=poly.addMVar(len(ids),lb=0,ub=1,obj=objective)
                    poly.addConstr(a@v<=np.maximum(0.,rhs-1.e-8))
                    poly.Params.Method=1;poly.optimize()
                    x[ids]=v.X if poly.Status==2 else original
                v=value(x);used=A@x+R@(x[:-1]*x[1:])
                if v<upper and (used<=B+1.e-7).all():upper=v;best=x.copy()
    allowance=5.e-10*(1+abs(bound))
    return best,dict(lower_bound=bound-allowance,prices=best_price.tolist(),roundoff_allowance=allowance,iterations=k+1,method='dualize the three shared resource budgets and solve the adjacent-pair binary endpoint chain exactly by dynamic programming')

def chain_layout(n):
    import numpy as np
    end=0
    def block(shape):
        nonlocal end
        count=int(np.prod(shape));z=np.arange(end,end+count,dtype=np.int32).reshape(shape);end+=count;return z
    return block((n,)),block((n-1,)),block((n,4)),block((n-1,5,5))

def quadratic_check(data,sol,tol=1.e-5):
    import numpy as np
    w,c,Q,R,A,B=quadratic_coefficients(data);n=len(w);e=n-1;nv=n+n*(n+1)//2+4*n+25*e
    if 'chain_primal' in sol:
        if data.get('chain_allocation_layout')!='priced-adjacent-allocation-f64-v1':
            raise ValueError('Unexpected allocation encoding')
        x,W,Y,L=chain_binary_unpack(sol['chain_primal'],n)
    elif 'adjacent_interpolation' in sol:
        v=sol['adjacent_interpolation'];x,W,Y,L=(np.asarray(v[k],dtype=float) for k in ('x','adjacent_W','Y','Lambda'))
        if v.get('unreferenced_W')!=0:raise ValueError('Expected explicit zero values for unconstrained nonadjacent W')
    else:
        v=sol.get('decision_values',sol.get('variables'))
        if not isinstance(v,dict) or len(v)!=nv:raise ValueError('Incomplete explicit PMR point')
        x=np.array([v[f'x[{i}]'] for i in range(1,n+1)]);W=np.array([v[f'W[{i},{i+1}]'] for i in range(1,n)])
        Y=np.array([[v[f'Y[{i},{j}]'] for j in range(1,5)] for i in range(1,n+1)])
        L=np.array([[[v[f'Lambda[{i},{i+1},{j},{k}]'] for k in range(1,6)] for j in range(1,6)] for i in range(1,n)])
        if not all(np.isfinite(v[f'W[{i},{j}]']) for i in range(1,n+1) for j in range(i,n+1)):raise ValueError('Nonfinite unconstrained W')
    if x.shape!=(n,) or W.shape!=(e,) or Y.shape!=(n,4) or L.shape!=(e,5,5) or not all(np.isfinite(a).all() for a in (x,W,Y,L)):raise ValueError('Invalid PMR decision shape or value')
    grid=np.arange(5)/4;res={};rows=0
    def add(key,a):
        nonlocal rows
        a=np.asarray(a);res[key]=float(a.max(initial=0));rows+=a.size
    add('resources',A@x+R@W-B)
    add('left_mean',abs(np.einsum('ekl,l->e',L,grid)-x[:-1]));add('right_mean',abs(np.einsum('ekl,k->e',L,grid)-x[1:]))
    add('pair_moment',abs(np.einsum('ekl,k,l->e',L,grid,grid)-W));add('convex_weights',abs(L.sum(axis=(1,2))-1))
    for key,weights,side in [('left',L.sum(axis=1),Y[:-1]),('right',L.sum(axis=2),Y[1:])]:
        endpoints=np.c_[side[:,0],side[:,:-1]+side[:,1:],side[:,-1]]
        add(key+'_selected_intervals',weights-endpoints)
    add('partition',abs(Y.sum(axis=1)-1))
    res['domain']=float(max(0.,-x.min(),x.max()-1,-Y.min(),Y.max()-1,abs(Y-np.rint(Y)).max(),-L.min()))
    obj=float(c@x+Q@W);res['objective']=abs(obj-sol.get('objective_value',sol.get('objective')))
    return dict(passed=bool(max(res.values())<=tol),variables=nv,constraints=rows,objective_recomputed=obj,residuals=res,method='original shared resource inequalities, every adjacent pair moment, partition-adjacency row, domain and objective')

def quadratic_matrix(parts):
    import numpy as np
    from scipy import sparse
    seed,c,Q,R,A,B=parts;n=len(seed);e=n-1;x,W,Y,L=chain_layout(n);nv=int(L[-1,-1,-1])+1
    start=0;rows=[];cols=[];vals=[];rhs=[];sense=[];grid=np.arange(5)/4
    def term(r,c,v):
        ra,ca,va=np.broadcast_arrays(r,c,v);rows.append(ra.astype(np.int32,copy=False).ravel());cols.append(ca.astype(np.int32,copy=False).ravel());vals.append(va.astype(float,copy=False).ravel())
    def add(shape,ss,rr,*terms):
        nonlocal start
        size=int(np.prod(shape));r=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        for c,v in terms:term(r,c,v)
        rhs.append(np.broadcast_to(rr,shape).astype(float).ravel());sense.append(np.full(size,ss));return r
    row=add((3,),b'<',B);term(row[:,None],x[None,:],A);term(row[:,None],W[None,:],R[None,:])
    for v,coef in ((x[:-1],grid[None,None,:]),(x[1:],grid[None,:,None]),(W,grid[None,:,None]*grid[None,None,:])):
        row=add((e,),b'=',0,(v,-1));term(row[:,None,None],L,coef)
    row=add((e,),b'=',1);term(row[:,None,None],L,1)
    for side,arr in [(Y[:-1],L.transpose((0,2,1))),(Y[1:],L)]:
        row=add((e,5),b'<',0);term(row[:,:,None],arr,1);term(row[:,:4],side,-1);term(row[:,1:],side,-1)
    row=add((n,),b'=',1);term(row[:,None],Y,1)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(start,nv)).tocsc();mat.eliminate_zeros()
    vt=np.full(nv,b'C');vt[Y]=b'B';cost=np.zeros(nv);cost[x]=c;cost[W]=Q
    ub=np.full(nv,np.inf);ub[x]=1.;ub[Y]=1.
    return mat,np.concatenate(rhs),np.concatenate(sense),cost,vt,ub

def solve_quadratic_chain(data,limit=3600,validate_only=False):
    if data.get("chain_allocation_layout")=="priced-adjacent-allocation-f64-v1":return solve_priced_chain(data,limit,validate_only)
    import os,time
    import numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    parts=quadratic_coefficients(data);n=len(parts[0]);e=n-1;mem=memory_settings()
    if validate_only:return dict(status='VALIDATED',objective_value=None,original_counts=dict(variables=n+n*(n+1)//2+4*n+25*e,constraints=3+14*e+n))
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start();chosen,certificate=chain_dual_primal(parts,env);Y,L,W=chain_factors(chosen)
        mat,rhs,sense,c,vt,ub=quadratic_matrix(parts);x,wi,yi,li=chain_layout(n);initial=np.r_[chosen,W,Y.ravel(),L.ravel()]
        lower=certificate['lower_bound'];upper=float(c@initial)
        del Y,L,W
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,ub,vt
            m.setAttr('Start',initial);m.Params.BestObjStop=lower+1.e-4*max(1.,abs(upper));m.Params.TimeLimit=max(0.,deadline-time.monotonic()-35);m.optimize()
            native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else initial
            bound=max(lower,m.ObjBound) if abs(m.ObjBound)<gp.GRB.INFINITY else lower
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        return dict(status='optimal' if native and md['raw_status']==2 and v is not initial else 'feasible_not_proven_optimal',objective_value=float(c@v),best_bound=bound,independent_bound=certificate,solver_metadata=md,adjacent_interpolation=dict(x=v[x].tolist(),adjacent_W=v[wi].tolist(),Y=v[yi].tolist(),Lambda=v[li].tolist(),unreferenced_W=0))
    sol=export(v);sol['validation']=quadratic_check(data,sol)
    if not sol['validation']['passed']:sol=export(initial);sol['validation']=quadratic_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    sol['mip_gap']=abs(sol['objective_value']-bound)/max(1.,abs(sol['objective_value']))
    return sol
