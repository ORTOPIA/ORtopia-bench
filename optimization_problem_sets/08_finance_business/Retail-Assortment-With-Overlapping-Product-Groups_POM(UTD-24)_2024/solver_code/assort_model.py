def memory_settings():
    """Record host capacity at model construction for the solve receipt."""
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
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9)

"""Original Assort-MILP for one retail assortment with shared shelf and choice probabilities."""
def assortment_arrays(data):
    import numpy as np
    n=data['dimensions']['m']; spec=data['assortment_population']
    N=data['dimensions']['N'];K=spec['breakpoints']
    if n<4 or N<2 or K<3:raise ValueError('Invalid assortment dimensions')
    rng=np.random.Generator(np.random.PCG64(spec['seed']))
    v=rng.uniform(.7,1.4,n)
    alpha=rng.uniform(.3,1.5,(n,N));alpha/=alpha.sum(axis=1,keepdims=True)
    utility=v[:,None]*alpha
    delta=utility.sum(axis=0)/K
    d=rng.uniform(.015,.065,(N,K))
    k=n//2;chosen=np.zeros(n,dtype=bool);chosen[rng.choice(n,k,replace=False)]=True
    shelf=rng.uniform(.8,1.3,n)
    a=rng.uniform(.4,2.5,(n,N));b=rng.uniform(-.14,.08,(n,N,K))
    return v,alpha,utility,delta,d,chosen,shelf,a,b

def assortment_data(n,r):
    data=dict(dimensions=dict(m=n,N=(2 if n<10 else 3)),assortment_population=dict(seed=r.getrandbits(63),breakpoints=3),time_limit_seconds=3600)
    *_,selected,shelf,a,b=assortment_arrays(data)
    data['shelf_capacity']=float(shelf[selected].sum())
    return data,dict(selection='seeded uniform fixed-cardinality subset',lift_rule='wx=w*x; wy=w*y; wz=w*z; ws=w*x*z'),dict(shelf_capacity=data['shelf_capacity'],shelf_use=data['shelf_capacity'],all_items_count_violation=n-selected.sum().item())

def assortment_layout(n,N,K):
    import numpy as np
    start=0
    def block(shape):
        nonlocal start
        size=int(np.prod(shape));indices=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        return indices
    return block((n,)),block((N,K)),int(block((1,))[0]),block((n,)),block((N,K)),block((N,K)),block((n,N,K))

def assortment_names(n,N,K):
    for i in range(n):yield f'x[{i}]'
    for j in range(N):
        for k in range(K):yield f'y[{j+1},{k+1}]'
    yield 'w'
    for i in range(n):yield f'wx[{i}]'
    for name in ('wy','wz'):
        for j in range(N):
            for k in range(K):yield f'{name}[{j+1},{k+1}]'
    for i in range(n):
        for j in range(N):
            for k in range(K):yield f'ws[{i+1},{j+1},{k+1}]'

def assortment_validation(data,solution,tol=1.e-5):
    import numpy as np
    v,alpha,utility,delta,d,chosen,shelf,a,b=assortment_arrays(data);n,N,K=b.shape
    layout=assortment_layout(n,N,K);total=layout[-1][-1,-1,-1].item()+1
    keys=solution['decision_values']
    if len(keys)!=total:raise ValueError('Missing or extra assortment decisions')
    vec=np.fromiter((keys[k] for k in assortment_names(n,N,K)),dtype=float,count=total)
    if not np.isfinite(vec).all():raise ValueError('Nonfinite assortment decisions')
    x,y,w,wx,wy,wz,ws=(vec[s] for s in layout)
    res={};rows=0
    def add(name,arr):
        nonlocal rows
        arr=np.asarray(arr);res[name]=float(arr.max(initial=0));rows+=arr.size
    add('cardinality_and_shelf',[x.sum()-n//2,shelf@x-data['shelf_capacity']])
    add('6a',abs(w+(d*wz).sum()-1))
    add('6b',np.abs(wx@utility-delta*wz.sum(axis=1)))
    add('7a',wy[:,1:]-wy[:,:-1]);add('7b',wy[:,:-1]-wz[:,:-1])
    add('8',wz[:,1:-1]-wy[:,:-2])
    for num,bit,lift in [('12',x,wx),('13',y,wy)]:
        add(num+'a',w-1+bit-lift);add(num+'b',lift-w);add(num+'c',lift-bit)
    add('15a',wz-w);add('9a',ws-wx[:,None,None]);add('9b',ws-wz)
    add('10',wx[:,None,None]+wz-w-ws);add('15b',ws-w)
    res['bounds']=float(max(0.,-vec.min(),vec.max()-1,1/(1+d.sum())-w))
    res['integer']=max(float(abs(x-np.rint(x)).max()),float(abs(y-np.rint(y)).max()))
    objective=float(a.sum(axis=1)@wx+np.einsum('ijk,ijk->',b,ws))
    res['objective']=abs(objective-float(solution['objective_value']))
    return dict(passed=bool(max(res.values())<=tol),variables=total,constraints=rows,residuals=res,objective_recomputed=objective,method='assort_milp_all_lift_breakpoint_and_capacity_rows')

def assortment_matrix(data,arrays):
    import numpy as np
    from scipy import sparse
    v,alpha,utility,delta,d,chosen,shelf,a,b=arrays;n,N,K=b.shape
    layout=assortment_layout(n,N,K);x,y,w,wx,wy,wz,ws=layout;nv=ws[-1,-1,-1].item()+1
    row_count=0;rows=[];cols=[];vals=[];rhs=[];sense=[]
    def term(r,c,v):
        ra,ca,va=np.broadcast_arrays(r,c,v);rows.append(ra.ravel().astype(np.int32,copy=False));cols.append(ca.ravel().astype(np.int32,copy=False));vals.append(va.ravel().astype(float,copy=False))
    def add(shape,ss,rr,*terms):
        nonlocal row_count
        size=int(np.prod(shape));r=np.arange(row_count,row_count+size,dtype=np.int32).reshape(shape);row_count+=size
        for c,v in terms:term(r,c,v)
        rhs.append(np.broadcast_to(rr,shape).astype(float).ravel());sense.append(np.full(size,ss))
        return r
    r=add((2,),b'<',[n//2,data['shelf_capacity']]);term(r[0],x,1);term(r[1],x,shelf)
    r=add((1,),b'=',1,(w,1));term(r[0],wz,d)
    r=add((N,),b'=',0);term(r[None,:],wx[:,None],utility);term(r[:,None],wz,-delta[:,None])
    add((N,K-1),b'<',0,(wy[:,1:],1),(wy[:,:-1],-1))
    add((N,K-1),b'<',0,(wy[:,:-1],1),(wz[:,:-1],-1))
    add((N,K-2),b'<',0,(wz[:,1:-1],1),(wy[:,:-2],-1))
    for bit,lift in ((x,wx),(y,wy)):
        add(bit.shape,b'<',1,(w,1),(bit,1),(lift,-1));add(bit.shape,b'<',0,(lift,1),(w,-1));add(bit.shape,b'<',0,(lift,1),(bit,-1))
    add((N,K),b'<',0,(wz,1),(w,-1))
    add(ws.shape,b'<',0,(ws,1),(wx[:,None,None],-1))
    add(ws.shape,b'<',0,(ws,1),(wz,-1))
    add(ws.shape,b'<',0,(wx[:,None,None],1),(wz,1),(w,-1),(ws,-1))
    add(ws.shape,b'<',0,(ws,1),(w,-1))
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(row_count,nv)).tocsc()
    c=np.zeros(nv);c[wx]=a.sum(axis=1);c[ws]=b
    vt=np.full(nv,b'C');vt[x]=b'B';vt[y]=b'B';lb=np.zeros(nv);lb[w]=1/(1+d.sum())
    # The original fixed-cardinality witness pays exactly its calibrated shelf capacity.
    # An alternative feasible greedy selection improves the incumbent on large populations.
    profit=a.sum(axis=1)+np.minimum(b,0).sum(axis=(1,2))/3
    def lift(selected):
        z=np.clip(np.sum(utility[selected],axis=0)[:,None]/delta[:,None]-np.arange(K),0,1)
        yy=(z>=1).astype(float);ww=1/(1+(d*z).sum());vec=np.zeros(nv)
        vec[x]=selected;vec[y]=yy;vec[w]=ww;vec[wx]=ww*selected;vec[wy]=ww*yy;vec[wz]=ww*z;vec[ws]=selected[:,None,None]*ww*z
        return vec
    initial=lift(chosen)
    order=np.argsort(-(profit/shelf));sel=np.zeros(n,dtype=bool);used=0.;number=0
    for i in order:
        if number>=n//2:break
        if used+shelf[i]<=data['shelf_capacity']:
            used+=shelf[i];sel[i]=True;number+=1
    other=lift(sel)
    if c@other>c@initial:initial=other
    # Positive product payoffs cap revenue for each included item since 0<=ws<=wx<=x.
    item_bounds=a.sum(axis=1)+np.maximum(b,0).sum(axis=(1,2))
    bound=np.sort(item_bounds)[-(n//2):].sum().item()
    return mat,np.concatenate(rhs),np.concatenate(sense),c,vt,lb,initial,bound

def solve_assortment(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    begin=time.monotonic();deadline=min(begin+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    arrays=assortment_arrays(data);n,N,K=arrays[-1].shape
    mat,rhs,sense,c,vt,lb,initial,bound=assortment_matrix(data,arrays);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=np.ones(len(c)),modelsense=-1,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat
            model.setAttr('Start',model.getVars(),initial);model.Params.TimeLimit=max(0.,deadline-time.monotonic()-35);model.optimize()
            native=bool(model.SolCount);vec=np.asarray(model.getAttr('X')) if native else initial
            nb=model.ObjBound if abs(model.ObjBound)<gp.GRB.INFINITY else None
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,returned_native_incumbent=native,runtime_seconds=model.Runtime,host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,native_bound=nb)
    names=list(assortment_names(n,N,K));layout=assortment_layout(n,N,K);x,y,w=layout[:3]
    def export(vec):
        return dict(status='optimal' if native and meta['raw_status']==2 and vec is not initial else 'feasible_not_proven_optimal',objective_value=float(c@vec),best_bound=min(nb,bound) if nb is not None else bound,independent_bound=bound,
                    decision_values=dict(zip(names,vec.tolist())),selected_items=(np.flatnonzero(vec[x]>.5)+1).tolist(),selected_breakpoints={str(j+1):(np.flatnonzero(vec[y[j]]>.5)+1).tolist() for j in range(N)},w=float(vec[w]),model_variant='Assort-MILP',solver_metadata=meta)
    solution=export(vec);solution['validation']=assortment_validation(data,solution)
    if not solution['validation']['passed']:
        solution=export(initial);solution['validation']=assortment_validation(data,solution)
    if not solution['validation']['passed']:raise ValueError(solution['validation'])
    solution['mip_gap']=abs(solution['best_bound']-solution['objective_value'])/max(1e-12,abs(solution['objective_value']))
    solution['solve_time_seconds']=time.monotonic()-begin
    return solution
