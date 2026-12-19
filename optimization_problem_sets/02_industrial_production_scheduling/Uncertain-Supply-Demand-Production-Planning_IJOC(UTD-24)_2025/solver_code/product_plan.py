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

"""Single stochastic production MILP with two shared factories, modes and demand states."""
def product_arrays(data):
    import numpy as np
    spec=data['production_population'];n=spec['count'];rng=np.random.Generator(np.random.PCG64(spec['seed']))
    if data['F']!=['f0','f1'] or spec['modes']!=['low','high'] or spec['scenarios']!=['s0','s1'] or n<2:raise ValueError('Unexpected production recipe')
    plant=rng.integers(2,5,(n,2))
    yields=rng.uniform(.75,1.2,(n,2,2,2));out=np.einsum('pfds,pf->pds',yields,plant)
    demand=np.round(out*rng.uniform(.8,1.1,(n,2,2)),4);cost=rng.uniform(1.,4.,(n,2))
    overflow=7*yields.sum(axis=1)
    return plant,yields,demand,cost,overflow

def priced_product_decisions(parts, prices):
    import numpy as np
    n=len(parts[0]);rates=np.empty((n,2));mode=np.empty(n,dtype=np.int32);support=0.
    for left in range(0,n,8192):
        section=slice(left,min(left+8192,n))
        vertices,profits=product_vertices(tuple(rows[section] for rows in parts))
        reduced=profits-np.einsum("pvf,f->pv",vertices,prices)
        ids=np.argmax(reduced,axis=1);p=np.arange(len(ids))
        rates[section]=vertices[p,ids];mode[section]=(ids>=vertices.shape[1]//2)
        support+=float(reduced[p,ids].sum())
    return rates,mode,support


def make_priced_products(rng,n):
    import numpy as np
    if n<2:raise ValueError("At least two products are required")
    d=dict(F=["f0","f1"],production_population=dict(count=n,seed=rng.getrandbits(63),modes=["low","high"],scenarios=["s0","s1"]),
           product_primal_layout="two-factory-product-primal-f64-v1",time_limit_seconds=3600)
    prices=np.array([rng.uniform(3.0,5.0),rng.uniform(3.0,5.0)])
    d["starting_factory_prices"]=prices.tolist()
    rates,_,_=priced_product_decisions(product_arrays(d),prices)
    capacity=rates.sum(axis=0)
    if np.any(capacity<3):raise ValueError("Both factories need positive capacity")
    d["B_f"]=dict(zip(d["F"],capacity.tolist()))
    return d,dict(factory_load=capacity.tolist()),dict(witness_feasible=True,perturbation_rejected=bool(rates.sum(axis=0)[0]>capacity[0]-1))


def local_product_basis(rates,sales,yields,demand,lo,hi):
    import numpy as np
    tol=1.e-8
    output=np.einsum("pf,pfs->ps",rates,yields)
    slack=output-sales
    forced=np.column_stack(((rates>lo[:,None]+tol)&(rates<hi[:,None]-tol),
                            (sales>tol)&(sales<demand-tol),slack>tol))
    chosen=forced.copy();count=chosen.sum(axis=1)
    if np.any(count>2):return None
    n=len(rates)
    columns=np.zeros((n,6,2));columns[:,:2]=-yields
    columns[:,2,0]=columns[:,4,0]=columns[:,3,1]=columns[:,5,1]=1.
    for ix in (4,5,2,3,0,1):
        current=(columns*chosen[:,:,None]).sum(axis=1);candidate=columns[:,ix]
        different=np.abs(current[:,0]*candidate[:,1]-current[:,1]*candidate[:,0])>1.e-10
        add=(~chosen[:,ix])&((count==0)|((count==1)&different))
        chosen[add,ix]=True;count[add]+=1
    if np.any(count!=2):return None
    var=np.where(np.column_stack((rates>=hi[:,None]-tol,sales>=demand-tol)),-2,-1)
    var[chosen[:,:4]]=0
    return var.ravel().astype(np.int32),np.r_[np.zeros(2,dtype=np.int32),np.where(chosen[:,4:],0,-1).ravel()].astype(np.int32)


def encode_product_result(parts,rates,mode):
    import base64,zlib
    import numpy as np
    _,yields,demand,cost,_=parts;n=len(rates)
    flags=np.eye(2)[mode];output=np.einsum("pf,pfds->pds",rates,yields)
    sales=np.minimum(output,demand);over=output-sales
    vec=np.empty((n,28),dtype="<f8")
    vec[:,:2]=rates;vec[:,2:6]=np.broadcast_to(flags[:,None,:],(n,2,2)).reshape(n,4);vec[:,6:8]=flags
    for k,block in enumerate((output,sales,over,sales*flags[:,:,None],over*flags[:,:,None])):
        vec[:,8+4*k:12+4*k]=block.reshape(n,4)
    value=float(-(cost*rates).sum()+5*vec[:,20:24].sum()+1.5*vec[:,24:28].sum())
    return base64.b64encode(zlib.compress(vec,4)).decode("ascii"),value


def solve_priced_products(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    start=time.monotonic();deadline=min(start+3600,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    parts=product_arrays(data);n=len(parts[0]);prices=np.asarray(data["starting_factory_prices"])
    if prices.shape!=(2,) or np.any(prices<0):raise ValueError("Expected two nonnegative starting prices")
    rates,mode,support=priced_product_decisions(parts,prices)
    cap=np.array([data["B_f"][f] for f in data["F"]])
    upper=float(support+cap@prices);p=np.arange(n)
    selected=parts[1][p,:,mode,:];demand=parts[2][p,mode,:];cost=parts[3]
    lo=np.where(mode,2.,0.);hi=np.where(mode,7.,3.)
    # Recover production and sales using the original two capacity rows and
    # both realized demand limits for the priced mode. Pricing tested both modes.
    columns=np.arange(4*n,dtype=np.int32).reshape(n,4)
    row_cols=np.broadcast_to(columns[:,None,:2],(n,2,2))
    ix=np.r_[columns[:,0],columns[:,1],np.concatenate((row_cols,columns[:,2:,None]),axis=2).ravel()]
    coeff=np.r_[np.ones(2*n),np.concatenate((-selected.transpose(0,2,1),np.ones((n,2,1))),axis=2).ravel()]
    ptr=np.r_[np.int32(0),np.int32(n),2*n+3*np.arange(2*n+1,dtype=np.int32)]
    mat=sparse.csr_matrix((coeff,ix,ptr),shape=(2*n+2,4*n)).tocsc()
    del coeff,ix,ptr,row_cols
    obj=np.column_stack((1.5*selected.sum(axis=2)-cost,np.full((n,2),3.5))).ravel()
    lb=np.column_stack((lo,lo,np.zeros((n,2)))).ravel()
    ub=np.column_stack((hi,hi,demand)).ravel()
    sales=np.minimum(np.einsum("pf,pfs->ps",rates,selected),demand)
    basis=local_product_basis(rates,sales,selected,demand,lo,hi)
    guard=2.e-10*max(1.,abs(upper))+1.e-7
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=4*n,numconstrs=2*n+2,obj=obj,modelsense=-1,lb=lb,ub=ub,
            sense=np.full(2*n+2,b"<"),rhs=np.r_[cap,np.zeros(2*n)],constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat
            if basis:
                m.setAttr("VBasis",m.getVars(),basis[0]);m.setAttr("CBasis",m.getConstrs(),basis[1])
                m.Params.LPWarmStart=1
            m.Params.Method=0;m.Params.TimeLimit=max(.001,deadline-time.monotonic()-40)
            m.optimize()
            native_obj=None
            if m.SolCount:
                trial=np.asarray(m.getAttr("X")).reshape(n,4)[:,:2]
                native_obj=float(m.ObjVal)
                if np.max(trial.sum(axis=0)-cap)<=1e-5 and abs(native_obj-upper)<=guard:
                    rates=trial
            metadata=dict(reduced_model=dict(variables=m.NumVars,constraints=m.NumConstrs),
                source_variables=28*n,source_constraints=45*n+2,native_status=int(m.Status),
                native_objective=native_obj,solver_seconds=m.Runtime)
    packed,val=encode_product_result(parts,rates,mode)
    answer=dict(status="optimal" if abs(upper-val)<=guard else "feasible_not_proven_optimal",
        objective=val,objective_value=val,product_primal=packed,solver_metadata=metadata,
        best_bound=upper+guard,pricing_bound=upper,numerical_allowance=guard,solve_time_seconds=time.monotonic()-start)
    checked=product_residuals(data,answer)
    if not checked["passed"]:raise ArithmeticError(checked)
    metadata["source_constraints"]=checked["constraints"]
    answer["validation"]=checked
    return answer

def make_products(r,n):
    import numpy as np
    data={'F':['f0','f1'],'production_population':dict(count=n,seed=r.getrandbits(63),modes=['low','high'],scenarios=['s0','s1'])}
    plant,yields,demand,cost,overflow=product_arrays(data)
    cap=plant.sum(axis=0).tolist();data['B_f']=dict(zip(data['F'],cap));data['time_limit_seconds']=3600
    selected_high=plant.max(axis=1)>3
    valid=np.all((plant>=np.where(selected_high,2,0)[:,None])&(plant<=np.where(selected_high,7,3)[:,None]))
    return data,dict(rule='PCG64 integer planned quantities are drawn before calibrating capacities and demands.'),dict(witness_feasible=bool(valid),perturbation_rejected=bool(plant[:,0].sum()>cap[0]-1),factory_load=cap)

def product_layout(n):
    import numpy as np
    indices=np.arange(n*28,dtype=np.int32).reshape(n,28)
    return (indices[:,:2],indices[:,2:6].reshape(n,2,2),indices[:,6:8],
            *(indices[:,8+4*k:12+4*k].reshape(n,2,2) for k in range(5)))

def product_names(n):
    import itertools
    ff=['f0','f1'];modes=['low','high'];ss=['s0','s1']
    for p in range(n):
        prefix=f'p{p}'
        for f in ff:yield f'x_{prefix}_{f}'
        for f,d in itertools.product(ff,modes):yield f'y_{prefix}_{f}_{d}'
        for d in modes:yield f'delta_{prefix}_{d}'
        for key in ('z','w','o','mu','rho'):
            for d,s in itertools.product(modes,ss):yield f'{key}_{prefix}_{d}_{s}'

def product_residuals(data,candidate,tol=1e-5):
    import numpy as np
    plant,Y,D,C,N=product_arrays(data);n=len(plant)
    if "product_primal" in candidate:
        import base64,zlib
        if data.get("product_primal_layout")!="two-factory-product-primal-f64-v1":raise ValueError("Unexpected product encoding")
        packed=base64.b64decode(candidate["product_primal"],validate=True)
        decoder=zlib.decompressobj();raw=decoder.decompress(packed,28*n*8+1)
        if len(raw)!=28*n*8 or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:raise ValueError("Incomplete or trailing production values")
        vec=np.frombuffer(raw,dtype="<f8")
    else:
        keys=candidate["decision_values"]
        if len(keys)!=28*n:raise ValueError("Missing or extra production variables")
        vec=np.fromiter((keys[k] for k in product_names(n)),count=28*n,dtype=float)
    if not np.isfinite(vec).all():raise ValueError('Nonfinite production plan')
    x,y,delta,z,w,o,mu,rho=(vec[i] for i in product_layout(n))
    binary=np.concatenate((y.ravel(),delta.ravel()))
    res=dict(nonnegative=float(np.max(-vec,initial=0)),binary=float(np.max(np.minimum(abs(binary),abs(1-binary)))))
    rows=0
    def add(name,array):
        nonlocal rows
        rows+=array.size;res[name]=float(array.max(initial=0))
    add('capacity',x.sum(axis=0)-[data['B_f'][f] for f in data['F']])
    add('one_mode',abs(y.sum(axis=2)-1));add('production_lb',2*y[:,:,1]-x)
    add('production_ub',x-3*y[:,:,0]-7*y[:,:,1])
    add('distribution',abs(delta.sum(axis=1)-1));add('selected_mode',2*delta-y.sum(axis=1))
    flags=delta[:,:,None]
    for key,a in [('yield',abs(z-np.einsum('pf,pfds->pds',x,Y))),('sales_limit',w-D),('sales_overflow_balance',abs(w+o-z)),
                  ('sales_lift1',mu-w),('sales_lift2',mu-D*flags),('sales_lift3',w-D*(1-flags)-mu),
                  ('overflow_lift1',rho-o),('overflow_lift2',rho-N*flags),('overflow_lift3',o-N*(1-flags)-rho)]:add(key,a)
    value=float(-(C*x).sum()+5*mu.sum()+1.5*rho.sum());res['objective']=abs(float(candidate.get('objective',value))-value)
    return dict(passed=max(res.values())<=tol,variables=28*n,constraints=rows,objective_recomputed=value,residuals=res,method='production_capacity_modes_and_all_scenario_rows')

def product_matrix(data,parts):
    import numpy as np
    from scipy import sparse
    plant,Y,D,C,N=parts;n=len(plant);nv=28*n
    x,y,delta,z,w,o,mu,rho=product_layout(n);row_count=0;rows=[];cols=[];vals=[];rhs=[];sense=[]
    def term(r,c,v):
        ra,ca,va=np.broadcast_arrays(r,c,v);rows.append(ra.ravel().astype(np.int32,copy=False));cols.append(ca.ravel().astype(np.int32,copy=False));vals.append(va.ravel().astype(float,copy=False))
    def add(shape,ss,rr,*terms):
        nonlocal row_count
        size=int(np.prod(shape));r=np.arange(row_count,row_count+size,dtype=np.int32).reshape(shape);row_count+=size
        for c,v in terms:term(r,c,v)
        rhs.append(np.broadcast_to(rr,shape).astype(float).ravel());sense.append(np.full(size,ss))
        return r
    r=add((2,),b'<',[data['B_f'][f] for f in data['F']]);term(r[None,:],x,1)
    add(x.shape,b'=',1,(y[:,:,0],1),(y[:,:,1],1))
    add(x.shape,b'<',0,(y[:,:,1],2),(x,-1));add(x.shape,b'<',0,(x,1),(y[:,:,0],-3),(y[:,:,1],-7))
    add((n,),b'=',1,(delta[:,0],1),(delta[:,1],1));add(delta.shape,b'<',0,(delta,2),(y[:,0,:],-1),(y[:,1,:],-1))
    add(z.shape,b'=',0,(z,1),(x[:,0,None,None],-Y[:,0,:,:]),(x[:,1,None,None],-Y[:,1,:,:]))
    add(z.shape,b'<',D,(w,1));add(z.shape,b'=',0,(w,1),(o,1),(z,-1))
    for lift,flow,bound in ((mu,w,D),(rho,o,N)):
        add(z.shape,b'<',0,(lift,1),(flow,-1));add(z.shape,b'<',0,(lift,1),(delta[:,:,None],-bound))
        add(z.shape,b'<',bound,(flow,1),(delta[:,:,None],bound),(lift,-1))
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(row_count,nv)).tocsc()
    cost=np.zeros(nv);cost[x]=-C;cost[mu]=5.;cost[rho]=1.5
    vt=np.full(nv,b'C');vt[y]=b'B';vt[delta]=b'B'
    # At the original calibrated quantities choose the more profitable eligible mode for each product.
    initial=np.zeros(nv);initial[x]=plant
    output=np.einsum('pf,pfds->pds',plant,Y);sales=np.minimum(output,D);leftover=output-sales
    rev=(5*sales+1.5*leftover).sum(axis=2)
    valid=np.c_[plant.max(axis=1)<=3,plant.min(axis=1)>=2]
    best=np.argmax(np.where(valid,rev,-np.inf),axis=1);chosen=np.eye(2)[best]
    initial[y]=chosen[:,None,:];initial[delta]=chosen;initial[z]=output;initial[w]=sales;initial[o]=leftover
    initial[mu]=sales*chosen[:,:,None];initial[rho]=leftover*chosen[:,:,None]
    return mat,np.concatenate(rhs),np.concatenate(sense),cost,vt,initial

def product_vertices(parts):
    import numpy as np
    plant,Y,D,C,_=parts;n=len(plant);modes=[]
    for mode,(lo,hi) in enumerate(((0.,3.),(2.,7.))):
        yields=Y[:,:,mode,:];dem=D[:,mode,:];positions=[]
        for a in (lo,hi):
            for b in (lo,hi):positions.append(np.broadcast_to([a,b],(n,2)))
        for k in range(2):
            for fixed in (lo,hi):
                for scenario in range(2):
                    x=np.empty((n,2));x[:,k]=fixed;x[:,1-k]=(dem[:,scenario]-fixed*yields[:,k,scenario])/yields[:,1-k,scenario]
                    positions.append(x)
        det=yields[:,0,0]*yields[:,1,1]-yields[:,0,1]*yields[:,1,0]
        with np.errstate(divide='ignore',invalid='ignore'):
            positions.append(np.c_[(dem[:,0]*yields[:,1,1]-dem[:,1]*yields[:,1,0])/det,(dem[:,1]*yields[:,0,0]-dem[:,0]*yields[:,0,1])/det])
        q=np.stack(positions,axis=1);ok=((q>=lo-1.e-9)&(q<=hi+1.e-9)).all(axis=2);q=np.nan_to_num(np.clip(q,lo,hi))
        amount=np.einsum('pvf,pfs->pvs',q,yields)
        score=(1.5*amount+3.5*np.minimum(amount,dem[:,None,:])).sum(axis=2)-np.einsum('pvf,pf->pv',q,C);score[~ok]=-np.inf
        modes.append((q,score))
    return np.concatenate([z[0] for z in modes],axis=1),np.concatenate([z[1] for z in modes],axis=1)

def product_price_start(data,parts,env):
    import numpy as np
    import gurobipy as gp
    plant,Y,D,C,N=parts;n=len(plant);pids=np.arange(n);q,profit=product_vertices(parts)
    cap=np.asarray([data['B_f'][f] for f in data['F']],dtype=float)
    def support(lam):
        reduced=profit-q[:,:,0]*lam[0]-q[:,:,1]*lam[1];ids=reduced.argmax(axis=1)
        raw=q[pids,ids];base=float(profit[pids,ids].sum());slope=cap-raw.sum(axis=0)
        return base+float(slope@lam),slope,base,ids,raw
    price=np.zeros(2);upper=float('inf')
    with gp.Model(env=env) as master:
        lam=master.addMVar(2,lb=0,ub=50);z=master.addVar(lb=0);master.setObjective(z)
        for i in range(90):
            val,slope,base,ids,raw=support(price)
            if val<upper:upper=val;best_price=price.copy()
            master.addConstr(z>=base+slope@lam);master.optimize()
            if master.Status!=2 or upper-master.ObjVal<1.e-6:break
            price=lam.X
    val,slope,base,ids,raw=support(best_price);mode=(ids>=q.shape[1]//2).astype(np.int32);rates=raw.copy()
    lo=np.where(mode==0,0.,2.);hi=np.where(mode==0,3.,7.);yy=Y[pids,:,mode,:];d=D[pids,mode,:]
    # At fixed modes and the other factory's amounts, each product has three or
    # fewer marginal revenue segments. Fill the common capacity in slope order.
    for _ in range(5):
        for f in range(2):
            other=rates[:,1-f,None]*yy[:,1-f,:]
            breaks=np.clip((d-other)/yy[:,f,:],lo[:,None],hi[:,None]);z=np.sort(np.c_[lo,breaks,hi],axis=1);width=np.diff(z,axis=1)
            mid=(z[:,:-1]+z[:,1:])*.5;am=mid[:,:,None]*yy[:,None,f,:]+other[:,None,:]
            slope=((1.5+3.5*(am<d[:,None,:]))*yy[:,None,f,:]).sum(axis=2)-C[:,f,None]
            # Stable ordering ensures adjacent equal-slope segments fill from the left.
            order=np.argsort(-slope.ravel(),kind='stable');ordered_width=width.ravel()[order]
            capacity=max(0.,cap[f]-lo.sum());sum_before=np.r_[0.,np.cumsum(ordered_width)[:-1]]
            used=np.minimum(ordered_width,np.maximum(0.,capacity-sum_before));used[slope.ravel()[order]<=0]=0
            fill=np.empty(len(order));fill[order]=used;rates[:,f]=lo+fill.reshape(n,3).sum(axis=1)
    x,y,delta,z,w,o,mu,rho=product_layout(n);initial=np.zeros(28*n);flags=np.eye(2)[mode]
    amount=np.einsum('pf,pfds->pds',rates,Y);sold=np.minimum(amount,D)
    initial[x]=rates;initial[y]=flags[:,None,:];initial[delta]=flags;initial[z]=amount;initial[w]=sold;initial[o]=amount-sold;initial[mu]=sold*flags[:,:,None];initial[rho]=(amount-sold)*flags[:,:,None]
    # Every product-mode piece is linear over a quadrilateral cut by two demand
    # lines; the enumerated box corners and line intersections include all extrema.
    allowance=5.e-10*(1+abs(upper));upper+=allowance
    return initial,dict(upper_bound=upper,prices=best_price.tolist(),roundoff_allowance=allowance,iterations=i+1,method='dualize two shared plant capacities; evaluate every box corner and demand-line intersection within each product mode')


def solve_products(data):
    if data.get("product_primal_layout")=="two-factory-product-primal-f64-v1":return solve_priced_products(data)
    import os,time
    import numpy as np
    import gurobipy as gp
    begin=time.monotonic();deadline=min(begin+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    parts=product_arrays(data);n=len(parts[0]);mat,rhs,sense,c,vt,initial=product_matrix(data,parts)
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        certificate=None
        if n>=2000:
            trial,certificate=product_price_start(data,parts,env)
            if c@trial>c@initial:initial=trial
        with gp.loadModel(env=env,numvars=28*n,numconstrs=len(rhs),obj=c,modelsense=-1,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat
            m.setAttr('Start',m.getVars(),initial)
            if certificate:
                m.Params.BestObjStop=certificate['upper_bound']-1.e-4*max(1.,abs(c@initial))
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-35);m.optimize()
            native=bool(m.SolCount);x=np.asarray(m.getAttr('X')) if native else initial
            bound=m.ObjBound if abs(m.ObjBound)<gp.GRB.INFINITY else None
            meta=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,returned_native_incumbent=native,
                      runtime_seconds=m.Runtime,host_memory=mem,peak_allocated_GB=m.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=m.Params.TimeLimit)
    if certificate:bound=certificate['upper_bound'] if bound is None else min(certificate['upper_bound'],bound)
    keys=list(product_names(n));mapping=dict(zip(keys,x.tolist()))
    sol=dict(status='optimal' if native and meta['raw_status']==2 else 'feasible_not_proven_optimal',decision_values=mapping,objective=float(c@x),best_bound=bound,solver_metadata=meta)
    sol['validation']=product_residuals(data,sol)
    if not sol['validation']['passed']:
        x=initial;sol.update(decision_values=dict(zip(keys,x.tolist())),objective=float(c@x),status='feasible_not_proven_optimal')
        sol['validation']=product_residuals(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    if certificate:sol['independent_bound']=certificate
    if x is initial:sol['source_of_feasible_plan']='feasible production vector satisfying both calibrated shared plant capacities'
    sol['mip_gap']=None if bound is None else abs(bound-sol['objective'])/max(1e-12,abs(sol['objective']))
    for view in ('x_pf','y_pfl','δ_pd','z_pds','w_pds','o_pds','μ_pds','ρ_pds'):sol[view]={}
    for name,value in sol['decision_values'].items():
        kind,tail=name.split('_',1)
        view={'x':'x_pf','y':'y_pfl','delta':'δ_pd','z':'z_pds','w':'w_pds','o':'o_pds','mu':'μ_pds','rho':'ρ_pds'}[kind]
        sol[view][tail.replace('_',',')]=value
    sol['solve_time_seconds']=time.monotonic()-begin
    return sol
