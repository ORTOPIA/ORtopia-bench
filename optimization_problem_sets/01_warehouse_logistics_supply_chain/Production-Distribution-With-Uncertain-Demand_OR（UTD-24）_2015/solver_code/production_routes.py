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

"""Stochastic production-distribution: both periods share setup and delivery routes across demand outcomes."""
def observed_market(pilot,count,seed):
    if count<1:
        raise ValueError("At least one demand history is required")
    d=dict(pilot)
    d.pop("scenarios",None)
    d["sampled_demands"]=dict(count=count,seed=seed,scheme="observed_continuous_two_period_demands_v1",names="1..N")
    d["distribution_recourse_layout"]="observed-two-period-demand-f64-v1"
    d.update(production_capacity=36.,vehicle_capacity=36.,
             storage={j:36. for j in d["nodes"]},initial_inventory={j:0. for j in d["nodes"]})
    return d


def observed_histories(sample):
    import numpy as np
    n=sample["count"]
    if type(n) is not int or n<1 or sample["scheme"]!="observed_continuous_two_period_demands_v1":
        raise ValueError("Invalid realized demand recipe")
    rng=np.random.Generator(np.random.PCG64(sample["seed"]))
    # The first customer's first-period demand identifies each observation.
    factor=.9+.2*(rng.permutation(n)+.5)/n
    group=rng.integers(0,24,n)
    demand=np.empty((n,2,2))
    demand[:,0,0]=4
    demand[:,0,1]=2+group%6
    demand[:,1,0]=2+(group//2)%6
    demand[:,1,1]=2+(group//6)%4
    demand*=factor[:,None,None]
    return demand,group,factor


def delivery_pack(plan):
    import base64,zlib,numpy as np
    codec=zlib.compressobj(3)
    fields=("setup","visit","x","production","inventory","delivery","shortage")
    chunks=[codec.compress(np.asarray(plan[k],dtype="<f8",order="C").reshape(-1).view("u1")) for k in fields]
    return base64.b64encode(b"".join(chunks)+codec.flush()).decode("ascii")


def delivery_unpack(payload,layout,total):
    import base64,zlib,numpy as np
    codec=zlib.decompressobj()
    raw=codec.decompress(base64.b64decode(payload,validate=True),8*total+1)
    if len(raw)!=8*total or not codec.eof or codec.unused_data or codec.unconsumed_tail:
        raise ValueError("Incomplete or trailing production and distribution decisions")
    values=np.frombuffer(raw,dtype="<f8");off=0;plan={}
    for key,index in layout.items():
        plan[key]=values[off:off+index.size].reshape(index.shape);off+=index.size
    return plan


def observed_aggregation(b, optimize):
    import numpy as np
    _,group,factor=observed_histories(b["d"]["sampled_demands"])
    groups,first,inverse=np.unique(group,return_index=True,return_inverse=True)
    probability=np.bincount(inverse,weights=b["p"],minlength=len(groups))
    mean=np.bincount(inverse,weights=b["p"]*factor,minlength=len(groups))/probability
    averaged=b["dem"][first]*(mean/factor[first])[:,None,None]
    # Any full policy has a feasible conditional mean in each demand group.
    # All bounds of the form min(fixed capacity, remaining demand) are concave.
    aggregate=dict(b,N=len(groups),dem=averaged,p=probability)
    solution,value,lower,metadata=optimize(aggregate,aggregate=True)
    scale=factor/mean[inverse]
    plan={}
    for key,v in solution.items():
        if key in ("setup","visit","x"):plan[key]=v
        else:plan[key]=v[inverse]*scale.reshape((len(scale),)+(1,)*(v.ndim-1))
    metadata.update(conditional_mean_model_objective=value,groups=len(groups),original_histories=b["N"])
    return plan,lower,metadata

def distribution_samples(d,count,seed):
    if len(d['nodes'])!=3 or d['periods']!=2 or d['vehicles']!=1 or count<1:raise ValueError('Expected two customers, two periods, one vehicle and a positive scenario count')
    d.pop('scenarios');d['sampled_demands']=dict(count=count,seed=seed,scheme='independent_uniform_integers_2_to_7_customer_then_period',names='1..N');return d

def distribution_data(d):
    import numpy as np,random
    nodes=d['nodes'];cust=nodes[1:]
    if len(nodes)!=3 or d['depot']!=nodes[0] or d['vehicles']!=1 or d['periods']!=2:raise ValueError('Unexpected distribution model axes')
    if d.get('distribution_recourse_layout')=='observed-two-period-demand-f64-v1':
        sample=d['sampled_demands'];N=sample['count'];dem,_,_=observed_histories(sample)
        p=np.full(N,1/N);names=None
    elif 'sampled_demands' in d:
        s=d['sampled_demands'];N=s['count'];rng=random.Random(s['seed']);assert s['scheme']=='independent_uniform_integers_2_to_7_customer_then_period' and N>0;dem=np.fromiter((rng.randint(2,7) for _ in range(4*N)),float,4*N).reshape(N,2,2).transpose(0,2,1);p=np.full(N,1/N);names=None
    else:
        sce=d['scenarios'];names=list(sce);N=len(names);p=np.array([sce[w]['probability'] for w in names]);dem=np.asarray([[[sce[w]['demand'][c][str(t)] for c in cust] for t in (1,2)] for w in names],float)
    if np.any(p<0) or abs(p.sum()-1)>1e-8:raise ValueError('Invalid demand probability')
    return dict(d=d,N=N,nodes=nodes,names=names,dem=dem,p=p,C=d['production_capacity'],Q=d['vehicle_capacity'],K=np.array([d['storage'][c] for c in nodes]),init=np.array([d['initial_inventory'][c] for c in nodes]),h=np.array([d['holding_cost'][c] for c in nodes]),b=np.array([d['shortage_cost'][c] for c in cust]),cp=d['production_cost'],setup=d['setup_cost'],travel=np.array([d['travel_cost'][nodes[i]][nodes[j]] for i,j in ((0,1),(0,2),(1,2))]))

def distribution_layout(N):
    import numpy as np
    ix={};off=0
    for k,shape in [('setup',(2,)),('visit',(2,3)),('x',(2,3)),('production',(N,2)),('inventory',(N,2,3)),('delivery',(N,2,2)),('shortage',(N,2,2))]:
        n=int(np.prod(shape));ix[k]=np.arange(off,off+n,dtype=np.int32).reshape(shape);off+=n
    return ix,off

def distribution_problem(b,lower=None):
    import numpy as np
    from scipy import sparse
    N=b['N'];d=b['dem'];ix,nv=distribution_layout(N);y,z,x,p,inv,q,w=ix.values();rr=[];cc=[];vv=[];rhs=[];sense=[];off=0
    def row(shape,right,s,*parts):
        nonlocal off
        size=int(np.prod(shape));ids=np.arange(off,off+size,dtype=np.int32).reshape(shape);off+=size;rhs.append(np.broadcast_to(right,shape).ravel());sense.append(np.full(size,s,dtype='S1'))
        for col,coef,*many in parts:
            a,j,xv=np.broadcast_arrays(ids[...,None] if many else ids,col,coef);rr.append(a.ravel());cc.append(j.ravel());vv.append(xv.astype(float,copy=False).ravel())
    for t in (0,1):
        prev=[(inv[:,0,0],1)] if t else [];row((N,),-b['init'][0] if not t else 0,'=',(p[:,t],1),(q[:,t],-1,1),(inv[:,t,0],-1),*prev);row((N,),b['K'][0],'<',(inv[:,t,0],1));row((N,),0,'<',(p[:,t],1),(y[t],-np.minimum(b['C'],d[:,t:].sum((1,2)))));prev=[(inv[:,0,1:],1)] if t else [];row((N,2),d[:,t]-(b['init'][1:] if t==0 else 0),'=',(q[:,t],1),(w[:,t],1),(inv[:,t,1:],-1),*prev);row((N,2),b['K'][1:]-d[:,t],'<',(inv[:,t,1:],1));coef=np.minimum(np.minimum(b['K'][1:],b['Q']),d[:,t:].sum(1));row((N,2),0,'<',(q[:,t],1),(z[t,1:],-coef));row((N,),0,'<',(q[:,t],1,1),(z[t,0],-b['Q']));row((2,),1,'<',(z[t,1:],1));row((3,),0,'=',(x[t][[0,0,1]],1),(x[t][[1,2,2]],1),(z[t],-2));row((2,),0,'<',(z[t,1:],1),(z[t,0],-1));row((2,),0,'<',(x[t,2],1),(z[t,1:],-1));row((2,),0,'<',(x[t,2],1),(z[t,1:],-1))
    cost=np.zeros(nv);cost[y]=b['setup'];cost[x]=b['travel'];cost[p]=b['p'][:,None]*b['cp'];cost[inv]=b['p'][:,None,None]*b['h'];cost[w]=b['p'][:,None,None]*b['b'];nvars=nv
    if lower is not None:
        j=np.flatnonzero(cost);row((1,),0,'=',(j,cost[j],1),(nv,-1));nvars+=1;cost=np.zeros(nvars);cost[-1]=1
    vt=np.full(nvars,b'C');vt[y]=vt[z]=b'B';vt[x]=b'I';lb=np.zeros(nvars);ub=np.full(nvars,np.inf);ub[y]=ub[z]=1;ub[x]=[2,2,1];
    if lower is not None:lb[-1]=max(0.,lower-1e-7)
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,nvars)).tocsc();return ix,mat,np.concatenate(rhs),np.concatenate(sense),cost,lb,ub,vt

def distribution_check(d,sol):
    import numpy as np,math
    b=distribution_data(d);N=b['N'];dv=sol.get('decision_values',sol.get('variables'));nodes=b['nodes'];W=b['names'] if b['names'] is not None else (str(j+1) for j in range(N));ix,nv=distribution_layout(N)
    if 'distribution_primal' in sol:
        if d.get('distribution_recourse_layout')!='observed-two-period-demand-f64-v1':raise ValueError('Unexpected distribution encoding')
        a=delivery_unpack(sol['distribution_primal'],ix,nv)
    elif dv is not None:
        W=list(W);a={k:np.zeros(idx.shape) for k,idx in ix.items()}
        for t in (0,1):
            T=t+1;a['setup'][t]=dv[f'setup[{T}]'];a['visit'][t]=[dv[f'visit[{i},0,{T}]'] for i in nodes];a['x'][t]=[dv[f'x[{nodes[i]},{nodes[j]},0,{T}]'] for i,j in ((0,1),(0,2),(1,2))];a['production'][:,t]=[dv[f'production[{T},{w}]'] for w in W];a['inventory'][:,t]=[[dv[f'inventory[{i},{T},{w}]'] for i in nodes] for w in W];a['shortage'][:,t]=[[dv[f'shortage[{i},{T},{w}]'] for i in nodes[1:]] for w in W];a['delivery'][:,t]=[[dv[f'delivery[{i},0,{T},{w}]'] for i in nodes[1:]] for w in W]
    else:a={k:np.asarray(sol['production_distribution'][k],float) for k in ix}
    obj=float(sol.get('objective_value',sol.get('objective')))
    if not math.isfinite(obj) or any(v.shape!=ix[k].shape or not np.isfinite(v).all() for k,v in a.items()):raise ValueError('Invalid production-distribution decision arrays')
    y,z,x,p,inv,q,w=(a[k] for k in ix);bad={};peak=0
    def chk(k,vals):
        nonlocal peak
        mx=float(np.asarray(vals).max(initial=0));peak=max(peak,mx)
        if mx>1e-5:bad[k]=mx
    for k,v in a.items():chk('lower_'+k,-v)
    for k in ('setup','visit','x'):chk('integer_'+k,abs(a[k]-np.rint(a[k])))
    chk('setup_upper',y-1);chk('visit_upper',z-1);chk('edge_upper',x-np.array([2,2,1]));prev=np.concatenate([np.broadcast_to(b['init'],(N,1,3)),inv[:,:-1]],axis=1);chk('depot_balance',abs(prev[:,:,0]+p-q.sum(2)-inv[:,:,0]));chk('depot_storage',inv[:,:,0]-b['K'][0]);chk('customer_balance',abs(prev[:,:,1:]+q+w-b['dem']-inv[:,:,1:]));chk('customer_storage',inv[:,:,1:]+b['dem']-b['K'][1:]);remaining=np.cumsum(b['dem'][:,::-1],axis=1)[:,::-1];chk('production_capacity',p-y*np.minimum(b['C'],remaining.sum(2)));chk('delivery_visit',q-z[:,1:]*np.minimum(np.minimum(b['K'][1:],b['Q']),remaining));chk('truck_limit',q.sum(2)-b['Q']*z[:,0]);chk('customer_visits',z[:,1:]-1);chk('node_degrees',abs(x[:,[0,0,1]]+x[:,[1,2,2]]-2*z));chk('depot_visit',z[:,1:]-z[:,:1]);chk('customer_edge',x[:,2:]-z[:,1:]);chk('subtour',x[:,2:]-(z[:,1:].sum(1)[:,None]-z[:,1:]));cost=float(b['setup']*y.sum()+np.sum(x*b['travel'])+b['p']@(b['cp']*p.sum(1)+(inv*b['h']).sum((1,2))+(w*b['b']).sum((1,2))));chk('objective',abs(obj-cost));return dict(passed=not bad,method='original_production_setup_inventory_routing_subtour_load_and_demand_equations',variables=nv,constraints=20*N+22,max_violation=peak,violations=bad,objective_recomputed=cost)

def solve_distribution(data,limit=3600,reference=None):
    import numpy as np,gurobipy as gp,os,time
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=distribution_data(data);mem=memory_settings()
    def optimize(source,cut=None,warm=None,aggregate=False):
        ix,mat,rhs,sense,c,lb,ub,vt=distribution_problem(source,cut);nv=len(c)
        with gp.Env(empty=True) as env:
            env.setParam('LogToConsole',0);env.setParam('Threads',2 if aggregate else 1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
            if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
            env.start()
            with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
                del mat,rhs,sense,vt,ub,lb;m.Params.MIPGap=1.e-7
                if warm is not None:
                    val=float(b['setup']*warm['setup'].sum()+(b['travel']*warm['x']).sum()+b['p']@(b['cp']*warm['production'].sum(1)+(warm['inventory']*b['h']).sum((1,2))+(warm['shortage']*b['b']).sum((1,2))));v=np.zeros(nv);v[-1]=val
                    for k,j in ix.items():v[j]=warm[k]
                    m.setAttr('Start',v);m.Params.Presolve=0
                m.Params.TimeLimit=max(0,deadline-time.monotonic()-15);m.optimize()
                if not m.SolCount:raise ValueError(f'No native production-distribution policy; status {m.Status}')
                v=np.asarray(m.getAttr('X'));val=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
        return {k:v[j] for k,j in ix.items()},val,bound,md
    observed=data.get("distribution_recourse_layout")=="observed-two-period-demand-f64-v1"
    if observed and reference is None:
        warm,lower,first=observed_aggregation(b,optimize)
    elif reference is None:
        patterns,inv=np.unique(b['dem'].reshape(-1,4),axis=0,return_inverse=True);probs=np.bincount(inv,weights=b['p'],minlength=len(patterns));agg=dict(b,N=len(patterns),p=probs,dem=patterns.reshape(-1,2,2));small,_,lower,first=optimize(agg,aggregate=True);warm={k:(v if k in ('setup','visit','x') else v[inv]) for k,v in small.items()}
    else:warm,lower,first=reference
    a,val,bound,md=optimize(b,cut=lower,warm=warm);md['distinct_demand_model']=first;sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,mip_gap=abs(val-bound)/max(1,abs(val)),solver_metadata=md,optimality_certificate=dict(lower_bound=lower,method='Equal two-period customer demand profiles have identical recourse feasible sets and costs for each shared setup and route plan. Aggregate only identical profiles with their measured frequencies to establish the bound, then solve the full scenario formulation.'),**(dict(distribution_primal=delivery_pack(a),objective=val) if observed else dict(production_distribution={k:v.tolist() for k,v in a.items()})));sol['validation']=distribution_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    if observed:
        sol["optimality_certificate"]["method"]="For the same first-stage production setups and routes, average the conditional demand vectors and recourse by profile to obtain a valid lower bound. Lift deliveries in proportion to the observable market volume and solve the full model, including every original demand balance."
        md.update(source_variables=sol["validation"]["variables"],source_constraints=sol["validation"]["constraints"],reduced_model=md["actual_counts"])
    return sol,(a,lower,first)
