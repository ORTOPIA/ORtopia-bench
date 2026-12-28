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

"""Native inter-period, two-port mine production and blending plan."""
def mine_population(n,seed):
    return dict(mine_population=dict(mines=n,seed=seed,periods=max(2,min(6,n)),ports=['east','west'],grades=['lump','fine'],candidates=['base','expand'],commodity='export',attribute='Fe'))

def mine_arrays(data):
    import numpy as np,random
    p=data['mine_population'];n,T=p['mines'],p['periods'];rng=random.Random(p['seed']);
    if n<1 or T<2 or p.get('ports')!=['east','west'] or p.get('grades')!=['lump','fine'] or p.get('candidates')!=['base','expand'] or p.get('commodity')!='export' or p.get('attribute')!='Fe':raise ValueError('Invalid mine-port population')
    size=n*4*T;prod=np.fromiter((rng.randint(4,11) for _ in range(size)),dtype=float,count=size).reshape(n,2,2,T);prod[:,1]+=3;chem=np.fromiter((rng.uniform(58,69) for _ in range(size)),dtype=float,count=size).reshape(n,2,2,T);low=61+np.array([rng.random() for _ in range(4*T)]).reshape(2,2,T);high=64+np.array([rng.random() for _ in range(4*T)]).reshape(2,2,T);revenue=np.array([(rng.randint(5,20),rng.randint(15,35)) for i in range(n)]);weight=rng.uniform(1,3);capacity=np.array(data.get('port_capacities',np.full((2,T),20*n)),dtype=float);win=[(t,p) for t in range(T) for p in range(max(0,t-1),t+1)]
    if capacity.shape!=(2,T) or not np.isfinite(capacity).all() or capacity.min()<0:raise ValueError('Invalid port capacities')
    return dict(n=n,T=T,prod=prod,chem=chem,lo=low,hi=high,revenue=revenue,weight=weight,cap=capacity,win=win)

def mine_layout(b):
    import numpy as np
    n,T=b['n'],b['T'];off=0;ix={}
    for name,shape in [('s',(n,2)),('r',(n,2,2,2,len(b['win']))),*[(k,(2,2,T)) for k in ('zp','zm','dp','dm')]]:
        num=int(np.prod(shape));ix[name]=np.arange(off,off+num,dtype=np.int32).reshape(shape);off+=num
    return ix,off

def mine_content(b,r):
    import numpy as np
    qty=np.zeros((2,2,b['T']));content=np.zeros_like(qty);prod=np.zeros_like(b['prod'])
    for k,(t,tp) in enumerate(b['win']):
        slice=r[:,:,:,:,k];prod[:,:,:,tp]+=slice.sum(axis=3);qty[:,:,t]+=slice.sum(axis=(0,1)).T;content[:,:,t]+=(slice*b['chem'][:,:,:,tp,None]).sum(axis=(0,1)).T
    return prod,qty,content

def mine_start(b,ix,nv):
    import numpy as np
    n=b['n'];T=b['T'];v=np.zeros(nv);selected=b['revenue'].argmax(axis=1);v[ix['s'][np.arange(n),selected]]=1;dispatch=np.zeros(ix['r'].shape)
    for k,(t,tp) in enumerate(b['win']):
        if t==tp:dispatch[np.arange(n),selected,:,:,k]=b['prod'][np.arange(n),selected,:,tp,None]/2
    v[ix['r']]=dispatch;_,qty,cont=mine_content(b,dispatch);zp=cont-b['hi']*qty;zm=b['lo']*qty-cont;v[ix['zp']]=zp;v[ix['zm']]=zm;v[ix['dp']]=np.maximum(0.,zp);v[ix['dm']]=np.maximum(0.,zm);return v

def mine_cost(b,ix,nv):
    import numpy as np
    c=np.zeros(nv);c[ix['s']]=-b['T']*.5*b['revenue'];c[ix['dp']]=c[ix['dm']]=b['weight'];return c

def mine_matrix(b,ix,nv,lower):
    import numpy as np
    from scipy import sparse
    n=b['n'];T=b['T'];s,r,zp,zm,dp,dm=(ix[k] for k in ('s','r','zp','zm','dp','dm'));rr=[];cc=[];vv=[];right=[];sign=[];start=0
    def term(row,col,val):
        ra,ca,va=np.broadcast_arrays(row,col,val);rr.append(ra.astype(np.int32,copy=False).ravel());cc.append(ca.astype(np.int32,copy=False).ravel());vv.append(va.astype(float,copy=False).ravel())
    def new(shape,ss,rs,*entries):
        nonlocal start
        size=int(np.prod(shape));row=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        for col,val in entries:term(row,col,val)
        right.append(np.broadcast_to(rs,shape).astype(float,copy=False).ravel());sign.append(np.full(size,ss));return row
    new((n,),b'=',1,(s[:,0],1),(s[:,1],1));prod=new(b['prod'].shape,b'=',0,(s[:,:,None,None],-b['prod']));cap=new((2,T),b'<',b['cap']);high=new(zp.shape,b'=',0,(zp,1));low=new(zm.shape,b'=',0,(zm,1))
    for k,(t,tp) in enumerate(b['win']):
        a=r[:,:,:,:,k];term(prod[:,:,:,tp,None],a,1);term(cap[:,t][None,None,None,:],a,1);term(high[:,:,t].T[None,None,:,:],a,b['hi'][:,:,t].T[None,None,:,:]-b['chem'][:,:,:,tp,None]);term(low[:,:,t].T[None,None,:,:],a,b['chem'][:,:,:,tp,None]-b['lo'][:,:,t].T[None,None,:,:])
    c=mine_cost(b,ix,nv);nz=np.flatnonzero(c);total=new((1,),b'=',0,(nv,1));term(total,nz,-c[nz]);mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(start,nv+1)).tocsc();mat.eliminate_zeros();lb=np.zeros(nv+1);lb[zp]=lb[zm]=-np.inf;lb[-1]=lower;ub=np.full(nv+1,np.inf);ub[s]=1;vt=np.full(nv+1,b'C');vt[s]=b'B';return mat,np.concatenate(right),np.concatenate(sign),c,lb,ub,vt

def mine_values(data,b,ix,nv,candidate):
    import numpy as np
    if 'mine_dispatch' in candidate:
        p=candidate['mine_dispatch'];v=np.zeros(nv)
        for k in ('s','zp','zm','dp','dm'):
            a=np.asarray(p[k],dtype=float)
            if a.shape!=ix[k].shape:raise ValueError('Invalid mine decision shape')
            v[ix[k]]=a
        ids=np.asarray(p['shipment_indices']);vals=np.asarray(p['shipment_values'],dtype=float)
        if ids.ndim!=1 or ids.dtype.kind not in 'iu' or vals.shape!=ids.shape or ids.size and (ids[0]<0 or ids[-1]>=ix['r'].size or np.any(np.diff(ids)<=0)):raise ValueError('Invalid sparse shipment index')
        v[ix['r'].ravel()[ids]]=vals;return v
    names=candidate.get('decision_values',candidate.get('variables'))
    if not isinstance(names,dict) or len(names)!=nv:raise ValueError('Incomplete native mine plan')
    v=np.empty(nv);p=data['mine_population'];ms=[f'm{i}' for i in range(b['n'])];C=p['candidates'];P=p['ports'];L=p['grades']
    # A complete table identifies the time origin unambiguously. Never
    # infer missing dispatches from a partial or mixed-origin table.
    zero = f'r[{P[0]},{L[0]},export,{ms[0]},{C[0]},0,0]' in names
    last = f'r[{P[0]},{L[0]},export,{ms[0]},{C[0]},{b["T"]},{b["T"]}]' in names
    if zero == last:
        raise ValueError("Missing or ambiguous origin for mine time coordinates")
    base = 0 if zero else 1
    if any(type(val) not in (float,int) for val in names.values()):
        raise ValueError("Expected numeric mine decisions")
    for i,j in np.ndindex(ix['s'].shape):v[ix['s'][i,j]]=names[f's[{ms[i]},{C[j]}]']
    for i,j,l,a,k in np.ndindex(ix['r'].shape):
        t,tp=b['win'][k];v[ix['r'][i,j,l,a,k]]=names[f'r[{P[a]},{L[l]},export,{ms[i]},{C[j]},{t+base},{tp+base}]']
    for key,fam in [('zp','zplus'),('zm','zminus'),('dp','dplus'),('dm','dminus')]:
        for a,l,t in np.ndindex(ix[key].shape):v[ix[key][a,l,t]]=names[f'{fam}[{P[a]},{L[l]},export,Fe,{t+base}]']
    return v

def mine_validate_vector(b,ix,v,objective):
    import numpy as np
    s,r,zp,zm,dp,dm=(v[ix[k]] for k in ('s','r','zp','zm','dp','dm'));prod,qty,chem=mine_content(b,r);rows=0;rep={}
    def add(k,val):
        nonlocal rows
        val=np.asarray(val);rep[k]=float(val.max(initial=0));rows+=val.size
    add('one production candidate',abs(s.sum(axis=1)-1));add('material balance',abs(prod-s[:,:,None,None]*b['prod']));add('receiving capacity',qty.sum(axis=1)-b['cap']);add('upper chemical deviation',abs(zp-chem+b['hi']*qty));add('lower chemical deviation',abs(zm-b['lo']*qty+chem));add('positive upper',abs(dp-np.maximum(0.,zp)));add('positive lower',abs(dm-np.maximum(0.,zm)));rep['domains']=float(max(0.,-s.min(),s.max()-1,abs(s-np.rint(s)).max(),-r.min(),-dp.min(),-dm.min()));obj=float(-b['T']*.5*(s*b['revenue']).sum()+b['weight']*(dp+dm).sum());rep['objective']=abs(objective-obj);return dict(passed=bool(np.isfinite(v).all() and max(rep.values())<1.e-5),variables=v.size,constraints=rows,objective_recomputed=obj,residuals=rep,period_inbound=qty.sum(axis=1).tolist(),method='All native candidate, dated shipment, reception, blend and both exact positive-part conditions')

def mine_check(data,candidate):
    b=mine_arrays(data);ix,nv=mine_layout(b);v=mine_values(data,b,ix,nv,candidate)
    value = candidate.get("objective_value",candidate.get("objective"))
    if value is None:
        value = float(mine_cost(b,ix,nv) @ v)
    return mine_validate_vector(b,ix,v,value)

def solve_mine_population(data,limit=3600,reference=None,return_reference=False):
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=mine_arrays(data);ix,nv=mine_layout(b);initial=mine_start(b,ix,nv) if reference is None else reference;lower=float(-b['T']*.5*b['revenue'].max(axis=1).sum());mat,rhs,sense,c,lb,ub,vt=mine_matrix(b,ix,nv,lower);mem=memory_settings();upper=float(c@initial);total=np.zeros(nv+1);total[-1]=1
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=total,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt
            for excess,deviation in (('zp','dp'),('zm','dm')):
                for zidx,didx in zip(ix[excess].ravel(),ix[deviation].ravel()):m.addGenConstrMax(m.getVarByName('C'+str(didx)),[m.getVarByName('C'+str(zidx))],constant=0.)
            m.update();m.setAttr('Start',np.r_[initial,upper]);m.Params.BestObjStop=lower+1e-7
            if abs(upper-lower)<1.e-7:m.Params.Presolve=0
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);v=np.asarray(m.getAttr('X'))[:nv] if native else initial;bound=max(lower,m.ObjBound) if abs(m.ObjBound)<gp.GRB.INFINITY else lower;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs+m.NumGenConstrs),general_constraints=m.NumGenConstrs,nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def evaluate(v):
        obj=float(c@v);report=mine_validate_vector(b,ix,v,obj);return obj,report
    obj,report=evaluate(v)
    if not report['passed']:v=initial;obj,report=evaluate(v)
    if not report['passed']:raise ValueError(report)
    sol=dict(status='optimal' if abs(obj-lower)<1.e-6 or (native and md['raw_status']==2 and v is not initial) else 'feasible_not_proven_optimal',objective_value=obj,best_bound=bound,mip_gap=abs(obj-bound)/max(1.,abs(obj)),solver_metadata=md,validation=report,optimality_certificate=dict(lower_bound=lower,method='Each mine selects one candidate. Nonnegative quality penalties and maximum revenue at each mine yield a global lower bound; a zero-penalty plan meeting that bound is optimal.'))
    if return_reference:return sol,v
    ship=v[ix['r']].ravel();nz=np.flatnonzero(ship);points={k:v[j].tolist() for k,j in ix.items() if k!='r'};points.update(shipment_indices=nz.tolist(),shipment_values=ship[nz].tolist(),shipment_index_order=['mine','candidate','grade','port','delivery_production_period_pair']);sol['mine_dispatch']=points;return sol
