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

"""Multistage scenario-tree allocations with state balance and shared resource caps."""
def tree_arrays(data):
    import numpy as np
    spec=data['scenario_tree']
    if spec['encoding']!='full_binary_pcg64_shared_resources' or data['model_variant']!='baseline':
        raise ValueError('Unexpected tree encoding')
    stages=data['stages'];seed=spec['seed'];rng=np.random.Generator(np.random.PCG64(seed));arrays=[];previous=None
    for t,stage in enumerate(stages):
        nn=1<<t;dim=t+3
        if stage['id']!=f'T{t}' or [x['name'] for x in stage['variables']]!=[f'x{i}' for i in range(dim)] or any((v['lb'],v['ub'],v['vtype'])!=(0,7,'INTEGER') for v in stage['variables']):
            raise ValueError('Invalid indexed tree variables')
        policy=rng.integers(1,6,(nn,dim),dtype=np.int16)
        coeff=rng.integers(1,4,(nn,dim),dtype=np.int16)
        objective=rng.integers(1,10,(nn,dim),dtype=np.int16)
        rhs=np.sum(policy*coeff,axis=1,dtype=np.int32)
        if previous is not None:rhs-=np.repeat(previous.sum(axis=1,dtype=np.int32),2)
        # Every overlap pair is a physical shared local resource. Random positive
        # weights retain the calibration method of measuring its use at the witness.
        left=rng.integers(1,4,(nn,dim-2),dtype=np.int16)
        right=rng.integers(1,4,(nn,dim-2),dtype=np.int16)
        pair_rhs=left*policy[:,:dim-2]+right*policy[:,1:dim-1]
        parity=(np.arange(nn)[:,None]+np.arange(dim))%2==0
        parity_cap=(policy*parity).sum(axis=1,dtype=np.int32)
        arrays.append((policy,coeff,objective,rhs,left,right,pair_rhs,parity,parity_cap));previous=policy
    return arrays

def make_tree(rng,size):
    if not 10<=size<=19:raise ValueError('Use between ten and nineteen large scenario-tree stages')
    stages=[dict(id=f'T{t}',variables=[dict(name=f'x{j}',lb=0,ub=7,vtype='INTEGER') for j in range(t+3)]) for t in range(size)]
    data=dict(model_variant='baseline',stages=stages,scenario_tree=dict(encoding='full_binary_pcg64_shared_resources',seed=rng.getrandbits(63)))
    return data,dict(policy_rule='Integer draws per history, replayed before original state balances and local limits are calibrated'),dict(tree_nodes=2**size-1,branching_factor=2,histories_at_final_stage=2**(size-1))

def tree_blocks(data):
    import numpy as np
    arrays=tree_arrays(data);offset=0;blocks=[]
    for t,row in enumerate(arrays):
        nn,dim=row[0].shape;count=nn*dim
        indices=np.arange(offset,offset+count,dtype=np.int32).reshape(nn,dim)
        blocks.append(indices);offset+=count
    return arrays,blocks,offset

def check_tree(data,candidate,tol=1e-5):
    import numpy as np
    arrays,blocks,n=tree_blocks(data);named=candidate['decision_values']
    if len(named)!=n:raise ValueError('All scenario-tree decisions are required')
    previous=None;res=dict(integrality=0.,lower=0.,upper=0.,state=0.,parity_cap=0.,shared_resource=0.);cost=0.
    for t,row in enumerate(arrays):
        _,coef,obj,rhs,left,right,pair_rhs,parity,parity_cap=row;nn,dim=coef.shape
        values=np.fromiter((named[f'x[N{t}_{j},x{k}]'] for j in range(nn) for k in range(dim)),dtype=float,count=nn*dim).reshape(nn,dim)
        if not np.isfinite(values).all():raise ValueError('Nonfinite allocation')
        state=np.sum(coef*values,axis=1)
        if previous is not None:state-=np.repeat(previous.sum(axis=1),2)
        for key,v in [('integrality',abs(values-np.rint(values))),('lower',-values),('upper',values-7),
                      ('state',abs(state-rhs)),('parity_cap',(values*parity).sum(axis=1)-parity_cap),
                      ('shared_resource',left*values[:,:dim-2]+right*values[:,1:dim-1]-pair_rhs)]:
            res[key]=max(res[key],float(np.max(v,initial=0)))
        cost+=float(np.sum(obj*values))/nn;previous=values
    res['objective']=abs(cost-float(candidate.get('objective_value',cost)))
    return dict(passed=max(res.values())<=tol,variables=n,constraints=n,residuals=res,objective_recomputed=cost,method='all_history_balance_and_capacity_checks')

def improve_tree_policies(arrays):
    """Integer exchanges preserve every state balance, local limit and child dependency."""
    import numpy as np
    updated=[]
    for t,(seed,A,c,rhs,left,right,b,parity,cap) in enumerate(arrays):
        x=seed.copy();nn,d=x.shape;slack=b-left*x[:,:d-2]-right*x[:,1:d-1];ps=cap-(parity*x).sum(axis=1)
        for _ in range(2):
            for i in range(d):
                for j in range(d):
                    if i==j:continue
                    if t==len(arrays)-1:
                        gcd=np.gcd(A[:,i],A[:,j]);take=A[:,j]//gcd;give=A[:,i]//gcd
                        possible=(c[:,i]*take>c[:,j]*give)
                    else:
                        take=1;give=1;possible=(c[:,i]>c[:,j])&(A[:,i]==A[:,j])
                    move=np.where(possible,np.minimum(x[:,i]//take,(7-x[:,j])//give),0)
                    delta=give*parity[:,j].astype(np.int16)-take*parity[:,i].astype(np.int16)
                    move=np.minimum(move,np.where(delta>0,ps//np.maximum(1,delta),7))
                    affected={}
                    for k,scale in ((i,-take),(j,give)):
                        if k<d-2:affected[k]=affected.get(k,0)+scale*left[:,k]
                        if 0<k<d-1:affected[k-1]=affected.get(k-1,0)+scale*right[:,k-1]
                    for k,coef in affected.items():move=np.minimum(move,np.where(coef>0,slack[:,k]//np.maximum(1,coef),7))
                    x[:,i]-=move*take;x[:,j]+=move*give;ps-=move*delta
                    for k,coef in affected.items():slack[:,k]-=move*coef
        updated.append(x)
    return updated

def tree_price_lower_bound(arrays):
    """Dualize every state balance; price local box bounds exactly by backward recursion."""
    import numpy as np
    child=None;lower=0.
    for t in range(len(arrays)-1,-1,-1):
        seed,A,c,rhs,*_=arrays[t];nn,d=c.shape
        eff=c.astype(float) if child is None else c+child.reshape(nn,2).mean(axis=1)[:,None]
        ratio=eff/A;order=np.argsort(ratio,axis=1)
        ref=(seed*A).sum(axis=1);cum=np.cumsum(7*np.take_along_axis(A,order,axis=1),axis=1)
        pos=(cum<ref[:,None]).sum(axis=1).clip(max=d-1)
        price=np.take_along_axis(ratio,order,axis=1)[np.arange(nn),pos]
        intercept=7*np.minimum(0.,eff-price[:,None]*A).sum(axis=1)
        lower+=float((price*rhs+intercept).mean());child=price
    allowance=1.e-10*(1+abs(lower))
    return dict(lower_bound=lower-allowance,method='backward history-balance dual multipliers with exact local integer-box lower envelopes',roundoff_allowance=allowance)


def solve_tree(data):
    import os,time
    import numpy as np
    from scipy import sparse
    import gurobipy as gp
    started=time.monotonic();deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    arrays,blocks,n=tree_blocks(data);rr=[];cc=[];vv=[];rhs=np.empty(n);sense=np.full(n,b'<');cost=np.empty(n);initial=np.empty(n)
    def term(rows,cols,coef):
        r,c,x=np.broadcast_arrays(rows,cols,coef)
        rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(x.astype(float,copy=False).ravel())
    improved=improve_tree_policies(arrays);certificate=tree_price_lower_bound(arrays)
    for t,(indices,part) in enumerate(zip(blocks,arrays)):
        witness,coef,obj,balance,left,right,pair_rhs,parity,parity_cap=part;nn,dim=witness.shape
        state=indices[:,0];local=indices[:,1];pair=indices[:,2:]
        term(state[:,None],indices,coef)
        if t:term(state[:,None],np.repeat(blocks[t-1],2,axis=0),-1.)
        term(local[:,None],indices,parity)
        term(pair,indices[:,:dim-2],left);term(pair,indices[:,1:dim-1],right)
        rhs[state]=balance;rhs[local]=parity_cap;rhs[pair]=pair_rhs;sense[state]=b'='
        cost[indices]=obj/nn;initial[indices]=improved[t]
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(n,n)).tocsc()
    matrix.eliminate_zeros();del rr,cc,vv,arrays,blocks
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=n,numconstrs=n,obj=cost,ub=np.full(n,7.),vtype=np.full(n,b'I'),sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix;model.setAttr('Start',model.getVars(),initial)
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-30);model.optimize()
            native=bool(model.SolCount)
            x=np.asarray(model.getAttr('X')) if native else initial
            objective=model.ObjVal if native else float(cost@x)
            meta=dict(raw_status=model.Status,returned_native_incumbent=native,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,
                      host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
            bound=max(certificate['lower_bound'],model.ObjBound) if abs(model.ObjBound)<gp.GRB.INFINITY else certificate['lower_bound']
    named={};offset=0
    for t,st in enumerate(data['stages']):
        for j in range(1<<t):
            for k in range(t+3):
                v=x[offset];named[f'x[N{t}_{j},x{k}]']=int(v) if v==round(v) else float(v);offset+=1
    result=dict(status='optimal' if meta['raw_status']==2 else 'feasible_not_proven_optimal',model_variant='original_MSMIP_scenario_tree',decision_values=named,objective_value=objective,best_bound=bound,mip_gap=abs(bound-objective)/max(1.,abs(objective)),independent_bound=certificate,solver_metadata=meta)
    if not native:result['source_of_feasible_policy']='state-preserving integer exchanges of the calibrated shared-resource policy'
    result['validation']=check_tree(data,result)
    return result
