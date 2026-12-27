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

"""Original finite-frequency freight competition MILP with independently sized shipping orders."""
def freight_templates(raw,source):
    import copy,numpy as np
    data=raw['completed_model'];ships=data['shipments'];arcs=data['arcs'];A=len(arcs);pop=raw['shipment_population'];labels=np.asarray(pop['template'],int);quant=np.asarray(pop['quantity'],float)
    if len(labels)!=len(quant) or np.any((labels<0)|(labels>=len(ships))) or not np.isfinite(quant).all() or np.min(quant)<=0:raise ValueError('Invalid shipping order roster')
    scale=len(labels)/len(ships);groups=[];common={}
    for k,s in enumerate(ships):
        ids=np.flatnonzero(labels==k)
        if not len(ids):raise ValueError('Every freight class must have actual orders')
        mini={'completed_model':dict(data,shipments=[dict(s,q=1.)])};m=source(mini,return_model=True);m.update();names=[v.VarName for v in m.getVars()];g=np.array([q.startswith('frequency[') for q in names]);c=~g;mat=m.getA().tocsr();H=m.NumConstrs;r=np.r_[np.arange(A),np.arange(H-A,H)];local=np.arange(A,H-A);rhs=np.asarray(m.getAttr('RHS'));sigma=np.asarray(m.getAttr('Sense'),dtype='S1');lb=np.asarray(m.getAttr('LB'));ub=np.asarray(m.getAttr('UB'));obj=np.asarray(m.getAttr('Obj'));vt=np.asarray(m.getAttr('VType'),dtype='S1');assert A<=H-A
        cm=dict(names=list(np.array(names)[g]),mat=mat[r][:,g],lb=lb[g],ub=ub[g],vtype=vt[g],obj=obj[g]/scale,rhs=rhs[r],sense=sigma[r]);cm['mat']=cm['mat'].multiply(np.r_[np.ones(A),np.full(A,1/scale)][:,None]).tocsr();cm['rhs'][A:]/=scale
        if common:
            if cm['names']!=common['names'] or (cm['mat']!=common['mat']).nnz:raise ValueError('Frequency axes differ by customer')
        else:common=cm
        names=list(np.array(names)[c]);scaled=np.array([q.startswith(('flow[','outside[','competitor[','flow_frequency[')) for q in names]);groups.append(dict(template=k,ids=ids,q=quant[ids],qscale=quant[ids]/scale,names=names,scaled=scaled,local=mat[local][:,c],link=mat[local][:,g],sum=mat[r][:,c],lb=lb[c],ub=ub[c],vtype=vt[c],obj=obj[c],rhs=rhs[local],sense=sigma[local]));m.dispose()
    return common,groups,scale

def freight_master(raw,groups,scale,source,deadline):
    import copy,numpy as np,time,os
    d=copy.deepcopy(raw['completed_model'])
    for arc in d['arcs']:arc['capacity']/=scale;arc['fixed_cost']/=scale
    Q=[]
    for g,s in zip(groups,d['shipments']):
        value=float(g['qscale'].sum());s['q']=value;Q.append(value)
    with source({'completed_model':d},return_model=True) as m:
        m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.MIPGap=0;m.Params.TimeLimit=max(0.,(deadline-time.monotonic())*.35);m.optimize()
        if not m.SolCount:raise ValueError('No native freight class master incumbent')
        point={v.VarName:v.X for v in m.getVars()};bound=m.ObjBound;meta=dict(raw_status=m.Status,variables=m.NumVars,constraints=m.NumConstrs,native_objective=m.ObjVal,best_bound=bound,runtime_seconds=m.Runtime)
    classvalues=[]
    for g,q in zip(groups,Q):
        k=g['template']
        def source_key(name):
            pr,ix=name[:-1].split('[');args=ix.split(',');args[0]=str(k);return pr+'['+','.join(args)+']'
        values=np.array([point[source_key(name)] for name in g['names']]);values[g['scaled']]/=q;classvalues.append(values)
    return point,classvalues,bound,meta

def freight_check(raw,sol,source):
    import numpy as np,math
    common,groups,scale=freight_templates(raw,source);v=sol.get('decision_values',sol.get('variables'));enc=sol.get('freight_decisions');peak=0.;bad={}
    def test(k,x):
        nonlocal peak
        err=float(np.max(x,initial=0.))
        if not np.isfinite(err):raise ValueError('Nonfinite cargo value')
        peak=max(peak,err)
        if err>1e-6:bad[k]=err
    def domain(x,g):
        if not np.isfinite(x).all():raise ValueError('Nonfinite decisions')
        test('lower',g['lb']-x);test('upper',x-g['ub']);binary=g['vtype']==b'B';test('integrality',np.abs(x[...,binary]-np.rint(x[...,binary])))
    def rows(v,g):
        z=v-g['rhs'];test('row',np.where(g['sense']==b'=',abs(z),np.where(g['sense']==b'<',z,-z)))
    try:
        if v is None:
            if enc['frequency_names']!=common['names']:raise ValueError('Wrong frequency axes')
            shared=np.asarray(enc['frequency'],float)
        else:shared=np.array([v[name] for name in common['names']])
        domain(shared,common);combined=common['mat']@shared;profits=[float(shared@common['obj'])];nvar=len(shared);nr=len(combined)
        for g in groups:
            names=g['names'];n=len(g['q']);N=len(names);id_=g['template']
            if v is None:
                item=enc['classes'][id_]
                if item['names']!=names:raise ValueError('Wrong shipment decision axes')
                x=np.asarray(item['values'],float)
                if x.shape==(N,):x=np.broadcast_to(x,(n,N))
                if x.shape!=(n,N):raise ValueError('Wrong decision matrix size')
            else:
                keys=[name.split('[',1) for name in names];x=np.array([[v[p+'['+str(gid)+s[1:]] for p,s in keys] for gid in g['ids']],float);x[:,g['scaled']]/=g['q'][:,None]
            aggregate=np.zeros(N);linked=g['link']@shared
            for first in range(0,n,2048):
                part=x[first:first+2048];domain(part,g);rows((g['local']@part.T).T+linked,g)
                aggregate+=g['qscale'][first:first+2048]@part
            combined+=g['sum']@aggregate;profits.append(float(g['obj']@aggregate));nvar+=n*N;nr+=n*len(g['rhs'])
        rows(combined,common);objective=math.fsum(profits)*scale
        # A complete decision fixes carrier revenue even without a self-report.
        for key in ('objective_value','objective'):
            if sol.get(key) is not None:
                claim=float(sol[key])
                if isinstance(sol[key],bool) or not np.isfinite(claim):raise ValueError('Invalid carrier objective')
                test('normalized_profit',abs(claim-objective)/scale)
        return dict(passed=peak<=1e-6,method='full_order_path_frequency_complementarity_capacity_and_normalized_revenue',variables=nvar,constraints=nr,objective_recomputed=float(objective),max_violation=peak,violations=bad,profit_reporting_scale=scale)
    except (KeyError,IndexError,ValueError,TypeError) as exc:return dict(passed=False,method='full_order_path_frequency_complementarity_capacity_and_normalized_revenue',error=str(exc))

def solve_freight_quotient(raw, source, time_limit=3600):
    """Solve the shared-frequency MILP by exact per-class quantity aggregation."""
    import os
    import time
    import numpy as np

    limit=min(float(time_limit),3600.)
    deadline=min(time.monotonic()+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    common,groups,scale=freight_templates(raw,source)
    # With shared frequencies, all customers in one class have the same
    # cheapest external generalized cost e. Any shipped path active at a lower
    # dual price can instead quote e minus that path's time disutility. This
    # remains in [0,U] and only increases revenue. An active external option
    # already requires the dual to equal e. Thus class members may be summed
    # at e, splitting the class volume across tied paths or the external
    # alternative. The reverse construction divides class flows by quantity.
    ref,units,bound,master=freight_master(raw,groups,scale,source,deadline)
    shared=np.array([ref[name] for name in common['names']])
    result={'frequency_names':common['names'],'frequency':shared.tolist(),'classes':[]}
    local_values=[]
    variables=len(shared);constraints=len(common['rhs'])
    for g,row in zip(groups,units):
        result['classes'].append(dict(names=g['names'],values=row.tolist()))
        local_values.append(float(g['qscale'].sum())*float(g['obj']@row))
        variables+=len(g['ids'])*len(g['names'])
        constraints+=len(g['ids'])*len(g['rhs'])
    import math
    objective=math.fsum([float(common['obj']@shared),*local_values])*scale
    upper=bound*scale
    gap=max(0.,upper-objective)/max(1.,abs(objective))
    if upper < objective-max(1.,abs(objective))*1e-8:
        raise ValueError('Lifted freight incumbent exceeds the master upper bound')
    meta=dict(raw_status=master['raw_status'],actual_counts=dict(variables=master['variables'],constraints=master['constraints']),
              full_source_variables=variables+1,full_source_constraints=constraints+1,
              native_model_scope='Exact Gurobi freight-class master under common frequency decisions and network capacity; full per-booking constraints checked after lifting',
              total_solve_limit_seconds=limit,runtime_seconds=master['runtime_seconds'],aggregate_native_master=master,
              native_objective=master['native_objective'],profit_reporting_scale=scale)
    sol=dict(status='optimal' if master['raw_status']==2 and gap<=1e-8 else 'feasible_not_proven_optimal',
             objective_value=objective,best_bound=upper,mip_gap=gap,freight_decisions=result,solver_metadata=meta)
    sol['validation']=freight_check(raw,sol,source)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def solve_freight_orders(raw,source,time_limit=3600):
    if len(raw['shipment_population']['template'])>=100000:return solve_freight_quotient(raw,source,time_limit)
    import numpy as np,gurobipy as gp,time,os
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));common,groups,scale=freight_templates(raw,source);ref,units,upper,sub=freight_master(raw,groups,scale,source,deadline);G=len(groups);blocks=[[None]*(G+1) for _ in range(G+1)];blocks[0][0]=common['mat'];rhs=[common['rhs']];sense=[common['sense']];lb=[common['lb']];ub=[common['ub']];vt=[common['vtype']];obj=[common['obj']];warm=[np.array([ref[name] for name in common['names']])]
    for k,(g,p) in enumerate(zip(groups,units),1):
        n=len(g['ids']);one=sparse.csr_matrix(np.ones((n,1)));blocks[0][k]=sparse.kron(sparse.csr_matrix(g['qscale'][None,:]),g['sum'],format='csc');blocks[k][0]=sparse.kron(one,g['link'],format='csc');blocks[k][k]=sparse.kron(sparse.eye(n,format='csr'),g['local'],format='csc');rhs.append(np.tile(g['rhs'],n));sense.append(np.tile(g['sense'],n));lb.append(np.tile(g['lb'],n));ub.append(np.tile(g['ub'],n));vt.append(np.tile(g['vtype'],n));obj.append(np.multiply.outer(g['qscale'],g['obj']).ravel());warm.append(np.tile(p,n))
    mat=sparse.bmat(blocks,format='csc');del blocks;cost=np.concatenate(obj);mat=sparse.bmat([[mat,None],[sparse.csr_matrix(cost),sparse.csc_matrix([[-1.]])]],format='csc');nr,nv=mat.shape;rhs=np.r_[np.concatenate(rhs),0.];sense=np.r_[np.concatenate(sense),np.array([b'='])];lb=np.r_[np.concatenate(lb),-gp.GRB.INFINITY];ub=np.r_[np.concatenate(ub),upper+1e-7];vt=np.r_[np.concatenate(vt),np.array([b'C'])];obj=np.zeros(nv);obj[-1]=1;warm=np.concatenate(warm);initial=cost@warm;warm=np.r_[warm,initial];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,modelsense=-1,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.setAttr('Start',warm);m.Params.MIPGap=1e-9
            if upper-initial<1e-5:m.Params.Presolve=0
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.05));m.optimize()
            if not m.SolCount:raise ValueError(f'No native freight order incumbent: {m.Status}')
            point=np.asarray(m.getAttr('X'))[:-1];bound=min(m.ObjBound,upper)*scale;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,returned_native_incumbent=True,native_objective=m.ObjVal,profit_reporting_scale=scale,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,runtime_seconds=m.Runtime,remaining_gurobi_limit=m.Params.TimeLimit,total_solve_limit_seconds=limit,aggregate_native_master=sub)
    length=len(common['names']);out=dict(frequency_names=common['names'],frequency=point[:length].tolist(),classes=[])
    for g in groups:
        shape=len(g['q']),len(g['names']);end=length+shape[0]*shape[1];x=point[length:end].reshape(shape);out['classes'].append(dict(names=g['names'],values=x[0].tolist() if np.all(x==x[0]) else x.tolist()));length=end
    val=float(cost@point)*scale;sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,mip_gap=max(0.,bound-val)/max(1.,abs(val)),freight_decisions=out,solver_metadata=md)
    sol['validation']=freight_check(raw,sol,source)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
def freight_generate(raw,previous,values,rng,orders,design,source,time_limit=3600):
    import numpy as np
    ships=raw['completed_model']['shipments'];G=len(ships)
    if orders<G:raise ValueError('The order count must cover the native shipment classes')
    labels=[k%G for k in range(orders)];rng.shuffle(labels);q=[round(ships[k]['q']*rng.uniform(.20,1.65),6) for k in labels];scale=np.bincount(labels,weights=q,minlength=G)/np.array([s['q'] for s in ships]);scaled=dict(values)
    for k,s in enumerate(ships):
        for j in range(len(s['paths'])):scaled[f'flow[{k},{j}]']*=scale[k]
    calibration=design(raw,previous,scaled,rng);raw['shipment_population']=dict(template=labels,quantity=q,interpretation='Each booking inherits its template path set, time valuation and alternative tariffs; its cargo quantity is sampled independently. All bookings compete for common monthly service capacity.')
    common,groups,report_scale=freight_templates(raw,source);first=np.array([values[k] for k in common['names']]);pre=dict(frequency_names=common['names'],frequency=first.tolist(),classes=[]);profit=first@common['obj']
    for g in groups:
        k=g['template'];names=g['names'];lookup=[name.split('[',1) for name in names];v=np.array([values[p+'['+str(k)+s[1:]] for p,s in lookup]);v[g['scaled']]/=ships[k]['q'];pre['classes'].append(dict(names=names,values=v.tolist()));profit+=float(np.sum(g['qscale'])*(g['obj']@v))
    check=freight_check(raw,dict(freight_decisions=pre,objective_value=float(profit*report_scale)),source)
    if not check['passed']:raise ValueError('Published template reference failed lifted cargo calibration: '+str(check))
    sol=solve_freight_orders(raw,source,time_limit);sol['calibration']=calibration;return sol,dict(regenerated_order_count=orders,source_reference=pre,source_reference_objective=float(profit*report_scale),calibration=calibration,validation_against_final_model=check)
