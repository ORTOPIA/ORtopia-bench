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

"""Vectorized form of the tandem-clinic MILP, preserving the original scenario domains."""
def clinic_parameters(data):
    import numpy as np
    sets,p=data['sets'],data['parameters']
    patients,stations,scenarios=(sets[k] for k in ('K','N','Omega'))
    duration=np.asarray([[[p['delta'][o][k][j] for j in stations] for k in patients] for o in scenarios])
    cw,cl=([p[key][k] for k in patients] for key in ('C_W_k','C_L_k'))
    ci,cr,co,horizon=(np.asarray([p[key][j] for j in stations]) for key in ('C_I_n','C_R_n','C_O_n','T_n'))
    big_m=max(1.,horizon.max()+duration.sum(axis=(1,2)).max())
    return patients,stations,scenarios,duration,np.asarray(cw),np.asarray(cl),ci,cr,co,horizon,big_m

def clinic_layout(sets):
    import numpy as np
    n,j,o=map(len,(sets['K'],sets['N'],sets['Omega']))
    end=0
    indices={}
    for key,shape in [('a',(n,j)),*[(key,(o,n,j)) for key in ('s','r','v','z','y')],('f',(o,j)),('q',(o,))]:
        count=int(np.prod(shape));indices[key]=np.arange(end,end+count,dtype=np.int32).reshape(shape);end+=count
    return indices,end

def clinic_names(sets):
    k,j,o=sets['K'],sets['N'],sets['Omega']
    for person in k:
        for st in j:yield f'a_{person}_{st}'
    for key in ('s','r','v','z','y'):
        for sc in o:
            for person in k:
                for st in j:yield f'{key}_{sc}_{person}_{st}'
    for sc in o:
        for st in j:yield f'f_{sc}_{st}'
    for sc in o:yield f'q_{sc}'

def clinic_cost(params,start,ready,available,finish):
    import numpy as np
    _,_,_,duration,cw,cl,ci,cr,co,horizon,_=params
    return (np.sum((start-ready)*cw[None,:,None],axis=(1,2))+
            np.sum((ready[:,:,1:]-start[:,:,:-1]-duration[:,:,:-1])*cl[None,:,None],axis=(1,2))+
            np.sum((start-available)*ci,axis=(1,2))+
            np.sum((available[:,1:,:]-start[:,:-1,:]-duration[:,:-1,:])*cr,axis=(1,2))+
            np.sum((finish-horizon)*co,axis=1))

def clinic_start(params,indices):
    import numpy as np
    k,j,o,d,*_=params
    planned=(3*np.arange(len(k))[:,None]+3*np.arange(len(j))[None,:]).clip(max=params[-2])
    out={name:np.zeros_like(idx,dtype=float) for name,idx in indices.items()}
    a,s,r,v,z,y,f,q=(out[key] for key in ('a','s','r','v','z','y','f','q'))
    a[:]=planned
    for i in range(len(k)):
        for h in range(len(j)):
            incoming=s[:,i,h-1]+d[:,i,h-1] if h else a[i,h]
            staff=s[:,i-1,h]+d[:,i-1,h] if i else a[i,h]
            r[:,i,h]=np.maximum(incoming,a[i,h]);v[:,i,h]=np.maximum(staff,a[i,h])
            z[:,i,h]=(incoming<=a[i,h]);y[:,i,h]=(staff<=a[i,h]);s[:,i,h]=np.maximum(r[:,i,h],v[:,i,h])
    f[:]=np.maximum(params[-2],s[:,-1]+d[:,-1]);q[:]=clinic_cost(params,s,r,v,f)
    return np.concatenate([a.ravel() for a in out.values()])

def check_clinic(data,candidate,tol=1e-5):
    import numpy as np
    layout,n=clinic_layout(data['sets']);params=clinic_parameters(data);names=candidate['decision_values']
    if len(names)!=n:raise ValueError('Incomplete schedule')
    vector=np.fromiter((names[key] for key in clinic_names(data['sets'])),dtype=float,count=n)
    if not np.isfinite(vector).all():raise ValueError('Nonfinite schedule')
    a,s,r,v,z,y,f,q=(vector[layout[key]] for key in ('a','s','r','v','z','y','f','q'))
    _,_,_,d,_,_,_,_,_,horizon,M=params
    residuals={}
    def maximum(key,array):residuals[key]=max(0.,float(np.max(array,initial=0.)))
    maximum('domain',-vector);maximum('appointment_horizon',a-horizon)
    maximum('z_binary',np.minimum(abs(z),abs(z-1)));maximum('y_binary',np.minimum(abs(y),abs(y-1)))
    maximum('start_after_ready',r-s);maximum('start_after_available',v-s)
    maximum('first_station',abs(r[:,:,0]-a[:,0]));maximum('first_patient',abs(v[:,0,:]-a[0,:]))
    for name,out,planned,prev,select in (
        ('patient',r[:,:,1:],a[:,1:],s[:,:,:-1]+d[:,:,:-1],z[:,:,1:]),
        ('station',v[:,1:,:],a[1:,:],s[:,:-1,:]+d[:,:-1,:],y[:,1:,:])):
        maximum(name+'_lower',np.maximum(planned,prev)-out)
        maximum(name+'_upper',out-np.minimum(planned+M*(1-select),prev+M*select))
    maximum('finish',np.maximum(horizon,s[:,-1]+d[:,-1])-f)
    maximum('patient_order',a[:-1]-a[1:]);maximum('station_order',a[:,:-1]-a[:,1:])
    maximum('origin',abs(a[0,0]));maximum('scenario_cost',abs(clinic_cost(params,s,r,v,f)-q))
    objective=float(q.mean());maximum('objective',abs(candidate.get('objective_value',candidate.get('objective',objective))-objective))
    o,k,j=d.shape
    rows=o*(2*k*j+k+4*k*(j-1)+j+4*(k-1)*j+2*j+1)+(k-1)*j+k*(j-1)+1
    return dict(passed=max(residuals.values())<=tol,variables=n,constraints=rows,objective_recomputed=objective,residuals=residuals,method='all_tandem_clinic_rows_11_to_26')

def clinic_matrix(data,params,idx,n,chunks=None):
    import numpy as np
    from scipy.sparse import coo_matrix
    a,s,r,v,z,y,f,q=(idx[key] for key in ('a','s','r','v','z','y','f','q'))
    _,_,_,d,cw,cl,ci,cr,co,horizon,M=params
    rr=[];cc=[];vv=[];right=[];senses=[];rownum=0
    def term(row,col,val):
        ri,ci,vs=np.broadcast_arrays(row,col,val)
        rr.append(ri.astype(np.int32,copy=False).ravel());cc.append(ci.astype(np.int32,copy=False).ravel());vv.append(vs.astype(float,copy=False).ravel())
    def group(shape,sense,rhs,*terms):
        nonlocal rownum
        nr=int(np.prod(shape));row=np.arange(rownum,rownum+nr,dtype=np.int32).reshape(shape);rownum+=nr
        right.append(np.broadcast_to(rhs,shape).astype(float).ravel());senses.append(np.full(nr,sense))
        for col,val in terms:term(row,col,val)
        return row
    group(s.shape,b'<',0,(r,1),(s,-1));group(s.shape,b'<',0,(v,1),(s,-1))
    group(r[:,:,0].shape,b'=',0,(r[:,:,0],1),(a[:,0],-1))
    group(v[:,0,:].shape,b'=',0,(v[:,0,:],1),(a[0,:],-1))
    for out,planned,prev,dt,select in ((r[:,:,1:],a[:,1:],s[:,:,:-1],d[:,:,:-1],z[:,:,1:]),
                                      (v[:,1:,:],a[1:,:],s[:,:-1,:],d[:,:-1,:],y[:,1:,:])):
        group(out.shape,b'<',0,(planned,1),(out,-1));group(out.shape,b'<',-dt,(prev,1),(out,-1))
        group(out.shape,b'<',M,(out,1),(planned,-1),(select,M));group(out.shape,b'<',dt,(out,1),(prev,-1),(select,-M))
    group(f.shape,b'<',-horizon,(f,-1));group(f.shape,b'<',-d[:,-1],(s[:,-1],1),(f,-1))
    group(a[1:].shape,b'<',0,(a[:-1],1),(a[1:],-1));group(a[:,1:].shape,b'<',0,(a[:,:-1],1),(a[:,1:],-1))
    group((1,),b'=',0,(a[0,0],1))
    if chunks is None:
        constant=-(d[:,:,:-1]*cl[None,:,None]).sum((1,2))-(d[:,:-1,:]*cr).sum((1,2))-co@horizon
        row=group(q.shape,b'=',constant,(q,1))
        for col,coef in [(s,-cw[None,:,None]-ci),(r,cw[None,:,None]),(v,ci),
                         (r[:,:,1:],-cl[None,:,None]),(s[:,:,:-1],cl[None,:,None]),
                         (v[:,1:,:],-cr),(s[:,:-1,:],cr)]:
            term(row[:,None,None],col,coef)
        term(row[:,None],f,-co)
    else:
        block,aux=chunks;constant=-(d[:,:,:-1]*cl[None,:,None]).sum(axis=2);constant[:,1:]-=(d[:,:-1,:]*cr).sum(axis=2)
        starts=np.r_[0,np.flatnonzero(block[1:]!=block[:-1])+1];constant=np.add.reduceat(constant,starts,axis=1)
        row=group(aux.shape,b'=',constant,(aux,1));patient_row=row[:,block,None]
        for col,coef,rix in [(s,-cw[None,:,None]-ci,patient_row),(r,cw[None,:,None],patient_row),(v,ci,patient_row),
                            (r[:,:,1:],-cl[None,:,None],patient_row),(s[:,:,:-1],cl[None,:,None],patient_row),
                            (v[:,1:,:],-cr,patient_row[:,1:]),(s[:,:-1,:],cr,patient_row[:,1:])]:term(rix,col,coef)
        total=group(q.shape,b'=',-co@horizon,(q,1));term(total[:,None],aux,-1);term(total[:,None],f,-co)
        n+=aux.size
    mat=coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rownum,n)).tocsc()
    mat.eliminate_zeros()
    return mat,np.concatenate(right),np.concatenate(senses)

def clinic_policy(params,indices,plan):
    import numpy as np
    _,_,_,d,_,_,_,_,_,h,_=params;no,n,nj=d.shape
    out={name:np.zeros_like(idx,dtype=float) for name,idx in indices.items()};a,s,r,v,z,y,f,q=(out[key] for key in ('a','s','r','v','z','y','f','q'));a[:]=plan
    for j in range(nj):
        incoming=a[:,j][None,:] if j==0 else s[:,:,j-1]+d[:,:,j-1];r[:,:,j]=np.maximum(incoming,a[:,j]);sum_d=np.zeros((no,n));sum_d[:,1:]=d[:,:-1,j].cumsum(axis=1);s[:,:,j]=sum_d+np.maximum.accumulate(r[:,:,j]-sum_d,axis=1)
        staff=np.empty_like(sum_d);staff[:,0]=a[0,j];staff[:,1:]=s[:,:-1,j]+d[:,:-1,j];v[:,:,j]=np.maximum(a[:,j],staff);z[:,:,j]=incoming<=a[:,j];y[:,:,j]=staff<=a[:,j]
    f[:]=np.maximum(h,s[:,-1]+d[:,-1]);q[:]=clinic_cost(params,s,r,v,f);return np.concatenate([a.ravel() for a in out.values()])

def clinic_common_plan(params,indices):
    import numpy as np
    patients,stations,_,d,cw,cl,ci,cr,co,h,_=params;n=len(patients);nj=len(stations)
    seed=clinic_policy(params,indices,np.minimum(3*np.arange(n)[:,None]+3*np.arange(nj),h));base=clinic_policy(params,indices,np.zeros((n,nj)))[indices['s']];best=seed;obj=float(best[indices['q']].mean());initial=obj
    mean=d.mean(axis=0);mid=np.vstack((np.zeros(nj),mean[:-1].cumsum(axis=0)));mid=np.maximum.accumulate(mid,axis=1)
    for q in (0.,.1,.25,.5,.75,.9,1.):
        target=np.quantile(base,q,axis=0)
        for blend in (0.,.5,1.):
            for buffer in (0.,2.,8.):
                planned=np.minimum(h,np.maximum(0.,target*(1-blend)+mid*blend-buffer));planned=np.maximum.accumulate(planned,axis=1);v=clinic_policy(params,indices,planned);cost=float(v[indices['q']].mean());
                if cost<obj:best=v;obj=cost
    # A patient's first-station waiting is at least the earliest possible
    # departure beyond the appointment horizon; shared staff also impose overtime.
    first=np.maximum(0.,base[:,:,0]-h[0]);lower=(first*cw).sum(axis=1)
    if nj==2:
        early=np.maximum(0.,base[:,:,1]-h[1]);late=np.maximum(first,base[:,:,1]-h[0]-d[:,:,0]);lower=(np.minimum(first+early,late)*cw).sum(axis=1)
    lower+=np.maximum(0.,base[:,-1]+d[:,-1]-h)@co
    if any(np.min(cost)<0 for cost in (cw,cl,ci,cr,co)):lower.fill(0.)
    return best,dict(method='earliest possible FCFS recourse and common appointment horizons bound total unavoidable patient waiting and final-station overtime',lower_bound=float(lower.mean()*(1-1.e-10)),generator_witness_objective=initial,selected_common_schedule_objective=obj,scenarios=len(lower),lower_by_scenario=(lower*(1-1.e-10)).tolist())

def clinic_subtotals(params,indices,initial):
    import numpy as np
    _,_,_,d,cw,cl,ci,cr,_,_,_=params;s=initial[indices['s']];r=initial[indices['r']];v=initial[indices['v']];raw=((s-r)*cw[None,:,None]+(s-v)*ci).sum(axis=2);raw+=((r[:,:,1:]-s[:,:,:-1]-d[:,:,:-1])*cl[None,:,None]).sum(axis=2);raw[:,1:]+=((v[:,1:,:]-s[:,:-1,:]-d[:,:-1,:])*cr).sum(axis=2)
    block=np.arange(d.shape[1],dtype=np.int32)//64;values=np.add.reduceat(raw,np.arange(0,d.shape[1],64),axis=1);ids=np.arange(len(initial),len(initial)+values.size,dtype=np.int32).reshape(values.shape);return (block,ids),values.ravel()

def solve_clinic(data):
    import time,os
    import numpy as np
    import gurobipy as gp
    now=time.monotonic()
    deadline=min(now+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    params=clinic_parameters(data);indices,n=clinic_layout(data['sets'])
    ini,proof=clinic_common_plan(params,indices);chunks,subtotals=clinic_subtotals(params,indices,ini);matrix,rhs,sense=clinic_matrix(data,params,indices,n,chunks);ini=np.r_[ini,subtotals];n=matrix.shape[1]
    ub=np.full(n,gp.GRB.INFINITY);ub[indices['a']]=params[-2];types=np.full(n,b'C');lower=np.zeros(n);lower[indices['q']]=proof['lower_by_scenario']
    types[indices['z']]=b'B';types[indices['y']]=b'B'
    cost=np.zeros(n);cost[indices['q']]=1/len(params[2]);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=n,numconstrs=len(rhs),sense=sense,rhs=rhs,obj=cost,vtype=types,ub=ub,lb=lower,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
            del matrix
            m.setAttr('Start',ini)
            # Reserve the last 30 seconds for exporting and checking the million-variable vector.
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-30)
            m.optimize()
            x=np.asarray(m.getAttr('X')) if m.SolCount else ini
            status=m.Status
            bound=max(proof['lower_bound'],m.ObjBound) if abs(m.ObjBound)<gp.GRB.INFINITY else proof['lower_bound']
            metadata=dict(raw_status=status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,native_incumbents=m.SolCount,
                          host_memory=mem,peak_allocated_GB=m.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=m.Params.TimeLimit,runtime_seconds=m.Runtime)
    data_values={key:(int(v) if v==int(v) else float(v)) for key,v in zip(clinic_names(data['sets']),x)}
    objective=float(x[indices['q']].mean())
    sol=dict(status='optimal' if status==2 else 'feasible_not_proven_optimal',decision_values=data_values,objective_value=objective,best_bound=bound,solver_metadata=metadata,independent_bound=proof,mip_gap=abs(objective-bound)/max(1.,abs(objective)))
    sol['validation']=check_clinic(data,sol)
    if not sol['validation']['passed']:
        # The reference point is replayed in the original model if the numerical incumbent violates a physical row.
        sol.update(status='feasible_not_proven_optimal',decision_values={key:(int(v) if v==int(v) else float(v)) for key,v in zip(clinic_names(data['sets']),ini)},objective_value=float(ini[indices['q']].mean()),source_of_feasible_schedule='shared schedule optimized over sampled service times with exact clinical recourse')
        sol['validation']=check_clinic(data,sol)
        x=ini
    elif not metadata['native_incumbents']:sol['source_of_feasible_schedule']='shared schedule optimized over sampled service times with exact clinical recourse'
    sol['mip_gap']=abs(sol['objective_value']-bound)/max(1.,abs(sol['objective_value']))
    patients,stations,scenarios=params[:3]
    def appointments(matrix):
        return {k:dict(zip(stations,map(float,row))) for k,row in zip(patients,matrix)}
    results={}
    for i,sc in enumerate(scenarios):
        results[sc]={name:appointments(x[indices[field][i]]) for name,field in
                     [('start_times','s'),('ready_times','r'),('available_times','v')]}
        results[sc]['finish_times']=dict(zip(stations,map(float,x[indices['f'][i]])))
    sol.update(patients=patients,stations=stations,scenarios=scenarios,
               appointment_schedule=appointments(x[indices['a']]),scenario_results=results,
               scenario_costs=dict(zip(scenarios,map(float,x[indices['q']]))),
               solve_time_seconds=time.monotonic()-now,verification=sol['validation'])
    return sol
