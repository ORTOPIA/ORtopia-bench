"""Full decision arrays and independent checks for the all-attendance appointment MILP."""
def appointment_layout(n):
    m=n+1
    return {'U':(1,), 'A':(m,), 'Delta':(m,m), 'sigma':(m,), 'Cbar':(m,m),
            'pi':(n,n),'lambda':(m,n,n),'w':(m,n,n),'pi_c':(m,n,m),'gamma':(m,n,m),
            'z':(m,n),'alpha':(n,n),'p':(n,n,n)}

def appointment_keys(key,shape):
    from itertools import product
    if key=='U':
        yield 'U'
        return
    grids=[range(1,n+1) for n in shape]
    if key=='Cbar':grids[-1]=range(shape[-1])
    for pos in product(*grids):yield key+'_'+'_'.join(map(str,pos))

def appointment_params(data):
    import numpy as np
    n=data['n'];m=n+1
    if type(n)!=int or n<1 or data['k']!=n:raise ValueError('All-attendance formulation requires k=n')
    price,duration,wait=(np.array([float(data[key][str(i)]) for i in range(1,end+1)]) for key,end in [('c_i',m),('bar_p_j',n),('W_j',n)])
    L=float(data['L']);M=float(data['M']);co=float(data['c_o'])
    if not all(np.isfinite(v).all() and np.min(v)>=0 for v in (price,duration,wait,np.asarray([L,M,co]))) or M==0:raise ValueError('Invalid appointment parameters')
    return n,m,price,duration,wait,L,M,co

def check_appointments(data,candidate,tol=1e-5):
    import numpy as np
    n,m,price,duration,wait,L,M,co=appointment_params(data)
    layout=appointment_layout(n);named=candidate['decision_values'];count=sum(int(np.prod(v)) for v in layout.values())
    if len(named)!=count:raise ValueError('Missing or extra appointment decisions')
    arr={k:np.fromiter((named[x] for x in appointment_keys(k,shape)),dtype=float,count=int(np.prod(shape))).reshape(shape) for k,shape in layout.items()}
    if not all(np.isfinite(x).all() for x in arr.values()):raise ValueError('Nonfinite appointment decision')
    res={};rows=0
    def residual(name,values):
        nonlocal rows
        a=np.asarray(values);rows+=a.size;res[name]=max(res.get(name,0.),float(a.max(initial=0)))
    for key in ('pi','lambda','w','pi_c','gamma','z'):
        values=arr[key]
        res[key+'_binary']=float(np.minimum(abs(values),abs(1-values)).max())
    res['nonnegative']=max(0.,max(-v.min() for key,v in arr.items() if key!='U'))
    U,A,D,sigma,C,pi,lam,w,pc,g,z,alpha,p=(arr[k] for k in layout)
    chosen=lam.sum(axis=1);work=lam@duration
    residual('objective_rows',(np.tril(D*price,k=0)[:,1:]).sum(axis=1)+co*sigma-U)
    residual('A1',abs(A[0]));residual('A_end',abs(A[-1]-L));residual('C0',abs(C[:,0]))
    residual('idle',A-C-D)
    for k,v in [('start_lower',A[:-1]+work-C[:,1:]),('queue_lower',C[:,:-1]+work-C[:,1:]),
                ('start_upper',C[:,1:]-A[:-1]-work-M*z),('queue_upper',C[:,1:]-C[:,:-1]-work-M*(1-z))]:
        residual(k,v)
    residual('overtime',A[:-1]+np.diag(np.cumsum(work[:,::-1],axis=1)[:,::-1])-L-sigma[:-1])
    residual('attendance_link',lam-pi);residual('k',abs(chosen.sum(axis=1)-n))
    a,b=np.triu_indices(n);residual('late_attendance',abs(lam.sum(axis=2)[a,b]-1))
    residual('select_diff',chosen[:,None,:]-chosen[:,:,None]-w)
    residual('select_upper1',w+chosen[:,:,None]-1);residual('select_upper2',w-chosen[:,None,:])
    priced=(pc@price)*duration
    residual('lost_value',priced[:,None,:]-priced[:,:,None]-M*(1-w))
    residual('positive_gap',g[:,:,:n]-M*D[:,None,:n])
    prefix=np.column_stack([np.zeros(m),np.cumsum(D,axis=1)])
    residual('next_gap',prefix[:,b]-prefix[:,a]-L*(1-g[:,a,b]))
    indices=np.arange(n)[:,None];end=np.arange(m)[None,:]
    residual('no_prior_gap',abs((g*(end<indices)).sum(axis=2)))
    residual('some_next_gap',abs((g*(end>=indices)).sum(axis=2)-1))
    # Evaluate all (label,position,patient,breakpoint) links even for zero pi choices.
    for label in range(m):
        residual('assignment_to_breakpoint',pi[:,:,None]+g[label,:,None,:]-1-pc[label,None,:,:])
    scheduled=pi@duration;source=np.r_[0.,np.cumsum(scheduled)]
    l,i=np.triu_indices(n,k=1)
    residual('wait_bound',A[l]+source[i]-source[l]-A[i]-(pi@wait)[i])
    residual('cover',scheduled[None,None,:]-alpha[:,:,None]-p)
    residual('assign_positions',abs(pi.sum(axis=1)-1));residual('assign_patients',abs(pi.sum(axis=0)-1))
    residual('breakpoint_partition',abs(pc.sum(axis=2)-1))
    value=float(U[0])
    res['objective']=abs(value-float(candidate.get('objective',candidate.get('objective_value',value))))
    return dict(passed=max(res.values())<=tol,variables=count,constraints=rows,objective_recomputed=value,residuals=res,method='all_full_attendance_MILP_rows_58_78')

def solve_appointments(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    begin=time.monotonic();deadline=min(begin+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    n,m,price,duration,wait,L,M,co=appointment_params(data)
    slack=L-duration.sum()
    if slack<1/M or M<max(L,price.max()*duration.max()):raise ValueError('The fixed-M thresholds do not permit this exact reduction')
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.start()
        with gp.Model(env=env) as model:
            # All patients attend every label. Any complete order consumes the same service time.
            gaps=model.addMVar(n,obj=price[1:],name='idle')
            model.addConstr(gaps.sum()==slack)
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Idle allocation LP did not return an optimum')
            allocation=np.r_[0.,gaps.X];objective=float(model.ObjVal)
            actual=dict(variables=model.NumVars,constraints=model.NumConstrs)
    which=np.flatnonzero(allocation>1e-7)
    if len(which)!=1:raise ArithmeticError('Expected one basic idle interval')
    cut=int(which[0]);order=np.argsort(duration,kind='stable');layout=appointment_layout(n)
    arrays={key:np.zeros(shape,dtype=(float if key in ('U','A','Cbar','Delta','alpha') else np.int8)) for key,shape in layout.items()}
    U,A,D,sigma,C,pi,lam,w,pc,g,z,alpha,p=(arrays[key] for key in layout)
    U[:]=objective;A[:]=np.r_[0.,np.cumsum(duration[order])]+np.cumsum(allocation);A[-1]=L
    D[:]=allocation;C[:,1:]=A[:-1]+duration[order];pi[np.arange(n),order]=1;lam[:]=pi
    next_gap=np.where(np.arange(n)<=cut,cut,n)
    g[:,np.arange(n),next_gap]=1;pc[:,order,next_gap]=1;alpha[:]=duration.max()
    named={}
    for key,array in arrays.items():named.update(zip(appointment_keys(key,array.shape),array.ravel().tolist()))
    res=dict(status='optimal',decision_values=named,objective=objective,best_bound=float(price[1:].min()*slack),mip_gap=0.,U=objective,
             A_i={str(i+1):v for i,v in enumerate(A.tolist())},pi_ij={f'{i+1},{j+1}':int(pi[i,j]) for i in range(n) for j in range(n)},
             lambda_i_star_i_j={f'{h+1},{i+1},{j+1}':int(lam[h,i,j]) for h in range(m) for i in range(n) for j in range(n)},
             sigma_i_star={str(i+1):int(v) for i,v in enumerate(sigma)},
             solver_metadata=dict(optimization_method='exact full-attendance idle-allocation LP with full MIP recovery',actual_counts=actual,raw_status=2,total_solve_limit_seconds=3600),
             optimality_certificate='The last label incurs every idle interval. Their sum is at least session length minus total service time. The schedule places all required idle time at a least-cost interval and attains that lower bound.')
    res['validation']=check_appointments(data,res)
    if not res['validation']['passed']:raise ArithmeticError(res['validation'])
    res['solve_time_seconds']=time.monotonic()-begin
    return res
