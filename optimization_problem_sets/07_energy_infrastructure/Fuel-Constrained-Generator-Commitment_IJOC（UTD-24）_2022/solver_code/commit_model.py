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

def commitment_data(data):
    import numpy as np
    t=data['sets']['periods'];n=len(t);p=data['parameters'];init=data['initial_conditions']
    if t != list(range(1,n+1)) or p['minimum_up_time_L']!=2 or p['minimum_down_time_ell']!=2:
        raise ValueError('Expected consecutive periods and the calibrated two-period minimum times')
    spec=p['f_t'];bp=np.asarray(spec['breakpoints_MW']['1'],dtype=float)
    if len(bp)<2 or np.any(np.diff(bp)<=0) or bp[0]!=0 or bp[-1]<p['C_upper']:
        raise ValueError('Invalid generation-cost breakpoints')
    for pts in spec['breakpoints_MW'].values():
        if pts!=spec['breakpoints_MW']['1']:raise ValueError('The shared-grid storage layout requires identical breakpoints')
    keys=list(map(str,t));cost=np.asarray([spec['values'][k] for k in keys])*float(data['period_length'])
    idle=np.array([p['c_t'][k] for k in keys]);revenue=np.array([p['xi_t'][k] for k in keys])
    if cost.shape!=(n,len(bp)) or not all(np.isfinite(v).all() for v in (idle,revenue,bp,cost)):raise ValueError('Nonfinite or missing generation-cost data')
    return n,p,init,bp,cost,idle,revenue
def interpolate_cost(bp,cost,output):
    import numpy as np
    idx=np.clip(np.searchsorted(bp,output,side='right')-1,0,len(bp)-2)
    t=np.arange(len(output));fraction=(output-bp[idx])/(bp[idx+1]-bp[idx])
    return cost[t,idx]+fraction*(cost[t,idx+1]-cost[t,idx])
def check_commitment(data,candidate,tolerance=1e-5):
    import numpy as np
    n,p,init,bp,cost,idle,revenue=commitment_data(data);v=candidate['decision_values']
    if len(v)!=4*n:raise ValueError('Expected every commitment, startup, dispatch and cost decision')
    y,u,x,f=(np.fromiter((v[f'{k}_{j}'] for j in range(1,n+1)),dtype=float,count=n) for k in ('y','u','x','f_cost'))
    if not all(np.isfinite(a).all() for a in (y,u,x,f)):raise ValueError('Nonfinite power decision')
    y0=init['initial_on'];x0=init['initial_generation'];py=np.r_[y0,y[:-1]];px=np.r_[x0,x[:-1]];u2=u+np.r_[0,u[:-1]]
    y2=np.r_[y0,y0,y[:-2]][:n];r=p['V_ramp'];v0=p['V_startup_shutdown']
    residuals={}
    for name,arr in [('binary_on',np.minimum(abs(y),abs(y-1))),('binary_start',np.minimum(abs(u),abs(u-1))),('nonnegative',max(-x.min(),-f.min())),
                     ('1b',u2-y),('1c',u2+y2-1),('1d',y-py-u),('1e',p['C_lower']*y-x),('1f',x-p['C_upper']*y),
                     ('1g',x-px-r*py-v0*(1-py)),('1h',px-x-r*y-v0*(1-y)),('1i',x.sum()-p['fuel_supply_Q']),
                     ('period_cost',abs(f-interpolate_cost(bp,cost,x)))]:
        residuals[name]=max(0.,float(np.max(arr)))
    objective=float(f.sum()+idle@y+p['startup_cost']*u.sum()+p['shutdown_cost']*((py-y+u).sum())-revenue@x)
    claim=candidate.get('objective_value',candidate.get('objective',objective))
    return dict(passed=bool(max(residuals.values())<=tolerance and abs(claim-objective)<=max(tolerance,1e-9*abs(objective))),
                method='fuel_commitment_period_checks',variables=4*n,linear_constraints=7*n+1,general_constraints=n,
                residuals=residuals,objective_recomputed=objective)
def commitment_fuel_bound(p,bp,cost,idle,revenue):
    """Lagrangian lower bound from a common fuel price, retaining all one-period costs."""
    import numpy as np
    if min(p['shutdown_cost'],p['startup_cost'])<0:raise ValueError('Negative transition charge')
    n=len(idle);lo,hi=p['C_lower'],p['C_upper'];Q=p['fuel_supply_Q']
    power=np.r_[lo,bp[(bp>lo)&(bp<hi)],hi]
    output=np.r_[0.,power]
    net=np.empty((n,len(output)))
    net[:,0]=cost[:,0]
    for j,rate in enumerate(power,1):
        net[:,j]=interpolate_cost(bp,cost,np.full(n,rate))+idle-revenue*rate
    def evaluate(price):
        values=net+price*output
        j=np.argmin(values,axis=1)
        return float(values[np.arange(n),j].sum()-price*Q),float(output[j].sum())
    # The minimum of each piecewise-linear period function is attained at an endpoint.
    # All other time couplings are relaxed. Any nonnegative price therefore gives a valid bound.
    a=0.;b=max(1.,float(np.max((net[:,[0]]-net[:,1:])/power)))+1.
    bound,dispatch=evaluate(a);best_price=a
    if dispatch>Q:
        for _ in range(40):
            m=(a+b)/2;value,dispatch=evaluate(m)
            if value>bound:bound,best_price=value,m
            if dispatch>Q:a=m
            else:b=m
    # Account for floating-point reduction errors and keep the bound conservative.
    slack=2e-12*np.abs(net).max(axis=1).sum()+2.e-12*(abs(bound)+best_price*Q+1)
    return dict(lower_bound=float(bound-slack),fuel_price=best_price,roundoff_allowance=float(slack),method='relax interperiod, commitment transition and ramp constraints; dualize the single shared fuel limit')


def solve_commitment(data):
    import time
    started=time.monotonic()
    import os
    deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    import gurobipy as gp
    import numpy as np
    from scipy import sparse
    n,p,init,bp,cost,idle,revenue=commitment_data(data)
    I=sparse.eye(n,format='csc');P=sparse.eye(n,k=-1,format='csc');P2=sparse.eye(n,k=-2,format='csc')
    zero=sparse.csc_matrix((n,n));r=p['V_ramp'];v0=p['V_startup_shutdown'];y0=init['initial_on'];x0=init['initial_generation']
    blocks=[[-I,I+P,None,zero],[P2,I+P,None,None],[I-P,-I,None,None],[p['C_lower']*I,None,-I,None],[-p['C_upper']*I,None,I,None],
            [-(r-v0)*P,None,I-P,None],[-(r-v0)*I,None,P-I,None]]
    matrix=sparse.bmat(blocks,format='csc')
    total=sparse.csr_matrix((np.ones(n),(np.zeros(n,dtype=int),np.arange(2*n,3*n))),shape=(1,4*n))
    matrix=sparse.vstack([matrix,total],format='csc');matrix.eliminate_zeros()
    rhs=np.concatenate([np.full(n,k,dtype=float) for k in (0,1,0,0,0,v0,v0)])
    rhs[n:n+2]-=y0;rhs[2*n]+=y0;rhs[5*n]+=x0+(r-v0)*y0;rhs[6*n]-=x0;rhs=np.append(rhs,p['fuel_supply_Q'])
    obj=np.r_[idle,np.full(n,p['startup_cost']+p['shutdown_cost']),-revenue,np.ones(n)];obj[n-1]-=p['shutdown_cost']
    lower=commitment_fuel_bound(p,bp,cost,idle,revenue)
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.setParam('TimeLimit',3600)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=4*n,numconstrs=7*n+1,obj=obj,objcon=p['shutdown_cost']*y0,vtype=np.r_[np.full(2*n,b'B'),np.full(2*n,b'C')],rhs=rhs,sense=np.full(7*n+1,b'<'),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,blocks
            variables=model.getVars();points=bp.tolist()
            for j,curve in enumerate(cost):
                model.addGenConstrPWL(variables[2*n+j],variables[3*n+j],points,curve.tolist())
            model.update()
            start=None
            avg=np.nextafter(min(p['fuel_supply_Q']/n,p['C_upper']),0.)
            if y0==1 and p['C_lower']<=avg<=p['C_upper'] and abs(avg-x0)<=r:
                x=np.full(n,avg);f=interpolate_cost(bp,cost,x)
                # A fuel-neutral reallocation toward higher net revenue improves
                # the original feasible dispatch before handing the full MILP to Gurobi.
                seg=int(np.clip(np.searchsorted(bp,avg,side='right')-1,0,len(bp)-2))
                slope=(cost[:,seg+1]-cost[:,seg])/(bp[seg+1]-bp[seg])
                change=revenue-slope;change[0]=0.;change[1:]-=np.mean(change[1:])
                room=[1.]
                if np.any(change>0):room.append((p['C_upper']-avg)/np.max(change))
                if np.any(change<0):room.append((avg-p['C_lower'])/-np.min(change))
                swing=float(np.max(np.abs(np.diff(change)),initial=0))
                if swing:room.append(r/swing)
                step=max(0.,min(room))*(1-1e-12);score=float(f.sum()-revenue@x)
                for fraction in (.25,.5,.75,1.):
                    trial=avg+fraction*step*change
                    trial_cost=interpolate_cost(bp,cost,trial)
                    value=float(trial_cost.sum()-revenue@trial)
                    if value<score:score,x,f=value,trial,trial_cost
                start=np.stack([np.ones(n),np.zeros(n),x,f])
                model.setAttr('Start',variables,start.ravel())
                del x,f
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-35)
            model.optimize()
            native=bool(model.SolCount)
            if not native and start is None:raise RuntimeError(f'Gurobi returned {model.Status} without a feasible commitment')
            values=np.asarray(model.getAttr('X')).reshape(4,n) if native else start
            objective=model.ObjVal if native else float(obj@start.ravel()+p['shutdown_cost']*y0)
            named={f'{key}_{j}':float(v) for key,group in zip(('y','u','x','f_cost'),values) for j,v in enumerate(group,1)}
            result=dict(status='optimal' if model.Status==gp.GRB.OPTIMAL else 'feasible_not_proven_optimal',decision_values=named,objective_value=objective,
                        solver_metadata=dict(returned_native_incumbent=native,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs),rows=model.NumConstrs,general_constraints=model.NumGenConstrs,nonzeros_in_linear_rows=model.NumNZs,raw_status=model.Status,runtime_seconds=model.Runtime,host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,elapsed_seconds=time.monotonic()-started))
            if not native:result['source_of_feasible_schedule']='fuel-neutral improvement of the all-on feasible schedule'
            result['independent_bound']=lower;result['best_bound']=lower['lower_bound']
            if abs(model.ObjBound)<gp.GRB.INFINITY:result['best_bound']=max(result['best_bound'],model.ObjBound)
            result['mip_gap']=abs(objective-result['best_bound'])/max(1e-12,abs(objective))
            result['validation']=check_commitment(data,result);return result
