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

"""Explicit sparse scenario epigraph LP and a four-variable master used to start the native LP."""
def project_market_data(n, rng):
    if n < 6:
        raise ValueError("At least six projects are required for overlapping risks")
    m=(n+2)//3
    data=dict(epigraph_encoding="pcg64_sparse_shared_projects_v1",num_items=n,num_scenarios=m,
        seed=rng.getrandbits(63),anchor_project=rng.randrange(n),d=rng.randint(32,96),theta=1.0)
    return data,dict(budget_anchor_project=data["anchor_project"]),dict(direct_resource_allocations=n,
        cuts_per_scenario=3,projects_per_scenario=4,shared_budget_count=1)


def project_market_arrays(data):
    import numpy as np
    n,m=data["num_items"],data["num_scenarios"]
    anchor=data["anchor_project"]
    if n<6 or m!=(n+2)//3 or not 0<=anchor<n or data["d"]<=0 or data["theta"]<=0:
        raise ValueError("Invalid shared project market")
    rng=np.random.Generator(np.random.PCG64(data["seed"]))
    # Costs share dyadic units across a market. Each risk covers four projects,
    # including the first project of the next group around the ring.
    c=rng.integers(64,193,size=n).astype(float)/128
    c[anchor]=1
    j=((3*np.arange(m,dtype=np.int32))[:,None]+np.arange(4,dtype=np.int32))%n
    slopes=rng.integers(2,17,size=(m,3,4)).astype(float)/32
    beta=rng.integers(-3,4,size=(m,3)).astype(float)/16
    beta[:,0]=0
    u=rng.integers(2,10,size=(m,4)).astype(float)/8
    centre=rng.integers(1,10,size=m).astype(float)/8
    gaps=rng.integers(1,6,size=(m,2)).astype(float)/8
    w=np.zeros(n);w[anchor]=data["d"]/c[anchor]
    # The signed diagonal tau8-tau7 sum fixes each cut's intercept.
    level=np.column_stack((centre,centre-gaps[:,0],centre-gaps[:,1]))
    correction=level-np.einsum("ski,si->sk",slopes,w[j]-u)
    offset=correction-np.einsum("ski,si->sk",slopes,u)
    discount=rng.integers(1,17,size=n).astype(float)/256
    discount[anchor]=0
    b=2*c-discount+np.bincount(j.ravel(),weights=slopes[:,0,:].ravel(),minlength=n)
    return j,slopes,beta,offset,c,b,w


def project_losses(fields, x, beta):
    import numpy as np
    j,slopes,coeff,offset,*_=fields
    return np.einsum("ski,si->sk",slopes,x[j])+coeff*beta+offset


def check_project_market(data, result, tolerance=1e-5):
    import numpy as np
    n,m=data["num_items"],data["num_scenarios"]
    v=result.get("decision_values",result.get("variables"))
    if not isinstance(v,dict) or len(v)!=n+m+1:
        raise ValueError("Every project, budget-risk and scenario coordinate is required")
    x=np.fromiter((v[f"x[{i}]"] for i in range(n)),float,count=n)
    beta=float(v["beta_v"])
    rho=np.fromiter((v[f"rho[{s}]"] for s in range(m)),float,count=m)
    if not (np.isfinite(x).all() and np.isfinite(rho).all() and np.isfinite(beta)):
        raise ValueError("Nonfinite project allocation or objective")
    fields=project_market_arrays(data); c,b=fields[4:6]
    expected=float(-b@x+data["theta"]*beta+rho.sum())
    obj=float(result.get("objective_value",result.get("objective",expected)))
    if not np.isfinite(obj):raise ValueError("Nonfinite objective")
    errors=dict(budget=abs(float(c@x)-data["d"]),nonnegative=max(0.,-float(x.min()),-beta),
                epigraph=max(0.,float(np.max(project_losses(fields,x,beta)-rho[:,None]))),objective=abs(expected-obj))
    return dict(passed=max(errors.values())<=tolerance,objective_recomputed=expected,residuals=errors,
                variables=n+1+m,constraints=1+3*m,method="original budget and every scenario cut")


def solve_project_market(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    n,m=data["num_items"],data["num_scenarios"];anchor=data["anchor_project"]
    fields=project_market_arrays(data);j,slopes,beta,offset,c,b,w=fields
    nc=n+1+m
    deadline=min(time.monotonic()+3600,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    vals=project_losses(fields,w,0.);binding=np.argmax(vals,axis=1)
    if not np.all(binding==0):raise ValueError("Initial basis is inconsistent with the actual scenario cuts")
    runtime=0.;stages=[]
    objective=np.r_[-b,data["theta"],np.ones(m)]
    lb=np.r_[np.zeros(n+1),np.full(m,-gp.GRB.INFINITY)]
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
        env.start()
        # First optimize the binding-row LP. Then load the complete original LP
        # using the same basis, and replay the entire submitted primal against it.
        for k in (1,3):
            nr=1+k*m
            ixs=np.broadcast_to(j[:,None,:],(m,k,4)).reshape(-1,4)
            beta_col=np.full((k*m,1),n,dtype=np.int32)
            rho_col=n+1+np.repeat(np.arange(m,dtype=np.int32),k)[:,None]
            indices=np.r_[np.arange(n,dtype=np.int32),np.hstack((ixs,beta_col,rho_col)).ravel()]
            coefficients=np.r_[c,np.column_stack((slopes[:,:k,:].reshape(-1,4),beta[:,:k].ravel(),-np.ones(k*m))).ravel()]
            ptr=np.r_[np.int32(0),n+6*np.arange(k*m+1,dtype=np.int32)]
            mat=sparse.csr_matrix((coefficients,indices,ptr),shape=(nr,nc)).tocsc()
            mat.eliminate_zeros()
            del indices,coefficients,ptr,ixs,beta_col,rho_col
            sense=np.full(nr,b"<");sense[0]=b"="
            rhs=np.r_[data["d"],-offset[:,:k].ravel()]
            with gp.loadModel(env=env,numvars=nc,numconstrs=nr,obj=objective,lb=lb,sense=sense,rhs=rhs,
                              constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
                del mat
                columns=np.zeros(nc,dtype=np.int32);columns[:n+1]=-1;columns[anchor]=0
                rows=np.zeros(nr,dtype=np.int32);rows[0]=-1;rows[1::k]=-1
                model.setAttr("VBasis",model.getVars(),columns);model.setAttr("CBasis",model.getConstrs(),rows)
                model.Params.LPWarmStart=1;model.Params.Method=1;model.Params.TimeLimit=max(0.,deadline-time.monotonic())
                model.optimize()
                if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError(f"Native allocation LP status {model.Status}")
                runtime+=model.Runtime
                stages.append(dict(variables=model.NumVars,constraints=model.NumConstrs,objective=model.ObjVal))
                if k==3:
                    raw=np.asarray(model.getAttr("X"));obj=float(model.ObjVal);native=int(model.Status)
    x=raw[:n];beta_value=float(raw[n]);rho=raw[n+1:]
    if abs(stages[0]["objective"]-obj)>1e-6:raise RuntimeError("The complete model differs from the relaxation bound")
    named={f"x[{i}]":float(value) for i,value in enumerate(x)}
    named["beta_v"]=beta_value
    named.update((f"rho[{i}]",float(value)) for i,value in enumerate(rho))
    dims=dict(variables=nc,constraints=1+3*m)
    result=dict(status="optimal",variables=named,objective_value=obj,objective=obj,best_bound=stages[0]["objective"],
        solver_metadata=dict(raw_status=native,actual_counts=dims,all_original_rows=dims,source_variables=nc,
            source_constraints=1+3*m,reduced_model=dims,runtime_seconds=runtime,solver_seconds=runtime,
            stages=stages,total_solve_limit_seconds=3600,all_original_rows_satisfied_by_native_optimum=True))
    result["validation"]=check_project_market(data,result)
    if not result["validation"]["passed"]:raise ValueError(result["validation"])
    return result

def allocation_data(m,r):
    n=3
    c=[r.uniform(.7,1.3) for _ in range(n)];w=[r.uniform(.5,2.) for _ in range(n)];budget=sum(x*y for x,y in zip(c,w))
    return dict(num_items=n,num_scenarios=m,epigraph_encoding='pcg64_uniform_three_cuts',seed=r.getrandbits(63),
                b=[r.uniform(.8,2.) for _ in range(n)],c=c,d=budget,theta=1.,u_lower=[0]*n,u_upper=[3]*n),dict(x=w,beta=.5,rho='scenario maximum over the three original cuts'),dict(budget_residual=0,tight_epigraph_rows_at_least=m)

def allocation_cuts(data):
    """Replay the original independent uniforms in float64. K=3 for every scenario."""
    import numpy as np
    n,m=data['num_items'],data['num_scenarios'];rng=np.random.Generator(np.random.PCG64(data['seed']))
    u=rng.uniform(.4,2.,size=(m,n))
    tau2=rng.uniform(-.7,.3,size=(m,3));tau5=rng.uniform(-1,1,size=(m,3,n))
    offset=-np.einsum('ski,si->sk',tau5,u)
    # Each draw has exactly the specified scenario/cut/item ordering.
    for sign in (-1,1):
        offset+=sign*rng.uniform(-.2,.2,size=(m,3,n)).sum(axis=2)
    coef=np.empty((m,3,n+1));coef[:,:,:n]=tau5;coef[:,:,n]=-tau2
    return coef,offset

def scenario_values(cuts,offset,point):
    import numpy as np
    return np.einsum('skj,j->sk',cuts,point)+offset

def check_allocation(data,result,tolerance=1e-5):
    if data.get("epigraph_encoding")=="pcg64_sparse_shared_projects_v1":return check_project_market(data,result,tolerance)
    import numpy as np
    cuts,offset=allocation_cuts(data);n=data['num_items'];m=data['num_scenarios']
    v=result.get('decision_values',result.get('variables'));expected=n+1+m
    if len(v)!=expected:raise ValueError('All allocation, beta and scenario epigraph decisions are required')
    point=np.array([v[f'x[{i}]'] for i in range(n)]+[v['beta_v']])
    rho=np.fromiter((v[f'rho[{i}]'] for i in range(m)),dtype=float,count=m)
    if not np.isfinite(point).all() or not np.isfinite(rho).all():raise ValueError('Nonfinite epigraph decision')
    loss=scenario_values(cuts,offset,point)
    errors=dict(allocation=abs(float(np.dot(data['c'],point[:n]))-data['d']),nonnegative=float(np.max(-point,initial=0)),
                epigraph=float(np.max(loss-rho[:,None],initial=0)))
    objective=float(-np.dot(data['b'],point[:n])+data['theta']*point[n]+rho.sum())
    errors['objective']=abs(objective-float(result.get('objective_value',result.get('objective',objective))))
    return dict(passed=max(errors.values())<=tolerance,variables=expected,constraints=1+3*m,residuals=errors,objective_recomputed=objective,method='finite_dimensional_scenario_epigraph_rows')

def epigraph_start(data,cuts,offset,env,deadline):
    """Global lower bounds from supporting planes; each point yields a feasible full epigraph."""
    import time,numpy as np,gurobipy as gp
    n,m=data['num_items'],data['num_scenarios'];cost=np.r_[-np.asarray(data['b']),data['theta']]
    point=np.r_[np.full(n,data['d']/sum(data['c'])),0.]
    best=None;lower=None;upper=float('inf')
    scenarios=np.arange(m,dtype=np.int32)
    with gp.Model(env=env) as master:
        z=master.addMVar(n+1,lb=0)
        t=master.addVar(lb=-gp.GRB.INFINITY)
        master.addConstr(np.asarray(data['c'])@z[:n]==data['d'])
        master.setObjective(t)
        for iteration in range(100):
            if time.monotonic()>=deadline:break
            values=scenario_values(cuts,offset,point);active=np.argmax(values,axis=1);high=values[scenarios,active]
            obj=float(high.sum()+cost@point)
            if obj<upper:upper=obj;best=point.copy(),active.copy()
            gradient=cuts[scenarios,active].sum(axis=0)+cost
            intercept=float(offset[scenarios,active].sum())
            master.addConstr(t>=intercept+gradient@z)
            master.Params.TimeLimit=max(0.,deadline-time.monotonic());master.optimize()
            if master.Status!=2:break
            lower=float(master.ObjVal)
            if upper-lower<=1e-6:break
            point=z.X
    return best,upper,lower,iteration+1

def solve_allocation(data):
    if data.get("epigraph_encoding")=="pcg64_sparse_shared_projects_v1":return solve_project_market(data)
    """Generate binding original scenario rows, then separate every original inequality."""
    import time,os,numpy as np,gurobipy as gp
    from scipy import sparse
    start=time.monotonic();deadline=min(start+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    cuts,offset=allocation_cuts(data);n=data['num_items'];m=data['num_scenarios'];nv=n+1+m
    objective=np.r_[-np.asarray(data['b']),data['theta'],np.ones(m)];bounds=np.r_[np.zeros(n+1),np.full(m,-gp.GRB.INFINITY)]
    origin=np.arange(m,dtype=np.int32);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        reference,upper,lower,iters=epigraph_start(data,cuts,offset,env,deadline-35)
        point=reference[0];chosen=reference[1];values=scenario_values(cuts,offset,point)
        rho=values[origin,chosen].copy()
        selected=np.zeros((m,3),dtype=bool);selected[origin,chosen]=True
        values[origin,chosen]=-np.inf
        second=values.argmax(axis=1);separation=rho-values[origin,second]
        # This remains a full one-epigraph-variable-per-scenario LP. Keeping the
        # closest competing rows avoids repeated basis changes near a breakpoint.
        k=min(m,max(12,m//1000));near=np.argpartition(separation,k-1)[:k]
        selected[near,second[near]]=True;del values
        native=False;all_rows_feasible=False;last_bound=None
        rounds=0;total_runtime=0.;highest_memory=0.
        while True:
            rounds+=1
            sc,which=np.nonzero(selected);nr=1+len(sc)
            block=sparse.csc_matrix(cuts[sc,which])
            counts=selected.sum(axis=1,dtype=np.int32);ptr=np.r_[np.int32(0),np.cumsum(counts,dtype=np.int32)]
            # Row zero is the shared allocation budget.
            tail=sparse.csc_matrix((-np.ones(len(sc)),1+np.arange(len(sc),dtype=np.int32),ptr),shape=(nr,m))
            top=sparse.csr_matrix((data['c'],(np.zeros(n,dtype=np.int32),np.arange(n))),shape=(1,n+1))
            mat=sparse.hstack([sparse.vstack([top,block],format='csc'),tail],format='csc');del block,tail
            rhs=np.r_[data['d'],-offset[sc,which]];sense=np.full(nr,b'<');sense[0]=b'='
            with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=objective,lb=bounds,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
                del mat
                model.Params.Method=1;model.Params.Presolve=2;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-30)
                model.optimize();status=int(model.Status);nnz=model.NumNZs;last_limit=model.Params.TimeLimit;total_runtime+=model.Runtime;highest_memory=max(highest_memory,model.MaxMemUsed)
                if status!=gp.GRB.OPTIMAL:break
                raw=np.asarray(model.getAttr('X'));trial=raw[:n+1];candidate=raw[n+1:];last_bound=float(model.ObjVal)
                all_values=scenario_values(cuts,offset,trial);j=all_values.argmax(axis=1);full=all_values[origin,j]
                bad=full>candidate+1.e-7
                if not np.any(bad):
                    point,rho=trial,full;native=True;all_rows_feasible=True;break
                # The full model's strictly violated omitted inequalities are added by index.
                separated=bad&~selected[origin,j]
                if not np.any(separated) or time.monotonic()>deadline-45:break
                selected[origin[separated],j[separated]]=True
        meta=dict(raw_status=status,actual_counts=dict(variables=nv,constraints=nr),all_original_rows=dict(variables=nv,constraints=1+3*m),nonzeros=nnz,host_memory=mem,peak_allocated_GB=highest_memory,
                  total_solve_limit_seconds=3600,remaining_gurobi_limit=last_limit,runtime_seconds=total_runtime,returned_native_incumbent=native,master_optimization_iterations=iters,
                  row_generation_rounds=rounds,all_original_rows_satisfied_by_native_optimum=all_rows_feasible,final_generated_lp_objective=last_bound)
    obj=float(-np.dot(data['b'],point[:n])+data['theta']*point[n]+rho.sum())
    named={f'x[{i}]':float(z) for i,z in enumerate(point[:n])};named['beta_v']=float(point[n]);named.update({f'rho[{i}]':float(z) for i,z in enumerate(rho)})
    del cuts,offset
    sol=dict(status='optimal' if native and all_rows_feasible else 'feasible_not_proven_optimal',variables=named,objective_value=obj,solver_metadata=meta,
             master_lower_bound=lower,master_feasible_objective=upper,independent_objective_gap=None if lower is None else max(0.,obj-lower))
    sol['validation']=check_allocation(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
