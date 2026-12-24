from __future__ import annotations
import gurobipy as gp

def check(d,sol):
    base=sol["base"];upper=d["upper"];r=d["responder"]
    residual=[abs(sum(base)-d["demand"])]
    for val,bound in zip(base,upper):
        residual.extend([-val,val-bound])
    for j,state in zip(d["outages"],sol["states"]):
        y=state["generation"];sigma=state["shortage"];delta=state["delta"]
        residual.extend([abs(y[j]),abs(y[r]-base[r]-delta),-sigma,abs(sum(y)+sigma-d["demand"])])
        residual.extend(abs(y[g]-base[g]) for g in range(len(base)) if g not in (r,j))
        for val,bound in zip(y,upper):
            residual.extend([-val,val-bound])
    return max(residual)

def objective(d,sol):
    gen=sum(a*x*x+b*x for a,b,x in zip(d["quadratic"],d["linear"],sol["base"]))
    shortage=sum(d["shortage_quadratic"]*s["shortage"]**2+d["shortage_linear"]*s["shortage"] for s in sol["states"])
    return gen+shortage/len(sol["states"])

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

def power_grid_arrays(d):
    import numpy as np
    upper=np.asarray(d['upper'],float);a=np.asarray(d['quadratic'],float);b=np.asarray(d['linear'],float);out=np.asarray(d['outages'],dtype=np.int32);r=d['responder'];n=len(upper);s=len(out);D=float(d['demand'])
    if len(a)!=n or len(b)!=n or not s or len(set(out))!=s or not 0<=r<n or r in out or min(out)<0 or max(out)>=n:raise ValueError('Invalid single-bus outage axes')
    if not np.isfinite(np.r_[upper,a,b,D,d['shortage_quadratic'],d['shortage_linear']]).all() or min(upper)<0 or min(a)<=0 or d['shortage_quadratic']<=0:raise ValueError('Invalid convex power costs or bounds')
    return n,s,r,out,D,upper,a,b

def outage_check(d,sol):
    import numpy as np
    n,s,r,out,D,upper,a,b=power_grid_arrays(d);v=sol.get('decision_values',sol.get('variables'));c=sol.get('outage_dispatch')
    try:
        if v is not None:
            base=np.array([v[f'base[{g}]'] for g in range(n)]);power=np.array([[v[f'contingency[{j},{g}]'] for g in range(n)] for j in out]);delta=np.array([v[f'response[{j}]'] for j in out]);short=np.array([v[f'shortage[{j}]'] for j in out])
        elif c is not None:
            if c['generation_encoding']!='unchanged_base_except_outage_and_responder':raise ValueError('Missing full recourse reconstruction')
            base=np.asarray(c['base'],float);delta=np.asarray(c['delta'],float);short=np.asarray(c['shortage'],float)
            if base.shape!=(n,) or delta.shape!=(s,) or short.shape!=(s,):raise ValueError('Incorrect power axis size')
            power=np.tile(base,(s,1));power[np.arange(s),out]=0;power[:,r]+=delta
        else:
            base=np.asarray(sol['base'],float);states=sol['states']
            if [x['outage'] for x in states]!=out.tolist():raise ValueError('Invalid outage identification')
            power=np.array([x['generation'] for x in states]);delta=np.array([x['delta'] for x in states]);short=np.array([x['shortage'] for x in states])
        if not np.isfinite(base).all() or not np.isfinite(power).all() or not np.isfinite(delta).all() or not np.isfinite(short).all():raise ValueError('Nonfinite dispatch')
        expected=np.tile(base,(s,1));expected[np.arange(s),out]=0;expected[:,r]+=delta;obj=float((a*base**2+b*base).sum()+(d['shortage_quadratic']*short**2+d['shortage_linear']*short).mean());claim=float(sol.get('objective_value',sol.get('objective')))
        if not np.isfinite(claim):raise ValueError('Nonfinite cost')
        residual=max(0.,abs(base.sum()-D),-base.min(),(base-upper).max(),-power.min(),(power-upper).max(),np.abs(expected-power).max(),np.abs(power.sum(axis=1)+short-D).max(),-short.min(),abs(claim-obj));return dict(passed=bool(residual<1e-6),method='full_single_bus_outage_grid_and_quadratic_operating_cost',variables=n+s*(n+2),constraints=1+s*(n+1),objective_recomputed=obj,max_violation=float(residual))
    except (KeyError,ValueError,IndexError,TypeError) as exc:return dict(passed=False,method='full_single_bus_outage_grid_and_quadratic_operating_cost',error=str(exc))

def solve_outage_grid(d,time_limit=3600):
    import gurobipy as gp,numpy as np,os,time
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));n,s,r,out,D,upper,a,b=power_grid_arrays(d);G=np.arange(n,dtype=np.int32);S=np.arange(s,dtype=np.int32);pw=(n+np.arange(s*n,dtype=np.int32)).reshape(s,n);delta=n+s*n+S;short=n+s*(n+1)+S;nv=n+s*(n+2);nr=1+s*(n+1);grid=(1+np.arange(s*n,dtype=np.int32)).reshape(s,n);balance=1+s*n+S;gidx=np.broadcast_to(G,(s,n));mask=gidx!=out[:,None]
    rows=np.r_[np.zeros(n,np.int32),grid.ravel(),grid[mask],grid[:,r],np.repeat(balance,n),balance];cols=np.r_[G,pw.ravel(),gidx[mask],delta,pw.ravel(),short];vals=np.r_[np.ones(n+s*n),-np.ones(mask.sum()+s),np.ones(s*n+s)];mat=sparse.coo_matrix((vals,(rows,cols)),shape=(nr,nv)).tocsc();del rows,cols,vals,mask
    obj=np.zeros(nv);obj[:n]=b;obj[short]=d['shortage_linear']/s;qidx=np.r_[G,short];qcoef=np.r_[a,np.full(s,d['shortage_quadratic']/s)];lb=np.zeros(nv);lb[delta]=-gp.GRB.INFINITY;ub=np.r_[upper,np.tile(upper,s),np.full(2*s,gp.GRB.INFINITY)];rhs=np.zeros(nr);rhs[0]=D;rhs[balance]=D;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,qobj_coo=(qcoef,(qidx,qidx)),lb=lb,ub=ub,sense=np.full(nr,b'='),rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,lb,ub,obj,rhs;m.Params.BarConvTol=1e-12;m.Params.FeasibilityTol=1e-9;m.Params.Method=2;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.05));m.optimize()
            if not m.SolCount:raise ValueError(f'No returned native QP solution: {m.Status}')
            full=np.asarray(m.getAttr('X'));c=dict(base=full[:n].tolist(),delta=full[delta].tolist(),shortage=full[short].tolist(),generation_encoding='unchanged_base_except_outage_and_responder');expected=np.tile(full[:n],(s,1));expected[S,out]=0;expected[:,r]+=full[delta];reconstruction=float(np.max(np.abs(full[pw]-expected)))
            if reconstruction>1e-7:raise ValueError('Native contingency grid failed extraction')
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,quadratic_terms=m.NumQNZs,returned_native_incumbent=True,native_objective=m.ObjVal,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,runtime_seconds=m.Runtime,remaining_gurobi_limit=m.Params.TimeLimit,total_solve_limit_seconds=limit,native_grid_extraction_error=reconstruction);val=m.ObjVal;bound=val if m.Status==2 else None
    sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,outage_dispatch=c,solver_metadata=md);sol['validation']=outage_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def solve_generated(d,solver=None):
    if d.get("dispatch_formulation")=="single_bus_sparse_outage_grid_v1":return solve_outage_grid(d)
    m=gp.Model("single_bus_illustrative_recourse")
    m.Params.OutputFlag=0
    m.Params.BarConvTol=1e-12
    m.Params.FeasibilityTol=1e-9
    G=range(len(d["upper"]));outages=d["outages"];r=d["responder"]
    base=m.addVars(G,ub=dict(enumerate(d["upper"])),name="base")
    power=m.addVars(outages,G,ub={(j,g):d["upper"][g] for j in outages for g in G},name="contingency")
    delta=m.addVars(outages,lb=-gp.GRB.INFINITY,name="response")
    shortage=m.addVars(outages,name="shortage")
    m.addConstr(base.sum()==d["demand"])
    for j in outages:
        m.addConstr(power[j,j]==0)
        m.addConstr(power[j,r]==base[r]+delta[j])
        m.addConstr(power.sum(j,"*")+shortage[j]==d["demand"])
        for g in G:
            if g not in (j,r):m.addConstr(power[j,g]==base[g])
    m.setObjective(gp.quicksum(d["quadratic"][g]*base[g]*base[g]+d["linear"][g]*base[g] for g in G)+
                   gp.quicksum(d["shortage_quadratic"]*shortage[j]*shortage[j]+d["shortage_linear"]*shortage[j] for j in outages)/len(outages))
    m.optimize()
    if m.Status!=gp.GRB.OPTIMAL:raise ValueError("convex QP did not reach optimality")
    sol=dict(base=[base[g].X for g in G],states=[dict(outage=j,generation=[power[j,g].X for g in G],shortage=shortage[j].X,delta=delta[j].X) for j in outages])
    error=abs(m.ObjVal-objective(d,sol));v=check(d,sol)
    return dict(**sol,status="optimal",objective_value=m.ObjVal,variables={x.VarName:x.X for x in m.getVars()},validation=dict(passed=max(error,v)<1e-7,objective_error=error,maximum_violation=v))
