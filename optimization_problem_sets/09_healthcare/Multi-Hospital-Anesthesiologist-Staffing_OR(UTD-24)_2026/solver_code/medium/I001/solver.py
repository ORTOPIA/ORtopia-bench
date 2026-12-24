from __future__ import annotations
import itertools
import math
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize, CHECKS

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

"""Multi-hospital anaesthesiologist assignments with one robust hospital demand deviation."""
def hospital_data(r,n):
    return (dict(hospital_population=dict(count=n,seed=r.getrandbits(63)),parameters=dict(t_r=r.randint(6,10),c_L=r.randint(2,5),c_O=r.randint(3,6),c_I=1,c_N=1)),
            dict(regular='each regular doctor at the matching hospital',reserve=['OnCall'],callout='reserve to the hospital with a positive demand shock'),
            dict(budget_allows_one_unit_deviation=True,forbidden_simultaneous_two_unit_shock=True))

def hospital_inputs(data):
    import numpy as np
    spec=data['hospital_population'];n=spec['count'];p=data['parameters'];tr=p['t_r'];cl=p['c_L'];co=p['c_O']
    if n<2 or not 6<=tr<=10 or not 2<=cl<=5 or not 3<=co<=6 or p['c_I']!=1 or p['c_N']!=1:raise ValueError('Invalid robust staffing parameters')
    rng=np.random.Generator(np.random.PCG64(spec['seed']));compat=rng.random((n+1,n))<.2
    compat[np.arange(n),np.arange(n)]=True;compat[-1]=True
    demand=np.ones((2*n+1,n),dtype=np.int8);h=np.arange(n);demand[h,h]=0;demand[2*n-h,h]=2
    return compat,demand,tr,cl,co

def hospital_sizes(n):
    i=n+1;H=2*n+1
    nv=i*n+i+1+H*(i*n+n)
    nc=2*i+i*n+i*i+H*(i+i*n+i*i*n+4*n+1)
    return dict(variables=nv,constraints=nc)

def hospital_names(n):
    I=[f'R{i}' for i in range(n)]+['OnCall'];S=[f'H{i}' for i in range(n)];H=2*n+1
    for i in I:
        for s in S:yield f'x[{i},{s}]'
    for i in I:yield f'p[{i}]'
    yield 'worst_case_cost'
    for h in range(H):
        for i in I:
            for s in S:yield f'q[{h}][{i},{s}]'
    for h in range(H):
        for s in S:yield f'billing[{h}][{s}]'

def hospital_layout(n):
    import numpy as np
    i=n+1;H=2*n+1;start=0
    def block(shape):
        nonlocal start
        count=int(np.prod(shape));ind=np.arange(start,start+count,dtype=np.int32).reshape(shape);start+=count;return ind
    return block((i,n)),block((i,)),int(block((1,))[0]),block((H,i,n)),block((H,n)),block((H,n))

def hospital_check(data,solution,tol=1.e-5):
    import numpy as np
    comp,demand,tr,cl,co=hospital_inputs(data);H,n=demand.shape;i=n+1;count=hospital_sizes(n);m=solution['decision_values']
    if solution.get('missing_binary_and_charge_value')==0:
        xx=np.zeros(count['variables'])
        remaining=set(m)
        for j,key in enumerate(hospital_names(n)):
            if key in m:xx[j]=m[key];remaining.remove(key)
        if remaining:raise ValueError('Unknown staffing decisions')
    else:
        if len(m)!=count['variables']:raise ValueError('Missing staffing assignments or scenario charges')
        xx=np.fromiter((m[k] for k in hospital_names(n)),count=count['variables'],dtype=float)
    if not np.isfinite(xx).all():raise ValueError('Nonfinite staffing decisions')
    x,r,tc,q,bill,hour=hospital_layout(n);x=xx[x];r=xx[r];theta=xx[tc];q=xx[q];bill=xx[bill]
    res={}
    def add(key,a):res[key]=float(np.max(a,initial=0))
    for key,binary in [('regular',x),('reserve',r),('callout',q)]:
        add(key+'_domain',np.maximum(np.maximum(-binary,binary-1),abs(binary-np.rint(binary))))
    add('nonnegative',[-bill.min(),-theta]);add('reserve_eligible',r-comp.sum(axis=1));add('one_first_stage_role',x.sum(axis=1)+r-1)
    add('regular_compatible',x-comp);add('reserve_ranking',r.max()-r.min()-1)
    add('one_callout',q.sum(axis=2)-1);add('callout_requires_reserve',q-r[None,:,None])
    # With zero rank, every ordered-pair row is equivalent to the range being <=1.
    add('all_callout_ranks',q.max(axis=1)-q.min(axis=1)-1)
    hours=tr*(x.sum(axis=0)[None,:]+q.sum(axis=1))
    for tag,ep in [('lower',demand.astype(float)*(tr-1)),('upper',demand.astype(float)*tr)]:
        add(tag+'_over',co*(ep-hours)-bill);add(tag+'_idle',hours-ep-bill)
    totals=r.sum()+(cl-1)*q.sum(axis=(1,2))+bill.sum(axis=1);add('worst_cost',totals-theta)
    res['objective']=abs(theta-float(solution['objective_value']))
    return dict(passed=bool(max(res.values())<=tol),**count,objective_recomputed=float(theta),residuals=res,method='all one-shock and nominal robust staffing scenarios with every regular assignment, reserve, callout, rank comparison and endpoint billing row')

def hospital_matrix(data):
    import numpy as np
    from scipy import sparse
    compat,D,tr,cl,co=hospital_inputs(data);H,n=D.shape;i=n+1;x,p,tc,q,bill,hrs=hospital_layout(n);nv=int(hrs[-1,-1])+1
    start=0;rows=[];cols=[];vals=[];right=[];senses=[]
    def term(r,c,v):
        ra,ca,va=np.broadcast_arrays(r,c,v);rows.append(ra.ravel().astype(np.int32,copy=False));cols.append(ca.ravel().astype(np.int32,copy=False));vals.append(va.ravel().astype(float,copy=False))
    def add(shape,s,b,*terms):
        nonlocal start
        count=int(np.prod(shape));r=np.arange(start,start+count,dtype=np.int32).reshape(shape);start+=count
        for c,v in terms:term(r,c,v)
        right.append(np.broadcast_to(b,shape).astype(float,copy=False).ravel());senses.append(np.full(count,s))
        return r
    add((i,),b'<',compat.sum(axis=1),(p,1))
    rr=add((i,),b'<',1,(p,1));term(rr[:,None],x,1)
    add((i,n),b'<',compat,(x,1))
    rr=add((H,i),b'<',1);term(rr[:,:,None],q,1)
    add((H,i,n),b'<',0,(q,1),(p[None,:,None],-1))
    rr=add((H,n),b'=',0,(hrs,-1));term(rr[:,None,:],x[None,:,:],tr);term(rr[:,None,:],q,tr)
    for end in [D.astype(float)*(tr-1),D.astype(float)*tr]:
        add((H,n),b'<',-co*end,(hrs,-co),(bill,-1))
        add((H,n),b'<',end,(hrs,1),(bill,-1))
    rr=add((H,),b'<',0,(tc,-1));term(rr[:,None,None],q,cl-1);term(rr[:,None],bill,1);term(rr[:,None],p,1)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(start,nv)).tocsc()
    vt=np.full(nv,b'C');vt[x]=b'B';vt[p]=b'B';vt[q]=b'B';c=np.zeros(nv);c[tc]=1
    seed=np.zeros(nv);seed[x[np.arange(n),np.arange(n)]]=1;seed[p[-1]]=1;seed[q[2*n-np.arange(n),-1,np.arange(n)]]=1
    hours=tr*(1+seed[q].sum(axis=1));seed[hrs]=hours;seed[bill]=np.maximum(co*(D.astype(float)*tr-hours),hours-(tr-1)*D.astype(float))
    seed[tc]=np.max(1+(cl-1)*seed[q].sum(axis=(1,2))+seed[bill].sum(axis=1))
    return mat,np.concatenate(right),np.concatenate(senses),vt,c,seed

def solve_hospitals(data):
    import numpy as np
    import gurobipy as gp
    import os,time
    start=time.monotonic();deadline=min(start+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    compat,D,tr,cl,co=hospital_inputs(data);H,n=D.shape;matrix,rhs,sense,vt,c,seed=hospital_matrix(data);_,_,tc,*_=hospital_layout(n)
    proof=n*cl>=tr # all-reserve nominal cost >=n*(cl+1)
    bound=float(n+tr) if proof else 0.
    if proof and abs(seed[tc]-bound)>1.e-8:raise ValueError('Endpoint worst cost disagrees with the analytic bound')
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,modelsense=1,vtype=vt,sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
            del matrix
            m.setAttr('Start',m.getVars(),seed);m.Params.TimeLimit=max(0.,deadline-time.monotonic()-35)
            if proof:m.Params.BestObjStop=bound+1.e-8
            m.optimize();native=bool(m.SolCount);vec=np.asarray(m.getAttr('X')) if native else seed
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=3600,remaining_gurobi_limit=m.Params.TimeLimit)
            if not proof and abs(m.ObjBound)<gp.GRB.INFINITY:bound=float(m.ObjBound)
    def export(v):
        nv=hospital_sizes(n)['variables'];m={k:float(a) for k,a in zip(hospital_names(n),v[:nv]) if a!=0}
        return dict(status='optimal' if abs(v[tc]-bound)<=1.e-6 else 'feasible_not_proven_optimal',objective_value=float(v[tc]),best_bound=bound,mip_gap=abs(v[tc]-bound)/max(1.,abs(v[tc])),decision_values=m,missing_binary_and_charge_value=0,solver_metadata=md,complete_demand_count=H)
    sol=export(vec);sol['validation']=hospital_check(data,sol)
    if not sol['validation']['passed']:sol=export(seed);sol['validation']=hospital_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    if proof:sol['optimality_certificate']=dict(lower_bound=bound,reason='A zero-demand shock at a regularly staffed hospital costs at least one full regular shift plus one unit at every other hospital and one for a nonempty reserve. Without reserves, a two-patient shock at a hospital with at most one regular is costlier. With only reserves, nominal staffing costs at least min(callout+1,overtime times shift) per site.')
    return sol

def solve(data):
    if 'hospital_population' in data:return solve_hospitals(data)
    I=unique(data["sets"]["I"],"I");S=unique(data["sets"]["S"],"S")
    f=data["first_stage"];p=data["parameters"];unc=data["budget_uncertainty"]
    tr,tq,cL,cN,cO,cI=[number(p[k],k,0) for k in ("t_r","t_q","c_L","c_N","c_O","c_I")]
    budget=number(unc["tau"],"tau",0)
    if budget>len(S):raise ValueError("tau exceeds number of locations")
    mean={s:number(unc["mean"][s],"mean",0) for s in S}
    dev={s:number(unc["deviation"][s],"deviation",0) for s in S}
    ranges=[range(max(0,math.ceil(mean[s]-dev[s]-1e-10)),math.floor(mean[s]+dev[s]+1e-10)+1) for s in S]
    demands=[]
    for values in itertools.product(*ranges):
        ratios=[abs(v-mean[s])/dev[s] if dev[s]>0 else (0 if abs(v-mean[s])<1e-9 else math.inf) for s,v in zip(S,values)]
        if sum(ratios)<=budget+1e-9:demands.append(dict(zip(S,values)))
    if not demands:raise ValueError("Empty integer demand uncertainty set")
    intervals=[]
    for demand in demands:
        row={}
        for s in S:
            lo=number(p["beta_1_L"],"beta_1_L")*demand[s]+number(p["beta_0_L"][s],"beta_0_L")
            hi=number(p["beta_1_U"],"beta_1_U")*demand[s]+number(p["beta_0_U"][s],"beta_0_U")
            if lo<0 or hi<lo:raise ValueError("Invalid billing interval")
            row[s]=(lo,hi)
        intervals.append(row)
    def bit(x,name):
        v=number(x,name,0,integer=True)
        if v>1:raise ValueError(name+" must be binary")
        return v
    available={i:bit(f["u_i_t"][i],"u") for i in I}
    compatible={(i,s):bit(f["v_i_s"][i][s],"v") for i in I for s in S}
    rank={(i,j):bit(f["r_i_j_t"][i][j],"r") for i in I for j in I}
    model=gp.Model("P0025_full_budget_robust_SPP");model.Params.OutputFlag=0
    x=model.addVars(I,S,vtype=GRB.BINARY,name="x")
    reserve=model.addVars(I,vtype=GRB.BINARY,name="p")
    theta=model.addVar(lb=0,name="worst_case_cost")
    for i in I:
        model.addConstr(reserve[i]<=sum(available[i]*compatible[i,s] for s in S))
        model.addConstr(reserve[i]+gp.quicksum(x[i,s] for s in S)<=1)
        for s in S:model.addConstr(x[i,s]<=available[i]*compatible[i,s])
        for j in I:model.addConstr(reserve[j]<=reserve[i]+1-rank[i,j])
    decisions={}
    for h,D in enumerate(demands):
        q=model.addVars(I,S,vtype=GRB.BINARY,name=f"q[{h}]");decisions[h]=q
        charge=model.addVars(S,lb=0,name=f"billing[{h}]")
        for i in I:
            model.addConstr(gp.quicksum(q[i,s] for s in S)<=1)
            for s in S:
                model.addConstr(q[i,s]<=reserve[i])
                for j in I:model.addConstr(q[j,s]<=q[i,s]+1-rank[i,j])
        for s in S:
            hours=gp.quicksum(tr*x[i,s]+tq*q[i,s] for i in I)
            for endpoint in intervals[h][s]:
                model.addConstr(charge[s]>=cO*(endpoint-hours))
                model.addConstr(charge[s]>=cI*(hours-endpoint))
        calls=gp.quicksum(q[i,s] for i in I for s in S)
        model.addConstr(theta>=cL*calls+cN*(gp.quicksum(reserve[i] for i in I)-calls)+gp.quicksum(charge[s] for s in S))
    model.setObjective(theta,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"complete_demand_count":len(demands)}
    if model.SolCount:
        result["regular_assignments"]={i:[s for s in S if x[i,s].X>0.5] for i in I}
        result["reserve"]=[i for i in I if reserve[i].X>0.5]
        policies=[];costs=[]
        for h,D in enumerate(demands):
            q=decisions[h]
            calls=sum(q[i,s].X for i in I for s in S)
            cost=cL*calls+cN*(sum(reserve[i].X for i in I)-calls)
            for s in S:
                hours=sum(tr*x[i,s].X+tq*q[i,s].X for i in I)
                cost+=max(cO*max(B-hours,0)+cI*max(hours-B,0) for B in intervals[h][s])
            costs.append(cost)
            policies.append({"demand":D,"callouts":{i:[s for s in S if q[i,s].X>0.5] for i in I},"cost":cost})
        result["policy"]=policies
        result["verification"]={"independent_worst_cost":max(costs),"objective_error":abs(max(costs)-model.ObjVal),
            "passed":abs(max(costs)-model.ObjVal)<1e-4,
            "billing_exactness":"Separable convex piecewise linear cost reaches its box maximum at interval endpoints"}
    result["validation"] = CHECKS[-1]["full_constraint_validation"]
    result["decision_values"] = CHECKS[-1].get("primal_values", {})
    return result

if __name__=="__main__":cli(solve)
