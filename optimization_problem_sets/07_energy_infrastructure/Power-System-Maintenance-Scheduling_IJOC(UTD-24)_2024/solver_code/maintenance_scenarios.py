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

"""Source probability-based maintenance covers and one recourse cut per common-plan scenario."""
def maintenance_data(n,r,K):
    import itertools,math
    gen=['G'+str(i+1) for i in range((n+1)//2)];lines=['L'+str(i+1) for i in range(n//2)];H=gen+lines
    prob={h:[r.uniform(.015,.03),r.uniform(.13,.22)] for h in H}
    anchor=[1+i%2 for i in range(n)]
    def rel(plan):return math.prod(1-prob[h][min(t,2)-1] for h,t in zip(H,plan))
    cutoff=rel(anchor)-.001
    F=[list(v) for v in itertools.product((1,2,3),repeat=n) if rel(v)<cutoff]
    data=dict(metadata=dict(instance_id=f'maintenance-{r.getrandbits(48):012x}'),maintained_generators=gen,maintained_lines=lines,planning_period_count=2,
              risk_tolerance=1-cutoff,reliability_data=dict(failure_probability_by_assignment=prob,allowed_generator_failures=0,allowed_line_failures=0),
              scenario_recipe=dict(count=K,lower_seed=r.getrandbits(63),penalty_seed=r.getrandbits(63),cost_seed=r.getrandbits(63),first_stage_anchor=anchor,
                                   recourse_matrix='identity',scenario_weight=1/K),forbidden_period_vectors=F)
    return data,dict(maintenance_periods=anchor,theta='scenario lower bound plus its penalty'),dict(reliability_threshold=cutoff,witness_probability=rel(anchor),excluded_schedules=len(F),enumerated_schedules=3**n)

def maintenance_arrays(data,return_cost_table=False):
    import numpy as np,itertools,math
    spec=data['scenario_recipe'];K=spec['count'];H=data['maintained_generators']+data['maintained_lines'];n=len(H)
    if n<2 or n>9 or K<1 or len(set(H))!=n or data['planning_period_count']!=2 or abs(spec['scenario_weight']*K-1)>1.e-12 or spec['recourse_matrix']!='identity':raise ValueError('Invalid maintenance scenario recipe')
    prob=data['reliability_data']['failure_probability_by_assignment'];cutoff=1-data['risk_tolerance'];anchor=np.asarray(spec['first_stage_anchor'],dtype=int)-1
    if anchor.shape!=(n,) or np.any((anchor<0)|(anchor>2)):raise ValueError('Invalid maintenance witness')
    configs=np.asarray(list(itertools.product(range(3),repeat=n)),dtype=np.int8)
    valid=np.array([math.prod(1-prob[h][min(1,int(t))] for h,t in zip(H,c))>=cutoff for c in configs])
    forbidden=np.asarray(data['forbidden_period_vectors'],dtype=int).reshape(-1,n)-1
    if not np.array_equal(configs[~valid],forbidden):raise ValueError('Incomplete reliability exclusions')
    def rng(k):return np.random.Generator(np.random.PCG64(spec[k]))
    lo=rng('lower_seed').uniform(11,20,K);pen=rng('penalty_seed').uniform(2,5,K)
    draw=rng('cost_seed');sums=np.zeros((n,3));blocks=[]
    for i in range(0,K,20000):
        values=draw.uniform(3,11,(min(20000,K-i),n,3))+np.array([3,2,1])
        sums+=values.sum(axis=0)
        if return_cost_table:blocks.append(values)
    result=(H,anchor,configs,valid,lo,pen,sums/K)
    return (*result,np.concatenate(blocks)) if return_cost_table else result

def maintenance_optimum(arrays):
    import numpy as np
    H,anchor,configs,valid,lo,pen,avg=arrays;n=len(H);k=len(lo)
    may=configs[valid];match=np.all(may==anchor,axis=1)
    # If one or more periods differ, the cut RHS <= lower bound; otherwise it adds exactly one penalty.
    cost=avg[np.arange(n),may].sum(axis=1)+lo.mean()+match*pen.mean()
    i=int(cost.argmin());return may[i],lo+(pen if match[i] else 0),float(cost[i])

def fleet_draws(n,K,seed):
    import numpy as np
    rng=np.random.Generator(np.random.PCG64(seed))
    early=rng.uniform(.4,.9,n);late=early+rng.uniform(.55,1.4,n)
    risk=np.column_stack((early,late,late))
    labor=rng.uniform(4.,6.,(n,3))+np.array([1.1,.4,.3])
    parts=rng.uniform(1.,2.,(n,3))
    labor_market=rng.uniform(.85,1.15,K);parts_market=rng.uniform(.9,1.1,K)
    lower=rng.uniform(11.,20.,K);penalty=rng.uniform(2.,5.,K)
    avg=labor*labor_market.mean()+parts*parts_market.mean()
    return risk,labor,parts,labor_market,parts_market,lower,penalty,avg


def fleet_instance(n,r,K=None):
    import numpy as np, math
    if n<2:raise ValueError("At least two components are required")
    K=n if K is None else K
    if K<1:raise ValueError("At least one scenario is required")
    seed=r.getrandbits(63);risk,*_,avg=fleet_draws(n,K,seed)
    lam=.7;pick=np.argmin(avg+lam*risk,axis=1)
    budget=float(risk[np.arange(n),pick].sum())
    cutoff=math.exp(-budget/n)
    data=dict(metadata=dict(instance_id=f"grid-fleet-{seed}"),
              maintenance_fleet_layout="joint-reliability-assignment-f64-v1",planning_period_count=2,
              maintained_generators=[f"G{i+1}" for i in range((n+1)//2)],maintained_lines=[f"L{i+1}" for i in range(n//2)],
              risk_tolerance=1-cutoff,reliability_data=dict(allowed_generator_failures=0,allowed_line_failures=0,
                  coefficient_rule="Independent failure probabilities equal 1-exp(-risk/component_count); postponement uses period two."),
              scenario_recipe=dict(count=K,seed=seed,recourse_matrix="identity",scenario_weight=1/K,
                                  first_stage_anchor="early_maintenance_for_every_component",price=lam))
    return data,dict(rule="The common reliability budget prices component scheduling risk"),dict(
        component_count=n,scenario_count=K,minimum_log_survival=-budget/n)


def fleet_arrays(d):
    import numpy as np
    spec=d["scenario_recipe"];H=d["maintained_generators"]+d["maintained_lines"];n=len(H);K=spec["count"]
    if n<2 or len(set(H))!=n or K<1 or d["planning_period_count"]!=2 or abs(spec["scenario_weight"]*K-1)>1.e-12 or spec["recourse_matrix"]!="identity":
        raise ValueError("Invalid grid asset or operating scenario roster")
    rc=d["reliability_data"]
    if rc["allowed_generator_failures"]!=0 or rc["allowed_line_failures"]!=0 or spec["first_stage_anchor"]!="early_maintenance_for_every_component":
        raise ValueError("Expected unrestricted-period schedules with zero allowed system failures")
    risk,labor,parts,lm,pm,lo,pen,avg=fleet_draws(n,K,spec["seed"])
    budget=-n*np.log1p(-d["risk_tolerance"])
    return dict(H=H,n=n,K=K,risk=risk,avg=avg,lo=lo,pen=pen,budget=float(budget),price=float(spec["price"]))


def fleet_pack(x,theta):
    import numpy as np,base64,zlib
    stream=zlib.compressobj(3)
    raw=b"".join(stream.compress(np.asarray(a,dtype="<f8",order="C").reshape(-1).view("u1")) for a in (x,theta))
    return base64.b64encode(raw+stream.flush()).decode("ascii")


def fleet_unpack(payload,n,K):
    import numpy as np,base64,zlib
    length=3*n+K;stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(payload,validate=True),length*8+1)
    if len(raw)!=length*8 or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("Incomplete or trailing maintenance primal")
    v=np.frombuffer(raw,dtype="<f8");return v[:3*n].reshape(n,3),v[3*n:]


def check_fleet(d,sol,tol=1.e-5):
    import numpy as np
    b=fleet_arrays(d);n,K=b["n"],b["K"]
    if "maintenance_primal" in sol:x,theta=fleet_unpack(sol["maintenance_primal"],n,K)
    else:
        values=sol.get("variables",sol.get("decision_values",{}))
        if len(values)!=3*n+K:raise ValueError("Incomplete explicit maintenance plan")
        x=np.array([[values[f"v[{h},{t}]"] for t in (1,2,3)] for h in b["H"]])
        # The complete s1..sK table uses a one-based scenario origin.
        # Length and every generator and scenario name are checked.
        origin=int('theta[s0]' not in values and f'theta[s{K}]' in values)
        theta=np.array([values[f"theta[s{i+origin}]"] for i in range(K)])
    if not np.isfinite(x).all() or not np.isfinite(theta).all():
        raise ValueError("Nonfinite maintenance decisions or objective")
    matched=x[:,0].sum();value=float(np.sum(b["avg"]*x)+theta.mean())
    res=dict(binary=float(np.max(abs(x-np.rint(x)))),bounds=float(max(0.,-x.min(),x.max()-1.)),
             assignment=float(abs(x.sum(axis=1)-1).max()),reliability=float(max(0.,np.sum(b["risk"]*x)-b["budget"])),
             recourse_lower=float(np.max(b["lo"]-theta,initial=0.)),
             recourse_cuts=float(np.max(b["lo"]+(matched-n+1)*b["pen"]-theta,initial=0.)))
    violation=max(res.values())
    for key in ('objective','objective_value'):
        if key in sol:
            claim=sol[key]
            if type(claim) not in (float,int) or not np.isfinite(claim):raise ValueError('Nonfinite cost')
            res['objective']=max(res.get('objective',0.),abs(claim-value))
    return dict(passed=bool(max(res.values())<=tol),scenario_origin=origin if "maintenance_primal" not in sol else 0,
                max_constraint_violation=violation,constraint_tolerance=tol,variables=3*n+K,constraints=n+1+2*K,objective_recomputed=value,
                residuals=res,method="All component one-of-three decisions, the exact original joint-survival inequality, every scenario lower bound and optimality cut, and the complete first-stage and recourse objective.")


def solve_fleet(d,limit,validate_only):
    import os,time
    import gurobipy as gp
    import numpy as np
    from scipy import sparse
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=fleet_arrays(d);n,K=b["n"],b["K"];nf=3*n;nv=nf+K+2
    if validate_only:return dict(status="VALIDATED",objective_value=None,original_counts=dict(variables=nf+K,constraints=n+1+2*K))
    risk,avg,lam=b["risk"],b["avg"],b["price"]
    if lam<0:raise ValueError("The common reliability price must be nonnegative")
    adjusted=avg+lam*risk;opt=adjusted.argmin(axis=1);x=np.eye(3)[opt];matched=float(x[:,0].sum())
    bound=float(adjusted.min(axis=1).sum()-lam*b["budget"]+b["lo"].mean())
    allowance=3.e-11*(1+abs(bound));upper=float((avg*x).sum()+b["lo"].mean())
    if matched>=n or (risk*x).sum()>b["budget"]+1.e-6:raise ValueError("Priced schedule does not attain the reliability budget")
    # Direct matrix for the same two sets of Benders recourse cuts, with the
    # common count of matches and an independently priced objective bound.
    X=np.arange(nf).reshape(n,3);th=nf+1+np.arange(K);match=nf;total=nv-1
    r=np.r_[np.repeat(np.arange(n),3),np.full(nf,n),np.full(n+1,n+1),
            n+2+np.arange(K),n+2+K+np.arange(K),n+2+K+np.arange(K),np.full(nf+K+1,n+2+2*K)]
    c=np.r_[X.ravel(),X.ravel(),X[:,0],match,th,th,np.full(K,match),X.ravel(),th,total]
    v=np.r_[np.ones(nf),risk.ravel(),np.ones(n),-1.,np.ones(2*K),-b["pen"],avg.ravel(),np.full(K,1/K),-1.]
    rhs=np.r_[np.ones(n),b["budget"],0.,b["lo"],b["lo"]-(n-1)*b["pen"],0.]
    sense=np.concatenate((np.full(n,b"="),[b"<",b"="],np.full(2*K,b">"),[b"="]))
    mat=sparse.coo_matrix((v,(r,c)),shape=(len(rhs),nv)).tocsc();del r,c,v
    obj=np.zeros(nv);obj[-1]=1
    lb=np.r_[np.zeros(nf+1),b["lo"],bound-allowance];types=np.full(nv,b"C");types[:nf]=b"B"
    initial=np.r_[x.ravel(),matched,b["lo"],upper];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=obj,lb=lb,vtype=types,rhs=rhs,sense=sense,
                          constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat
            m.setAttr("Start",initial);m.Params.TimeLimit=max(0.,deadline-time.monotonic()-10.);m.optimize()
            if not m.SolCount:raise ValueError("No native maintenance plan")
            vals=np.asarray(m.getAttr("X"));counts=dict(variables=m.NumVars,constraints=m.NumConstrs)
            md=dict(raw_status=m.Status,returned_native_incumbent=True,actual_counts=counts,reduced_model=counts,
                    solver_seconds=m.Runtime,host_memory=mem,total_solve_limit_seconds=min(limit,3600))
    x=vals[:nf].reshape(n,3);theta=vals[nf+1:-1];value=float((x*avg).sum()+theta.mean())
    proof=dict(price=lam,global_lower_bound=bound-allowance,roundoff_allowance=allowance,source_survival_threshold=1-d["risk_tolerance"],
               full_early_slack=float(b["budget"]-risk[:,0].sum()),largest_single_change=float(np.ptp(risk,axis=1).max()),
               method="Under zero allowed equipment failures, log joint survival is the sum of component log-survival terms. Price this common budget and choose the cheapest adjusted repair date for each asset. Each scenario also pays at least its own recourse lower bound.")
    sol=dict(status="optimal" if abs(value-bound)<=2*allowance else "feasible_not_proven_optimal",objective=value,objective_value=value,
             best_bound=bound-allowance,optimality_certificate=proof,solver_metadata=md,maintenance_primal=fleet_pack(x,theta))
    sol["validation"]=check_fleet(d,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    md.update(source_variables=sol["validation"]["variables"],source_constraints=sol["validation"]["constraints"])
    return sol

def maintenance_check(data,sol,tol=1.e-5):
    if data.get("maintenance_fleet_layout")=="joint-reliability-assignment-f64-v1":return check_fleet(data,sol,tol)
    import numpy as np
    H,anchor,configs,valid,lo,pen,avg=maintenance_arrays(data);n=len(H);K=len(lo);v=sol.get('variables',sol.get('decision_values'))
    if not isinstance(v,dict) or len(v)!=3*n+K:raise ValueError('Missing or extra maintenance assignments or scenario outcomes')
    x=np.asarray([[v[f'v[{h},{t}]'] for t in (1,2,3)] for h in H]);th=np.fromiter((v[f'theta[s{i}]'] for i in range(K)),dtype=float,count=K)
    if not (np.isfinite(x).all() and np.isfinite(th).all()):raise ValueError('Nonfinite maintenance decision')
    forbidden=configs[~valid];matched=x[np.arange(n),anchor].sum()
    res=dict(binary=float(abs(x-np.rint(x)).max()),binary_bounds=float(max(0.,-x.min(),x.max()-1)),assignment=float(abs(x.sum(axis=1)-1).max()),
             reliability=float((x[np.arange(n),forbidden].sum(axis=1)-(n-1)).max(initial=0)),recourse_lower_row_and_domain=float((lo-th).max(initial=0)),
             scenario_optimality_cuts=float((lo+(matched-n+1)*pen-th).max(initial=0)))
    value=float((avg*x).sum()+th.mean());res['objective']=abs(value-sol['objective_value'])
    return dict(passed=bool(max(res.values())<=tol),variables=3*n+K,constraints=n+len(forbidden)+2*K,objective_recomputed=value,residuals=res,method='all finite reliability exclusions, first-stage assignments, recourse lower bounds, and cuts for each independent scenario')

def solve_maintenance(data,time_limit=3600,validate_only=False):
    if data.get("maintenance_fleet_layout")=="joint-reliability-assignment-f64-v1":return solve_fleet(data,time_limit,validate_only)
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    import os,time
    begin=time.monotonic();deadline=min(begin+min(3600,time_limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    arrays=maintenance_arrays(data);H,anchor,configs,valid,lo,pen,avg=arrays;n=len(H);K=len(lo);F=configs[~valid];f=len(F);nf=3*n
    if validate_only:return dict(instance_id=data['metadata']['instance_id'],status='VALIDATED',objective_value=None,variables={},original_counts=dict(variables=nf+K,constraints=2*K+f+n))
    plan,theta,opt=maintenance_optimum(arrays);first=np.zeros((n,3));first[np.arange(n),plan]=1;matched=first[np.arange(n),anchor].sum()
    initial=np.r_[first.ravel(),matched,theta];v=np.arange(nf,dtype=np.int32).reshape(n,3)
    # One subtotal for the common match count replaces the identical assignment sum in K cuts.
    rows=np.r_[np.repeat(np.arange(n),3),np.repeat(np.arange(n,n+f),n),np.full(n+1,n+f),np.arange(K)+n+f+1,np.arange(K)+n+f+1+K,np.arange(K)+n+f+1+K].astype(np.int32)
    cols=np.r_[v.ravel(),v[np.arange(n),F].ravel(),v[np.arange(n),anchor],nf,nf+1+np.arange(K),nf+1+np.arange(K),np.full(K,nf)].astype(np.int32)
    coef=np.r_[np.ones(nf+n*f),np.ones(n),-1.,np.ones(2*K),-pen]
    nr=n+f+1+2*K;nv=nf+1+K
    mat=sparse.coo_matrix((coef,(rows,cols)),shape=(nr,nv)).tocsc();del rows,cols,coef
    cost=np.r_[avg.ravel(),0.,np.full(K,1/K)]
    sense=np.concatenate((np.full(n,b'='),np.full(f,b'<'),np.full(1,b'='),np.full(2*K,b'>')))
    rhs=np.r_[np.ones(n),np.full(f,n-1),0.,lo,lo-(n-1)*pen];lb=np.r_[np.zeros(nf+1),lo]
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,lb=lb,vtype=np.r_[np.full(nf,b'B'),np.full(K+1,b'C')],obj=cost,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat
            m.setAttr('Start',m.getVars(),initial);m.Params.MIPGap=0;m.Params.BestObjStop=opt+1.e-8;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-25);m.optimize()
            native=bool(m.SolCount);vec=np.asarray(m.getAttr('X')) if native else initial
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,time_limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(vec):
        names={f'v[{h},{t}]':float(vec[3*j+t-1]) for j,h in enumerate(H) for t in (1,2,3)}
        names.update((f'theta[s{i}]',float(z)) for i,z in enumerate(vec[nf+1:]))
        return dict(status='optimal',objective_value=float(cost@vec),best_bound=opt,mip_gap=0.,variables=names,solver_metadata=md,optimality_certificate=dict(assignment_plans_tested=len(configs),reliability_feasible_plans=int(valid.sum()),global_minimum=opt))
    sol=export(vec);sol['validation']=maintenance_check(data,sol)
    if not sol['validation']['passed'] or abs(sol['objective_value']-opt)>1.e-6:sol=export(initial);sol['validation']=maintenance_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
