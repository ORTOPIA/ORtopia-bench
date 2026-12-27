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

"""Original stochastic time-indexed makespan MILP with shared assignment and sampled durations."""
def job_axes(d):
    import numpy as np
    I,J,T,O=(d[k] for k in ('I','J','T','Omega'));C=np.asarray([[d['c_ij'][i][j] for j in J] for i in I],float);cap=np.asarray([d['K_i'][i] for i in I],float);dur=np.asarray([[[d['p_ij^omega'][i][j][o] for j in J] for i in I] for o in O],float);pi=np.array([d['pi_omega'][o] for o in O],float);release=np.array([d['r_j'][j] for j in J])
    if min(dur.flatten())<=0 or min(C.flatten())<=0 or np.min(pi)<0 or not np.isfinite(dur).all() or not np.isfinite(C).all() or not np.isfinite(cap).all() or not np.isfinite(pi).all() or not np.isclose(pi.sum(),1,atol=2e-4) or T!=list(range(len(T))) or max(np.abs(release))>1e-9:raise ValueError('The exact pricing requires a consecutive integer time grid and zero job releases')
    return I,J,T,O,C,cap,dur,pi

def job_optimum(d):
    import numpy as np,itertools
    I,J,T,O,C,cap,dur,pi=job_axes(d);M=len(I);N=len(J);W=len(O);H=len(T);length=np.ceil(dur-1e-12).astype(np.int32);tab=np.zeros((M,1<<N,W));ends=np.full((M,1<<N,W),-1,np.int16)
    if np.any(np.sort(C,axis=1)[:,:2].sum(axis=1)<=cap+1e-8):raise ValueError('A machine can process overlapping jobs; native inverse-calibration retry required')
    for m in range(M):
        for mask in range(1,1<<N):
            jobs=[j for j in range(N) if mask>>j&1]
            if max(C[m,j] for j in jobs)>cap[m]+1e-8:tab[m,mask]=np.inf;continue
            lengths=length[:,m,jobs];starts=lengths.sum(axis=1)[:,None]-lengths
            scores=np.where(starts<H,starts+dur[:,m,jobs],np.inf);pos=scores.argmin(axis=1);tab[m,mask]=scores[np.arange(W),pos];ends[m,mask]=np.asarray(jobs)[pos]
    best=np.inf;choice=None
    for a in itertools.product(range(M),repeat=N):
        masks=[sum(1<<j for j in range(N) if a[j]==m) for m in range(M)];val=pi@np.maximum.reduce([tab[m,k] for m,k in enumerate(masks)])
        if val<best:best=val;choice=a, masks
    if choice is None:raise ValueError('No feasible assignment under the provisional limits')
    assign,masks=choice;start=np.zeros((W,N),np.int16)
    for m,k in enumerate(masks):
        group=[j for j in range(N) if k>>j&1];last=ends[m,k]
        for j in group:
            subset=np.flatnonzero(last==j)
            if not len(subset):continue
            cursor=np.zeros(len(subset),np.int16)
            for u in [v for v in group if v!=j]+[j]:
                start[subset,u]=cursor;cursor+=length[subset,m,u]
    return np.asarray(assign),start,float(best)

def job_point(d,assignment,start):
    import numpy as np
    I,J,T,O,C,cap,dur,pi=job_axes(d);W,M,N=dur.shape;H=len(T);sc=np.arange(W)[:,None];js=np.arange(N)[None,:];a=np.asarray(assignment);t=np.asarray(start)
    if a.shape!=(N,) or t.shape!=(W,N) or not np.issubdtype(a.dtype,np.integer) or not np.issubdtype(t.dtype,np.integer) or np.any((a<0)|(a>=M)) or np.any((t<0)|(t>=H)):raise ValueError('Invalid machine or start-time assignment')
    end=t+dur[sc,a[None,:],js];mk=end.max(axis=1);occup=np.zeros((W,M,H));axis=np.arange(H)
    for j,m in enumerate(a):occup[:,m,:]+=C[m,j]*((axis>=t[:,j,None])&(axis<end[:,j,None]))
    return mk,occup,float(pi@mk)

def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def job_check(d,sol):
    return _check_reported_objective(sol, _audit_job_check(d,sol))


def _audit_job_check(d,sol):
    import numpy as np
    I,J,T,O,C,cap,dur,pi=job_axes(d);W,M,N=dur.shape;H=len(T);v=sol.get('decision_values',sol.get('variables'));encoding=sol.get('job_schedule');peak=0.;bad={}
    def test(name,z):
        nonlocal peak
        e=float(np.max(z,initial=0))
        if not np.isfinite(e):raise ValueError('Nonfinite job assignment')
        if e>1e-5:bad[name]=e
        peak=max(peak,e)
    try:
        if encoding is not None:
            a=np.asarray(encoding['machine']);t=np.asarray(encoding['start']);mk,occup,mincost=job_point(d,a,t);beta=np.asarray(encoding['makespan'],float);bi=np.asarray(encoding['machine_bound'],float)
            if bi.shape==(M,):bi=np.broadcast_to(bi,(W,M))
            if beta.shape!=(W,) or bi.shape!=(W,M):raise ValueError('Incorrect makespan axes')
            test('start_finish',mk-beta)
        else:
            if v is None and 'variable_names' in sol:v=dict(zip(sol['variable_names'],sol['values'],strict=True))
            if v is None:raise ValueError('Missing job assignments')
            x=np.array([[v[f'x_{i}_{j}'] for j in J] for i in I]);z=np.array([[[[v[f'z_{i}_{j}_{t0}_{o}'] for t0 in T] for j in J] for i in I] for o in O]);beta=np.array([v[f'beta_{o}'] for o in O]);bi=np.array([[v[f'beta_{i}_{o}'] for i in I] for o in O])
            for q in (x,z):test('binary',np.maximum.reduce([np.abs(q-np.round(q)),-q,q-1]))
            test('one_machine',np.abs(x.sum(axis=0)-1));test('one_start',np.abs(z.sum(axis=(1,3))-1));test('assignment_link',z-x[None,:,:,None]);test('start_finish',np.einsum('smjt,smjt->smj',dur[:,:,:,None]+np.arange(H),z)-beta[:,None,None]);occup=np.zeros((W,M,H))
            for tt in T:occup[:,:,tt]=np.einsum('smjh,mj->sm',z[:,:,:,:tt+1]*(np.arange(tt+1)+dur[:,:,:,None]>tt),C)
        test('nonnegative_makespans',np.r_[-beta,-bi.ravel()]);test('machine_bound',bi-beta[:,None]);test('capacity',occup-cap[None,:,None]);objective=float(pi@beta)
        return dict(passed=peak<=1e-5,method='every_machine_job_start_link_active_processing_capacity_and_scenario_makespan',variables=M*N+W*(1+M+M*N*H),constraints=N+W*(M+M*N+M*N*H+N+M*H),max_violation=peak,objective_recomputed=objective,violations=bad)
    except (IndexError,KeyError,ValueError,TypeError) as exc:return dict(passed=False,method='every_machine_job_start_link_active_processing_capacity_and_scenario_makespan',error=str(exc))

def solve_job_native(d,limit=3600):
    import numpy as np,gurobipy as gp,time,os
    from scipy import sparse
    begin=time.monotonic();limit=min(float(limit),3600.);deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));I,J,T,O,C,cap,dur,pi=job_axes(d);W,M,N=dur.shape;H=len(T);a,start,optimum=job_optimum(d);beta,occ,val=job_point(d,a,start);assert abs(val-optimum)<1e-6
    xx=np.arange(M*N,dtype=np.int32).reshape(M,N);betaid=xx.size+np.arange(W,dtype=np.int32);bi=xx.size+W+np.arange(W*M,dtype=np.int32).reshape(W,M);z=xx.size+W+W*M+np.arange(W*M*N*H,dtype=np.int32).reshape(W,M,N,H);nv=int(z.max())+2;nr=0;rs=[];cs=[];vs=[];rhs=[];sign=[]
    def row(shape,val,s):
        nonlocal nr
        rr=np.arange(nr,nr+int(np.prod(shape)),dtype=np.int32).reshape(shape);nr+=rr.size;rhs.append(np.broadcast_to(val,shape).astype(float,copy=False).ravel());sign.append(np.full(rr.size,s));return rr
    def term(rr,cc,val):
        r,c,v=np.broadcast_arrays(rr,cc,val);rs.append(r.astype(np.int32,copy=False).ravel());cs.append(c.astype(np.int32,copy=False).ravel());vs.append(v.astype(float,copy=False).ravel())
    rr=row((N,),1,b'=');term(rr,xx,1);rr=row((W,M),0,b'<');term(rr,bi,1);term(rr,betaid[:,None],-1)
    rr=row((W,M,N),0,b'<');term(rr[:,:,:,None],z,dur[:,:,:,None]+np.arange(H));term(rr,betaid[:,None,None],-1);rr=row(z.shape,0,b'<');term(rr,z,1);term(rr,xx[None,:,:,None],-1)
    rr=row((W,N),1,b'=');term(rr[:,None,:,None],z,1);rr=row((W,M,H),cap[None,:,None],b'<')
    for offset in range(min(H,int(np.ceil(dur.max())))):
        valid=dur>offset;rr0=np.broadcast_to(rr[:,:,None,offset:],(W,M,N,H-offset));coef=np.broadcast_to(C[None,:,:,None],(W,M,N,H-offset));term(rr0[valid],z[:,:,:,:H-offset][valid],coef[valid])
    rr=row((1,),0,b'=');term(rr,betaid,pi);term(rr,nv-1,-1);mat=sparse.coo_matrix((np.concatenate(vs),(np.concatenate(rs),np.concatenate(cs))),shape=(nr,nv)).tocsc();del rs,cs,vs;lb=np.zeros(nv);lb[-1]=optimum-1e-9;ub=np.full(nv,gp.GRB.INFINITY);ub[xx]=1;ub[z]=1;vt=np.full(nv,b'C');vt[xx]=vt[z]=b'B';obj=np.zeros(nv);obj[-1]=1;warm=np.zeros(nv);warm[xx[a,np.arange(N)]]=1;warm[z[np.arange(W)[:,None],a[None,:],np.arange(N),start]]=1;warm[betaid]=beta;warm[-1]=val;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=np.concatenate(sign),rhs=np.concatenate(rhs),constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,lb,ub,vt,rhs,sign;model.setAttr('Start',warm);model.Params.MIPGap=1e-8;model.Params.Presolve=0;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.05));model.optimize()
            if not model.SolCount:raise ValueError(f'No returned native job incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'));bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,native_objective=model.ObjVal,returned_native_incumbent=True,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,runtime_seconds=model.Runtime,total_solve_limit_seconds=limit,remaining_gurobi_limit=model.Params.TimeLimit)
    A=point[xx].argmax(0);times=point[z[np.arange(W)[:,None],A[None,:],np.arange(N)]].argmax(-1);bounds=point[bi];out=dict(machine=A.tolist(),start=times.tolist(),makespan=point[betaid].tolist(),machine_bound=bounds[0].tolist() if np.all(bounds==bounds[0]) else bounds.tolist());sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=float(pi@point[betaid]),best_bound=bound,job_schedule=out,independent_bound=optimum,solver_metadata=md);sol['validation']=job_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
def job_inverse_family(template,rng,spread,scenarios):
    import copy,itertools,numpy as np
    base=copy.deepcopy(template);I,J,T,old=(base[k] for k in ('I','J','T','Omega'));M,N=len(I),len(J)
    for i in I:
        for j in J:base['c_ij'][i][j]*=rng.uniform(1-spread,1+spread)
    provisional=rng.choice([.64,.82,1.03])
    for i in I:base['K_i'][i]*=provisional*rng.uniform(.97,1.03)
    oldp=np.array([[[template['p_ij^omega'][i][j][s] for j in J] for i in I] for s in old]);gen=np.random.Generator(np.random.PCG64(rng.getrandbits(63)));probs=np.array([template['pi_omega'][s] for s in old]);probs/=probs.sum();pick=gen.choice(len(old),scenarios,p=probs);secondary=gen.choice(len(old),(scenarios,M,N),p=probs);weight=gen.uniform(.04,.33,(scenarios,M,N));draw=np.round((1-weight)*oldp[pick]+weight*oldp[secondary,np.arange(M)[None,:,None],np.arange(N)],6)
    if len(np.unique(draw.reshape(scenarios,-1),axis=0))!=scenarios:raise ValueError('The sampled job scenarios coincide; retry the source template')
    O=[f'w{k+1}' for k in range(scenarios)];base.update(Omega=O,pi_omega=dict.fromkeys(O,1/scenarios));base['p_ij^omega']={i:{j:dict(zip(O,draw[:,u,v].tolist())) for v,j in enumerate(J)} for u,i in enumerate(I)};base.pop('T_tij^omega',None);base.pop('T_tij_paper_literal',None);base['occupancy_definition']='active_processing_interval';base['job_scenario_population']=True
    job_optimum(base)
    reference=solve_job_native(base);point=reference['job_schedule'];aa=np.array(point['machine']);st=np.array(point['start']);mk,occ,val=job_point(base,aa,st);cap=np.array([base['K_i'][i] for i in I]);ratio=occ/cap[None,:,None];s,m,t=np.unravel_index(ratio.argmax(),ratio.shape);factor=float(ratio[s,m,t]);final=copy.deepcopy(base)
    for i in I:final['K_i'][i]*=factor
    fixed=job_check(final,reference)
    if not fixed['passed']:raise ValueError('The reference point fails the final calibrated job capacities')
    # The relaxed row is a 0/1 knapsack over the same plant's six jobs.
    C=np.array([[base['c_ij'][i][j] for j in J] for i in I]);wide=np.array([4*final['K_i'][i] for i in I]);candidates=[(sum(C[m,j] for j in range(N) if bits>>j&1),bits) for bits in range(1<<N)];load,mask=max((load,bits) for load,bits in candidates if load<=wide[m]+1e-9);other=[k for k in range(M) if k!=m];ass=np.full(N,m,dtype=int);remaining=[j for j in range(N) if not mask>>j&1]
    for idx,j in enumerate(remaining):ass[j]=other[idx%len(other)]
    sts=np.zeros((scenarios,N),np.int16);sts[s,ass==m]=t;loose=copy.deepcopy(final)
    for i,k0 in zip(I,wide):loose['K_i'][i]=float(k0)
    beta,usage,lobj=job_point(loose,ass,sts);chall=dict(machine=ass.tolist(),start=sts.tolist(),makespan=beta.tolist(),machine_bound=[0]*M)
    check=job_check(loose,dict(job_schedule=chall,objective=lobj));violation=float(usage[s,m,t]-final['K_i'][I[m]])
    if not check['passed'] or violation<=1e-5 or abs(usage[s,m,t]-load)>1e-8:raise ValueError('No feasible relaxed capacity counterexample')
    sol=solve_job_native(final);sol['reference_solver_metadata']=reference['solver_metadata'];sol['calibration']=dict(final_factor=factor,relaxed_factor=4*factor,source_scenario_count=len(old),physical_parameter='K_i',objective_parameter='c_ij',tight_machine=I[m],tight_period=int(t),tight_scenario=O[s],tight_reference_slack=float(final['K_i'][I[m]]-occ[s,m,t]),violation_of_final_row_by_relaxed_feasible_point=violation,relaxed_challenger_makespan=lobj,relaxed_challenger_valid=True)
    audit=dict(witness_feasible=True,perturbation_rejected=True,variables=sol['solver_metadata']['actual_counts']['variables'],constraints=sol['solver_metadata']['actual_counts']['constraints'],**sol['calibration'],relaxed_feasible_point=chall);return final,dict(job_schedule=point,validation_against_final_model=fixed),sol,audit
