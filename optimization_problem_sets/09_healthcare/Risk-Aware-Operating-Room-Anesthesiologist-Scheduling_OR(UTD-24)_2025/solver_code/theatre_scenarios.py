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

"""Exact extensive-form SP-CVaR of the existing unique-room, unique-provider surgical templates."""
def theatre_draw(d):
    import numpy as np
    w=d["N"];spec=d["morning_duration_population"]
    rng=np.random.Generator(np.random.PCG64(spec["seed"]))
    lo,hi=np.asarray(spec["range"],float).T
    first=lo[0]+(hi[0]-lo[0])*(rng.permutation(w)+.5)/w
    return np.column_stack((first,rng.uniform(lo[1],hi[1],w),rng.uniform(lo[2],hi[2],w)))


def theatre_compress(a):
    import base64,zlib,numpy as np
    return base64.b64encode(zlib.compress(np.asarray(a,dtype="<f8").tobytes(),2)).decode("ascii")


def theatre_expand(x,n):
    import base64,zlib,numpy as np
    if isinstance(x,list):
        a=np.asarray(x,float)
        if a.size!=n:raise ValueError("Missing surgery starts")
        return a.ravel()
    stream=zlib.decompressobj();raw=stream.decompress(base64.b64decode(x,validate=True),n*8+1)
    if len(raw)!=n*8 or not stream.eof or stream.unconsumed_tail or stream.unused_data:raise ValueError("Invalid operating-time array")
    return np.frombuffer(raw,"<f8")


def theatre_risk(loss,gamma):
    import numpy as np
    w=len(loss);k=max(0,int(np.ceil(gamma*w))-1)
    tau=float(np.partition(loss,k)[k]);return tau,float(tau+np.maximum(loss-tau,0.).mean()/(1.-gamma))


def theatre_cost_parts(d,planned,actual):
    import numpy as np
    I,A,R,n,w,t,gamma,dur,sta,end,cost,fixed=theatre_axes(d)
    oa=np.maximum(0.,actual+dur-end);orr=np.maximum(0.,actual+dur-t)
    idle_a=np.maximum(0.,end-sta-dur+oa);idle_r=np.maximum(0.,t-dur+orr)
    loss=oa@cost[0]+orr@cost[1]+(actual-planned)@cost[2]+idle_a@cost[3]+idle_r@cost[4]
    return loss,fixed


def observed_check(d,sol):
    import numpy as np
    I,A,R,n,w,t,gamma,dur,sta,end,cost,fixed=theatre_axes(d);payload=sol["theatre_schedule"]
    s=np.asarray(payload["planned_starts"],float);q=theatre_expand(payload["actual_starts"],w*n).reshape(w,n)
    tau=float(payload["tau"])
    if s.shape!=(n,) or not np.isfinite(s).all() or not np.isfinite(q).all() or not np.isfinite(tau):raise ValueError("Invalid starts or CVaR threshold")
    peak=max(0.,float(np.max(sta-s)),float(np.max(s-t)),float(np.max(s-q)))
    for i in range(n):
        for j in range(n):
            if i!=j:peak=max(peak,float(np.max(q[:,i]+dur[:,i]-q[:,j]-d["M_seq"])))
    loss,_=theatre_cost_parts(d,s,q)
    value=fixed+tau+np.maximum(loss-tau,0.).mean()/(1.-gamma)
    claim=float(sol.get("objective_value",sol.get("objective")))
    peak=max(peak,abs(claim-value)) if np.isfinite(claim) else float("inf")
    return dict(passed=bool(peak<=1e-5),max_violation=peak,objective_recomputed=value,
                variables=5*n+n*(n-1)+1+w*(1+6*n),constraints=6*n+n*(n-1)//2+n*(n-1)*(n-2)+w*(1+n*(n-1)+6*n),
                method="The encoded policy fixes each patient's eligible room and regular clinician, evaluates every sequencing and start constraint, computes exact waiting, overtime and idle costs, and tests the common empirical CVaR threshold.")


def observed_solve(d,limit=3600):
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    deadline=min(time.monotonic()+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    I,A,R,n,w,t,gamma,dur,s,end,cost,fixed=theatre_axes(d)
    if n!=3 or np.max(s[0]+dur[:,0])>=min(s[1:]):raise ValueError("The morning duration must be known before both later starts")
    q0=np.broadcast_to(s,(w,n))
    baseline,_=theatre_cost_parts(d,s,q0)
    tau,risk=theatre_risk(baseline,gamma)
    # The earliest schedule attains the monotone lower bound scenario by scenario.
    # Restrict the optimizer to a no-overtime face containing that certified global optimum.
    ub=np.minimum(end[1:],t)-dur[:,1:];lb=np.broadcast_to(s[1:],(w,2))
    if np.any(ub<lb-1.e-9):raise ValueError("The calibrated horizon cannot admit the earliest procedure starts")
    ix=np.arange(2*w,dtype=np.int32);markets=np.arange(w,dtype=np.int32)
    ii=np.r_[ix,2*w+np.repeat(markets,2),2*w+markets,2*w+markets]
    jj=np.r_[ix,ix,2*w+markets,np.full(w,3*w)]
    coeff=np.r_[np.ones(2*w),-np.tile(cost[2,1:],w),np.ones(2*w)]
    nv=3*w+1;nr=3*w
    mx=sparse.coo_matrix((coeff,(ii,jj)),shape=(nr,nv)).tocsc()
    right=np.r_[lb.ravel(),baseline-np.dot(cost[2,1:],s[1:])]
    upper=np.r_[np.maximum(lb,ub).ravel(),np.full(w+1,gp.GRB.INFINITY)]
    lower=np.zeros(nv);lower[-1]=-gp.GRB.INFINITY
    objective=np.r_[np.zeros(2*w),np.full(w,1/((1-gamma)*w)),1.]
    warm=np.r_[lb.ravel(),np.maximum(baseline-tau,0),tau]
    order=np.argsort(-baseline);tail=(1.-gamma)*w
    dual=np.zeros(w);weight=np.clip(tail-np.arange(w),0.,1.)/tail;dual[order]=weight
    row_dual=np.r_[(dual[:,None]*cost[2,1:]).ravel(),dual]
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=objective,lb=lower,ub=upper,rhs=right,sense=np.full(nr,b">"),
                          constr_csc=(mx.data,mx.indices,mx.indptr)) as model:
            model.Params.Method=0;model.Params.LPWarmStart=1
            model.setAttr("PStart",warm);model.setAttr("DStart",row_dual);model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise ValueError(f"No surgery schedule, native status {model.Status}")
            point=np.asarray(model.getAttr("X"));native_value=float(model.ObjVal)+fixed
            md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                    solver_seconds=model.Runtime,returned_native_incumbent=True)
    q=np.column_stack((np.full(w,s[0]),point[:2*w].reshape(w,2)))
    schedule=dict(recourse_rule="observed_morning_schedule",planned_starts=s.tolist(),actual_starts=theatre_compress(q),tau=float(point[-1]))
    sol=dict(status="optimal" if abs(native_value-(fixed+risk))<1e-5 else "feasible_not_proven_optimal",objective_value=native_value,
             best_bound=fixed+risk,theatre_schedule=schedule,solver_metadata=md,optimality_certificate=dict(
             method="The three assigned rooms and clinicians are fixed by eligibility. Moving initial and realized starts to the regular shift starts minimizes each scenario's waiting, overtime and idle loss. Empirical CVaR is monotone, and the returned schedule meets the resulting bound."))
    check=observed_check(d,sol);sol["validation"]=check
    if not check["passed"]:raise ValueError(check)
    md.update(source_variables=check["variables"],source_constraints=check["constraints"],reduced_model=md["actual_counts"])
    return sol


def observed_family(template,rng,spread,scenarios,limit):
    import copy,numpy as np,time,os
    deadline=min(time.monotonic()+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    d=copy.deepcopy(template);ids=d["I"]
    sample=np.array([[row[i] for i in ids] for row in d.pop("d_i^n").values()])
    bounds=np.column_stack((sample.min(axis=0),sample.max(axis=0)))
    if bounds.shape!=(3,2) or np.any(bounds[:,0]>=bounds[:,1]):raise ValueError("Need three procedures with variable durations")
    d.update(N=scenarios,theatre_duration_population=True,morning_duration_population=dict(seed=rng.getrandbits(63),range=bounds.tolist()))
    for i in ids:d["c_i^w"][i]*=rng.uniform(1-spread,1+spread)
    *_,dur,s,end,cost,fixed=theatre_axes(d)
    tight=float((s+dur).max());d["T^{end}"]=max(tight+1.,d["T^{end}"])
    first=observed_solve(d,max(0,deadline-time.monotonic()))
    d["T^{end}"]=tight
    final=observed_solve(d,max(0,deadline-time.monotonic()))
    final["solver_metadata"]["calibration_solver"]=first["solver_metadata"]
    return d,dict(earliest_planned_starts=s.tolist(),calibrated_end=tight),final,dict(variables=final["validation"]["variables"],
            calibrated_parameter="T^{end}",maximum_scheduled_completion=tight,first_solve_status=first["status"])

def theatre_axes(d):
    import numpy as np
    I=d['I'];A=[d['A_i'][i][0] for i in I];R=[d['R_i'][i][0] for i in I];n=len(I);W=d['N'];t=d['T^{end}'];gamma=d['gamma']
    if not all(d['A_i'][i]==[a] and d['R_i'][i]==[r] and d['I_a'][a]==[i] and d['I_r'][r]==[i] and d['h_a^{reg}'][a]==1 and d['h_a^{call}'][a]==0 for i,a,r in zip(I,A,R)) or set(A)!=set(d['A']) or set(R)!=set(d['R']) or len(set(A))!=n or len(set(R))!=n or not 0<=gamma<1:raise ValueError('Expected the single-eligible-room and single-regular-provider template')
    def v(k,ids):return np.array([d[k][x] for x in ids],float)
    dur=theatre_draw(d) if 'morning_duration_population' in d else np.array([[d['d_i^n'][str(k+1)][i] for i in I] for k in range(W)],float);start=v('t_a^{start}',A);end=v('t_a^{end}',A);cost=np.array([v('c_a^o',A),v('c_r^o',R),v('c_i^w',I),v('c_a^g',A),v('c_r^g',R)]);fixed=v('f_r',R).sum()
    if min(cost.ravel())<0 or min(dur.ravel())<=0 or not np.isfinite(cost).all() or not np.isfinite(dur).all() or np.max(start)>t:raise ValueError('Invalid operating duration, cost or start bound')
    return I,A,R,n,W,float(t),float(gamma),dur,start,end,cost,float(fixed)

def theatre_layout(n,W):
    import numpy as np
    ind={};pos=0
    for name,shape in [('x',(n,)),('z',(n,)),('y',(n,)),('v',(n,)),('u',(n*(n-1),)),('s',(n,)),('tau',(1,)),('eta',(W,)),*[(k,(W,n)) for k in ('q','oa','orr','w','ga','gr')]]:
        ind[name]=np.arange(pos,pos+int(np.prod(shape)),dtype=np.int32).reshape(shape);pos+=ind[name].size
    return ind,pos

def theatre_matrix(d):
    import numpy as np
    from scipy import sparse
    I,A,R,n,W,t,gamma,dur,sta,end,cost,fixed=theatre_axes(d);L,nv=theatre_layout(n,W);pairs=[(i,j) for i in range(n) for j in range(n) if i!=j];pair={a:j for j,a in enumerate(pairs)};rs=[];cs=[];vs=[];rhs=[];sense=[];nr=0
    def row(shape,b,s):
        nonlocal nr
        rr=np.arange(nr,nr+int(np.prod(shape)),dtype=np.int32).reshape(shape);nr+=rr.size;rhs.append(np.broadcast_to(b,shape).astype(float,copy=False).ravel());sense.append(np.full(rr.size,s));return rr
    def tm(rr,cc,val):
        r,c,v=np.broadcast_arrays(rr,cc,val);rs.append(r.astype(np.int32,copy=False).ravel());cs.append(c.astype(np.int32,copy=False).ravel());vs.append(v.astype(float,copy=False).ravel())
    for k in ('x','z'):tm(row((n,),1,b'='),L[k],1)
    rr=row((n,),1,b'<');tm(rr,L['x'],1);tm(rr,L['y'],-1);rr=row((n,),d['M']-sta,b'<');tm(rr,L['x'],d['M']);tm(rr,L['s'],-1);rr=row((n,),0,b'<');tm(rr,L['z'],1);tm(rr,L['v'],-1);tm(row((n,),0,b'<'),L['y'],1)
    for a,b in pairs:
        if a<b:
            rr=row((1,),1,b'<');tm(rr,L['u'][pair[a,b]],1);tm(rr,L['u'][pair[b,a]],1)
        for c in range(n):
            if c not in (a,b):
                rr=row((1,),1,b'<');tm(rr,L['u'][pair[a,b]],1);tm(rr,L['u'][pair[b,c]],1);tm(rr,L['u'][pair[a,c]],-1)
    rr=row((W,),0,b'<');tm(rr,L['eta'],-1);tm(rr,L['tau'],-1)
    for name,price in zip(['oa','orr','w','ga','gr'],cost):tm(rr[:,None],L[name],price)
    for a,b in pairs:
        rr=row((W,),d['M_seq']-dur[:,a],b'<');tm(rr,L['u'][pair[a,b]],d['M_seq']);tm(rr,L['q'][:,a],1);tm(rr,L['q'][:,b],-1)
    rr=row((W,n),0,b'<');tm(rr,L['q'],-1);tm(rr,L['s'],1);rr=row((W,n),0,b'<');tm(rr,L['q'],1);tm(rr,L['s'],-1);tm(rr,L['w'],-1)
    ma=d['M_{anes}'];mr=d['M_{room}'];rr=row((W,n),end+ma-dur,b'<');tm(rr,L['q'],1);tm(rr,L['oa'],-1);tm(rr,L['x'],ma);tm(rr,L['y'],-ma);rr=row((W,n),t+mr-dur,b'<');tm(rr,L['q'],1);tm(rr,L['orr'],-1);tm(rr,L['z'],mr)
    rr=row((W,n),sta-end,b'<');tm(rr,L['x'],-dur);tm(rr,L['oa'],1);tm(rr,L['ga'],-1);rr=row((W,n),0,b'<');tm(rr,L['v'],t);tm(rr,L['z'],-dur);tm(rr,L['orr'],1);tm(rr,L['gr'],-1)
    mat=sparse.coo_matrix((np.concatenate(vs),(np.concatenate(rs),np.concatenate(cs))),shape=(nr,nv)).tocsc();lb=np.zeros(nv);ub=np.full(nv,1e100);vt=np.full(nv,b'C');obj=np.zeros(nv)
    for k in ('x','z','y','v','u'):ub[L[k]]=1;vt[L[k]]=b'B'
    ub[L['s']]=t;lb[L['tau']]=-1e100;obj[L['v']]=[d['f_r'][r] for r in R];obj[L['y']]=[d['f_a'][a] for a in A];obj[L['tau']]=1;obj[L['eta']]=1/(W*(1-gamma));return mat,np.concatenate(rhs),np.concatenate(sense),lb,ub,vt,obj,L

def theatre_point(d,starts=None):
    import numpy as np
    I,A,R,n,W,t,gamma,dur,sta,end,cost,fixed=theatre_axes(d);L,nv=theatre_layout(n,W);vec=np.zeros(nv);starts=sta if starts is None else np.asarray(starts,float);finish=starts+dur;oa=np.maximum(0.,finish-end);orr=np.maximum(0.,finish-t);ga=np.maximum(0.,end-sta-dur+oa);gr=np.maximum(0.,t-dur+orr);loss=oa@cost[0]+orr@cost[1]+ga@cost[3]+gr@cost[4];index=max(0,int(np.ceil(gamma*W))-1);tau=float(np.partition(loss,index)[index]);excess=np.maximum(loss-tau,0)
    for k in ('x','z','v'):vec[L[k]]=1
    for k,v in [('s',starts),('q',starts),('oa',oa),('orr',orr),('ga',ga),('gr',gr),('tau',tau),('eta',excess)]:vec[L[k]]=v
    return vec,float(fixed+tau+excess.mean()/(1-gamma))

def theatre_named(d,values,L):
    import numpy as np
    I,A,R,n,W,*_=theatre_axes(d);pairs=[(i,j) for i in I for j in I if i!=j];vec=np.empty(int(L['gr'].max())+1)
    for k,labels in [('x',[f'x_{i}_{a}' for i,a in zip(I,A)]),('z',[f'z_{i}_{r}' for i,r in zip(I,R)]),('v',[f'v_{r}' for r in R]),('y',[f'y_{a}' for a in A]),('s',[f's_{i}' for i in I]),('u',[f'u_{i}_{j}' for i,j in pairs]),('tau',['tau']),('eta',[f'eta_{k+1}' for k in range(W)])]:
        vec[L[k]]=[values[key] for key in labels]
    for k,pr,ix in [('q','q',I),('oa','o_a',A),('orr','o_r',R),('w','w',I),('ga','g_a',A),('gr','g_r',R)]:
        vec[L[k]]=[[values[f'{pr}_{a}_{w+1}'] for a in ix] for w in range(W)]
    return vec

def theatre_check(d,sol):
    if "morning_duration_population" in d and (sol.get("theatre_schedule") or {}).get("recourse_rule")=="observed_morning_schedule":return observed_check(d,sol)
    import numpy as np
    mat,rhs,sense,lb,ub,vt,obj,L=theatre_matrix(d);out=sol.get('theatre_schedule');values=sol.get('decision_values',sol.get('variables'))
    try:
        if values is None and 'variable_names' in sol:values=dict(zip(sol['variable_names'],sol['values'],strict=True))
        if values is not None:vec=theatre_named(d,values,L)
        elif out['recourse_rule']=='earliest_start_exact_overtime_idle_and_empirical_cvar':
            evaluation=dict(d);evaluation['T^{end}']=out.get('evaluation_end',d['T^{end}']);vec,_=theatre_point(evaluation,out['starts'])
            if abs(vec[L['tau']][0]-float(out['tau']))>1e-6:raise ValueError('Submitted VaR differs from the encoded recourse rule')
        elif out['recourse_rule']=='full_source_vector':vec=np.asarray(out['values'],float)
        else:raise ValueError('Unknown theatre schedule')
        if len(vec)!=mat.shape[1] or not np.isfinite(vec).all():raise ValueError('Invalid numerical solution')
        residual=mat@vec-rhs;val=float(obj@vec);claim=float(sol.get('objective_value',sol.get('objective')))
        if not np.isfinite(claim):raise ValueError('Invalid operating theatre cost')
        peak=max(0.,(lb-vec).max(),(vec-ub).max(),np.max(np.abs(vec[vt==b'B']-np.rint(vec[vt==b'B']))),np.where(sense==b'=',abs(residual),residual).max(),abs(val-claim))
        return dict(passed=bool(peak<=1e-5),method='full_SP_CVaR_common_surgery_assignments_and_all_scenario_resource_costs',variables=mat.shape[1],constraints=mat.shape[0],max_violation=float(peak),objective_recomputed=val)
    except (KeyError,TypeError,IndexError,ValueError) as exc:return dict(passed=False,method='full_SP_CVaR_common_surgery_assignments_and_all_scenario_resource_costs',error=str(exc))

def solve_theatre_native(d,limit=3600):
    if "morning_duration_population" in d:return observed_solve(d,limit)
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();limit=min(float(limit),3600.);deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));warm,optimum=theatre_point(d);mat,rhs,sense,lb,ub,vt,original,L=theatre_matrix(d);n0=len(warm);nv=n0+1;nr=len(rhs)+1;mat=sparse.bmat([[mat,None],[sparse.csr_matrix(original),sparse.csc_matrix([[-1.]])]],format='csc');rhs=np.r_[rhs,0.];sense=np.r_[sense,np.array([b'='])];lb=np.r_[lb,optimum-1e-9];ub=np.r_[ub,1e100];vt=np.r_[vt,np.array([b'C'])];obj=np.zeros(nv);obj[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,rhs,sense,lb,ub,vt;model.setAttr('Start',np.r_[warm,optimum]);model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.05));model.optimize()
            if not model.SolCount:raise ValueError(f'No returned native theatre incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'))[:n0];bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,native_objective=model.ObjVal,returned_native_incumbent=True,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,runtime_seconds=model.Runtime,total_solve_limit_seconds=limit,remaining_gurobi_limit=model.Params.TimeLimit)
    canonical,_=theatre_point(d,point[L['s']]);encoding=dict(recourse_rule='earliest_start_exact_overtime_idle_and_empirical_cvar',starts=point[L['s']].tolist(),tau=float(point[L['tau']][0])) if np.max(abs(canonical-point))<1e-7 else dict(recourse_rule='full_source_vector',values=point.tolist());sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=float(original@point),best_bound=bound,independent_bound=optimum,theatre_schedule=encoding,solver_metadata=md);sol['validation']=theatre_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
def theatre_inverse_family(template,rng,spread,scenarios):
    import copy,numpy as np
    if scenarios<1:raise ValueError('At least one duration scenario is required')
    base=copy.deepcopy(template);I=base['I'];W=int(scenarios);raw=np.array([[base['d_i^n'][str(w+1)][i] for i in I] for w in range(base['N'])]);gen=np.random.Generator(np.random.PCG64(rng.getrandbits(63)));anchor=raw[gen.integers(len(raw),size=W)];lo=raw.min(axis=0);hi=raw.max(axis=0);other=np.where(anchor<(hi+lo)/2,hi,lo);u=gen.uniform(.02,.90,(W,len(I)));draw=np.round((1-u)*anchor+u*other,6)
    if len(np.unique(draw,axis=0))!=W:raise ValueError('Source duration range cannot produce enough unique outcomes')
    base['N']=W;base['d_i^n']={str(k+1):dict(zip(I,row.tolist())) for k,row in enumerate(draw)};base['theatre_duration_population']=True
    for i in I:base['c_i^w'][i]*=rng.uniform(1-spread,1+spread)
    base['T^{end}']*=rng.uniform(1.04,1.20);reference=solve_theatre_native(base);I,A,R,n,W,t,gamma,dur,sta,end,*_=theatre_axes(base);finished=sta+dur;w,m=np.unravel_index(finished.argmax(),finished.shape);tight=float(finished[w,m]);final=dict(base);final['T^{end}']=tight;stored=dict(reference['theatre_schedule'],evaluation_end=t);fixed=theatre_check(final,dict(theatre_schedule=stored,objective_value=reference['objective_value']))
    if not fixed['passed']:raise ValueError('Reference schedule breaks the calibrated room-time limit')
    loose=dict(final);loose['T^{end}']=4*tight;newstarts=sta+3*tight;vec,val=theatre_point(loose,newstarts);L,_=theatre_layout(n,W);chall=dict(recourse_rule='earliest_start_exact_overtime_idle_and_empirical_cvar',starts=newstarts.tolist(),tau=float(vec[L['tau']][0]),evaluation_end=4*tight);check=theatre_check(loose,dict(theatre_schedule=chall,objective_value=val));violation=float(newstarts[m]+dur[w,m]-vec[L['orr'][w,m]]-tight)
    if not check['passed'] or violation<=1e-5:raise ValueError('No feasible counterexample to the calibrated end time')
    sol=solve_theatre_native(final);sol['reference_solver_metadata']=reference['solver_metadata'];sol['calibration']=dict(final_factor=tight/t,relaxed_factor=4*tight/t,physical_parameter='T^{end}',objective_parameter='c_i^w',tight_room=R[m],tight_scenario=int(w+1),reference_room_end=t,final_room_end=tight,signed_slack_at_witness=float(tight-finished[w,m]),violation_of_final_row_by_relaxed_feasible_point=violation,relaxed_challenger_valid=True)
    audit=dict(witness_feasible=True,perturbation_rejected=True,variables=sol['solver_metadata']['actual_counts']['variables'],constraints=sol['solver_metadata']['actual_counts']['constraints'],**sol['calibration'],relaxed_feasible_point=chall);return final,dict(theatre_schedule=stored,objective_value=reference['objective_value'],validation_against_final_model=fixed),sol,audit
