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

"""Full unary/McCormick treatment-funding model with a statewide planning bound."""
def treatment_data(d):
    import numpy as np
    cc=d['𝒞'];kk=d['𝒦'];n=len(cc);t=len(kk);N=d['N']
    if N!=int(N) or N<1 or len(set(cc))!=n or len(set(kk))!=t:raise ValueError('Invalid county, period, or facility index')
    def dic(name):return np.asarray([float(d[name][c]) for c in cc])
    def mat(name):return np.asarray([[float(d[name][c][k]) for k in kk] for c in cc])
    B=np.eye(6);E=d['Δ'];beta=d['β'];alpha=d['α'];epsilon=d['ε'];delta=d['δ'];phi=d['φ'];gamma=d['γ'];sigma=d['σ'];zeta=d['ζ'];mu=d['μ']
    B+=E*np.asarray([[-alpha,epsilon,0,0,delta,0],[alpha,-epsilon-gamma-beta,0,0,0,0],[0,beta,-phi,0,0,0],[0,gamma,phi,-zeta-mu,sigma,0],[0,0,0,zeta,-delta-sigma,0],[0,0,0,mu,0,0]])
    e=np.array([0,0,0,-E/d['d'],E/d['d'],0]);state=np.array([d[f'{s}_0'] for s in 'SPIARD']);xprice=d['λ_pr']*dic('c_pr')+d['λ_SVI']*dic('c_SVI');bp=d['λ_Pop']*dic('c_Pop')
    return dict(cc=cc,kk=kk,n=n,t=t,N=int(N),F=dic('n_i'),L=mat('lb_ik'),U=mat('ub_ik'),budget=np.asarray([d['d_k'][k] for k in kk]),B=B,e=e,initial=state,xprice=xprice,bprice=bp,hprice=d['λ_inf'],Aprice=d['λ_A'],Dprice=d['λ_D'],rmin=d['d_min'],smooth=d['θ'])

def treatment_objective(a,x,h,b,states):
    return float(a['xprice']@x+a['hprice']*h+a['bprice']@b.sum(axis=1)+a['Aprice']*sum(states[:,3])+a['Dprice']*states[-1,5])

def treatment_states(a,b,r):
    import numpy as np
    out=[a['initial']];withdrawal=b.sum(axis=0)-a['F']@r
    for k in range(a['t']-1):out.append(a['B']@out[-1]+a['e']*withdrawal[k])
    return np.asarray(out)

def treatment_bound(a):
    import numpy as np
    n,t,N=a['n'],a['t'],a['N'];B=a['B'];e=a['e'];cost=np.array([0.,0.,0.,a['Aprice'],0.,0.]);q=cost.copy();q[-1]+=a['Dprice'];benefit=np.zeros(t)
    for k in reversed(range(t-1)):benefit[k]=q@e;q=B.T@q+cost
    base=q@a['initial'];choice_costs=[];held=[];js=np.arange(1,N+1);Z=1/js[:,None];z0=1/N;v=(Z-z0)/(1-z0) if N>1 else np.zeros_like(Z)
    # For a fixed facility count the four envelope vertices are b at L or U,
    # or the two intersections of the McCormick faces. Dropping the statewide
    # budgets, minimum treatment, smoothness and state bounds gives a lower bound.
    for i in range(n):
        L=a['L'][i];U=a['U'][i];unit=a['bprice'][i]+benefit;rc=-a['F'][i]*benefit;lo=Z*L;best=np.full((N,t),np.inf);chosen_b=np.empty_like(best);chosen_r=np.empty_like(best)
        for tfrac in (np.zeros_like(Z),np.ones_like(Z),v,1-v):
            b=L+(U-L)*tfrac;low=lo+(b-L)*z0+(U-L)*(1-z0)*np.maximum(0,tfrac+v-1);up=lo+(b-L)*z0+(U-L)*(1-z0)*np.minimum(tfrac,v)
            r=np.where(rc>=0,low,up);score=unit*b+rc*r;good=score<best;chosen_b=np.where(good,b,chosen_b);chosen_r=np.where(good,r,chosen_r);best=np.minimum(best,score)
        values=a['xprice'][i]*js+best.sum(axis=1);eligible=js>=a['F'][i]-1e-10;values[~eligible]=np.inf
        # A larger, more expensive count cannot improve the nondecreasing statewide penalty.
        prev=np.r_[np.inf,np.minimum.accumulate(values[:-1])];keep=np.flatnonzero(values<prev);choice_costs.append((js[keep],values[keep]));held.append((chosen_b[keep],chosen_r[keep]))
    if a['hprice']<0:raise ValueError('Negative statewide excess-facility penalty')
    dp=np.array([0.]);parents=[]
    for opts,cs in choice_costs:
        if not len(opts):raise ValueError('No allowable county facility count')
        vnext=np.full(len(dp)+opts[-1],np.inf);back=np.full(len(vnext),-1,np.int32)
        for h,(j,val) in enumerate(zip(opts,cs)):
            test=dp+val;sl=slice(j,j+len(dp));best=vnext[sl];better=test<best;best[better]=test[better];back[sl][better]=h
        dp=vnext;parents.append(back)
    totals=dp+a['hprice']*np.maximum(0,np.arange(len(dp))-N);curr=int(np.argmin(totals));lb=base+totals[curr];b=[];r=[];x=[]
    for i in reversed(range(n)):
        h=parents[i][curr];j=choice_costs[i][0][h];x.append(j);b.append(held[i][0][h]);r.append(held[i][1][h]);curr-=j
    x=np.asarray(x[::-1]);b=np.asarray(b[::-1]);r=np.asarray(r[::-1]);states=treatment_states(a,b,r);h=max(0,int(x.sum()-N));point=dict(facilities=x.tolist(),spending=b.tolist(),treatment_ratios=r.tolist(),states=states.tolist(),excess_facilities=h)
    return point,float(lb)

def payment_terms(d):
    import numpy as np
    s=d["provider_contracts"];n=len(d["𝒞"]);k=len(d["𝒦"]);p=s["providers"];days=s["days_per_quarter"]
    if p<2 or days<2 or s.get("encoding")!="daily-service-payments-v1":raise ValueError("Invalid daily payment contracts")
    rng=np.random.Generator(np.random.PCG64(s["seed"]))
    shares=rng.uniform(.8,1.2,(n,p));shares/=shares.sum(axis=1,keepdims=True)
    # Smoothly varying contract calendars and distinct charges for acceleration.
    pulse=rng.uniform(0,6.28,(n,k,1));calendar=1+.08*np.sin(pulse+np.arange(days)*2*np.pi/days)
    calendar/=calendar.sum(axis=2,keepdims=True)
    share=shares[:,None,:,None]*calendar[:,:,None,:]
    fee=rng.uniform(.1,.32,(n,1,p,1))
    return share,fee


def payment_pack(values):
    import base64,zlib,numpy as np
    return base64.b64encode(zlib.compress(np.asarray(values,"<f8").tobytes(),2)).decode("ascii")


def payment_read(payload,plan):
    import base64,zlib,numpy as np
    if payload.get("encoding")=="contract-calendar":return plan
    if payload.get("encoding")!="daily-f64":raise ValueError("Unknown daily disbursement encoding")
    v=payload["values"]
    if isinstance(v,list):a=np.asarray(v,float)
    else:
        dec=zlib.decompressobj();raw=dec.decompress(base64.b64decode(v,validate=True),plan.size*8+1)
        if len(raw)!=plan.size*8 or not dec.eof or dec.unused_data or dec.unconsumed_tail:raise ValueError("Incorrect number of daily payments")
        a=np.frombuffer(raw,"<f8")
    return a.reshape(plan.shape)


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


def payment_check(d,c):
    return _check_reported_objective(c, _audit_payment_check(d,c))


def _audit_payment_check(d,c):
    import numpy as np
    pt=c["treatment_plan"];share,fee=payment_terms(d)
    b=np.asarray(pt["spending"]);scheduled=b[:,:,None,None]*share
    paid=payment_read(pt["provider_payments"],scheduled)
    if not np.isfinite(paid).all():raise ValueError("Nonfinite treatment payment")
    raw=dict(d);raw.pop("provider_contracts")
    a=treatment_data(raw)
    aggregate=treatment_objective(a,np.array(pt["facilities"]),pt["excess_facilities"],b,np.array(pt["states"]))
    proof=treatment_check(raw,dict(treatment_plan=pt,objective_value=aggregate))
    u=a["U"][:,:,None,None]
    caps=2*u*share
    # This continuity covenant limits day-to-day cuts relative to each provider's quarterly entitlement.
    limit=.30*u*share[:,:,:,1:]
    paid_fee=float((np.maximum(paid-scheduled,0)*fee).sum())
    amount=aggregate+paid_fee
    residual=max(float(proof["max_violation"]),float(np.max(-paid)),float(np.max(paid-caps)),
                 float(np.max(abs(paid.sum(axis=(2,3))-b))),float(np.max(paid[:,:,:,:-1]-paid[:,:,:,1:]-limit)))
    n,k,p,h=share.shape;count=share.size
    return dict(passed=bool(proof["passed"] and residual<=1e-5),objective_recomputed=amount,max_violation=residual,
                acceleration_charge=paid_fee,variables=proof["variables"]+2*count,
                constraints=proof["constraints"]+n*k+count+n*k*p*(h-1),
                method="Reaggregate the provider ledger to each county/quarter, verify the statewide budget and treatment states, every daily contract cap and continuity covenant, and acceleration charges.")


def payment_solve(d,limit=3600):
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    deadline=min(time.monotonic()+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    raw=dict(d);raw.pop("provider_contracts")
    parent=solve_treatment_funding(raw,max(.01,deadline-time.monotonic()))
    pt=dict(parent["treatment_plan"]);b=np.asarray(pt["spending"])
    share,fee=payment_terms(d);n,k,p,h=share.shape;m=share.size;group=n*k
    scheduled=b[:,:,None,None]*share
    upper=treatment_data(raw)["U"][:,:,None,None]
    cap=2*upper*share;drop=.30*upper*share[:,:,:,1:]
    idx=np.arange(m,dtype=np.int32);grid=idx.reshape(share.shape)
    before=grid[:,:,:,:-1].ravel();after=grid[:,:,:,1:].ravel()
    # Variables are provider disbursements and accelerated-payment fee bases.
    termrows=np.r_[np.repeat(np.arange(group),p*h),group+idx,group+idx,group+m+np.arange(len(before)),group+m+np.arange(len(before))]
    termcols=np.r_[idx,idx,m+idx,before,after]
    coeff=np.r_[np.ones(2*m),-np.ones(m),np.ones(len(before)),-np.ones(len(before))]
    nr=group+m+len(before);nv=2*m
    mx=sparse.coo_matrix((coeff,(termrows,termcols)),shape=(nr,nv)).tocsc()
    del termrows,termcols,coeff
    rhs=np.r_[b.ravel(),scheduled.ravel(),drop.ravel()]
    costs=np.r_[np.zeros(m),np.broadcast_to(fee,share.shape).ravel()]
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=costs,ub=np.r_[cap.ravel(),np.full(m,gp.GRB.INFINITY)],
                          rhs=rhs,sense=np.r_[np.full(group,b"="),np.full(nr-group,b"<")],constr_csc=(mx.data,mx.indices,mx.indptr)) as model:
            del mx,rhs,costs
            model.Params.Method=0;model.Params.LPWarmStart=1
            model.setAttr("PStart",np.r_[scheduled.ravel(),np.zeros(m)]);model.setAttr("DStart",np.zeros(nr))
            model.Params.TimeLimit=max(0,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise RuntimeError(f"No provider ledger: native status {model.Status}")
            result=np.asarray(model.getAttr("X"))[:m].reshape(share.shape);charge=float(model.ObjVal)
            md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),solver_seconds=model.Runtime,
                    aggregate_native=parent["solver_metadata"],returned_native_incumbent=True)
    pt["provider_payments"]=dict(encoding="contract-calendar") if np.array_equal(result,scheduled) else dict(encoding="daily-f64",values=payment_pack(result))
    sol=dict(status="optimal" if md["raw_status"]==2 and parent["status"]=="optimal" and abs(charge)<1e-6 else "feasible_not_proven_optimal",
             objective=parent["objective"]+charge,best_bound=parent["best_bound"],treatment_plan=pt,solver_metadata=md,
             optimality_certificate=dict(aggregate_bound=parent["best_bound"],daily_charge=charge,
             method="Positive acceleration charges cannot reduce the county model objective. The contractual calendar attains zero extra cost at its optimized statewide allocations."))
    proof=payment_check(d,sol);sol["validation"]=proof
    if not proof["passed"]:raise ValueError(proof)
    md.update(source_variables=proof["variables"],source_constraints=proof["constraints"],reduced_model=md["actual_counts"])
    return sol

def treatment_check(d,candidate):
    if "provider_contracts" in d:return payment_check(d,candidate)
    return _check_reported_objective(candidate, _audit_treatment_check(d,candidate))


def _audit_treatment_check(d,candidate):
    import numpy as np
    try:
        a=treatment_data(d);n,t,N=a['n'],a['t'],a['N'];cc,kk=a['cc'],a['kk'];J=np.arange(1,N+1);dec=candidate.get('decision_values',candidate.get('variables'));pt=candidate.get('treatment_plan')
        if dec is None:
            x=np.array(pt['facilities'],float);h=float(pt['excess_facilities']);b=np.array(pt['spending'],float);r=np.array(pt['treatment_ratios'],float);state=np.array(pt['states'],float);z=1/x;p=x[:,None]==J;o=p*z[:,None]
        else:
            x=np.array([dec['x_'+c] for c in cc],float);z=np.array([dec['z_'+c] for c in cc],float);h=float(dec['h']);b=np.array([[dec[f'bar_d_{c}_{k}'] for k in kk] for c in cc],float);r=np.array([[dec[f'r_{c}_{k}'] for k in kk] for c in cc],float);state=np.array([[dec[s+'_'+k] for s in 'SPIARD'] for k in kk],float)
            p=np.array([[dec[f'p_{c}_{j}'] for j in J] for c in cc],float);o=np.array([[dec[f'o_{c}_{j}'] for j in J] for c in cc],float)
        if (x.shape,z.shape,p.shape,o.shape,b.shape,r.shape,state.shape)!=((n,),(n,),(n,N),(n,N),(n,t),(n,t),(t,6)):raise ValueError('Incorrect plan dimensions')
        p=p.astype(float,copy=False);v=0.
        def le(arr):
            nonlocal v
            arr=np.asarray(arr,dtype=float)
            if not np.isfinite(arr).all():raise ValueError('Nonfinite treatment decision')
            if arr.size:v=max(v,float(arr.max()))
        le(np.abs(x-np.rint(x)));le(1-x);le(x-N);le(1/N-z);le(z-1);le(-h);le(x.sum()-N-h);le(a['F']-x);le(np.abs(x-p@J));le(p.sum(axis=1)-1);le(np.abs(1-o@J));le(abs(p-p.round()));le(-p);le(p-1);le(-o);le(o-1)
        le(p/N-o);le(p+z[:,None]-1-o);le(o-p);le(o-z[:,None]-p/N+1/N);le(-b);le(-r);le(b.sum(axis=0)-a['budget']);le(a['rmin']-r);le(a['L']-b);le(b-a['U']);le(a['L']*z[:,None]+(b-a['L'])/N-r);le(a['U']*z[:,None]+b-a['U']-r);le(r-a['U']*z[:,None]-(b-a['U'])/N);le(r-b-a['L']*z[:,None]+a['L']);le(b[:,:-1]-b[:,1:]-a['smooth']);le(-state);le(abs(state[0]-a['initial']))
        withdrawal=b.sum(axis=0)-a['F']@r;le(abs(state[1:]-(state[:-1]@a['B'].T+withdrawal[:-1,None]*a['e'])));obj=treatment_objective(a,x,h,b,state)
        return dict(passed=v<=1e-5,method='every_unary_inverse_McCormick_quarterly_budget_and_state_recurrence',variables=2*n+1+2*n*t+2*n*N+6*t,constraints=1+4*n+4*n*N+t+7*n*t+n*(t-1)+6*t,max_violation=v,objective_recomputed=obj)
    except (IndexError,KeyError,ValueError,TypeError) as exc:return dict(passed=False,method='all_treatment_rows',error=str(exc))

def solve_treatment_funding(d,time_limit=3600):
    if "provider_contracts" in d:return payment_solve(d,time_limit)
    import time,os,numpy as np,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    a=treatment_data(d);n,t,N=a['n'],a['t'],a['N'];pt,bound=treatment_bound(a)
    x=np.asarray(pt['facilities']);b=np.asarray(pt['spending']);r=np.asarray(pt['treatment_ratios']);state=np.asarray(pt['states']);h=pt['excess_facilities'];upper=treatment_objective(a,x,h,b,state)
    warm_check=treatment_check(d,dict(treatment_plan=pt,objective_value=upper))
    if not warm_check['passed']:
        # One facility per source county, spending at the local lower bound,
        # reproduces the no-new-facility treatment trajectory of these inputs.
        x=np.maximum(1,np.ceil(a['F'])).astype(int);b=a['L'].copy();r=b/x[:,None];state=treatment_states(a,b,r);h=max(0,int(x.sum()-N));upper=treatment_objective(a,x,h,b,state);pt=dict(facilities=x.tolist(),spending=b.tolist(),treatment_ratios=r.tolist(),states=state.tolist(),excess_facilities=h)
        check=treatment_check(d,dict(treatment_plan=pt,objective_value=upper))
        if not check['passed']:raise ValueError(('No feasible statewide funding start',check))
    I=np.arange(n,dtype=np.int32);K=np.arange(t,dtype=np.int32);J=np.arange(1,N+1,dtype=np.int32);cx=I;cz=n+I;ch=2*n;cb=ch+1+np.arange(n*t,dtype=np.int32).reshape(n,t);cr=cb+n*t;cp=cr[-1,-1]+1+np.arange(n*N,dtype=np.int32).reshape(n,N);co=cp+n*N;cv=co[-1,-1]+1+np.arange(t*6,dtype=np.int32).reshape(t,6);nvar=int(cv[-1,-1]+2);ct=nvar-1
    termr=[];termc=[];termv=[];senses=[];right=[];rc=0
    def term(row,col,val):
        rr,cc,vv=np.broadcast_arrays(row,col,val);termr.append(rr.astype(np.int32,copy=False).ravel());termc.append(cc.astype(np.int32,copy=False).ravel());termv.append(vv.astype(float,copy=False).ravel())
    def rows(shape,sense,rhs):
        nonlocal rc
        count=int(np.prod(shape));out=np.arange(rc,rc+count,dtype=np.int32).reshape(shape);rc+=count;senses.append(np.full(count,sense));right.append(np.broadcast_to(rhs,shape).astype(float,copy=False).ravel());return out
    rr=rows((1,),b'<',N);term(rr,cx,1);term(rr,ch,-1)
    rr=rows((n,),b'>',a['F']);term(rr,cx,1)
    rr=rows((n,),b'=',0);term(rr,cx,1);term(rr[:,None],cp,-J)
    rr=rows((n,),b'<',1);term(rr[:,None],cp,1)
    rr=rows((n,),b'=',1);term(rr[:,None],co,J)
    shp=(n,N)
    rr=rows(shp,b'>',0);term(rr,co,1);term(rr,cp,-1/N)
    rr=rows(shp,b'>',-1);term(rr,co,1);term(rr,cp,-1);term(rr,cz[:,None],-1)
    rr=rows(shp,b'<',0);term(rr,co,1);term(rr,cp,-1)
    rr=rows(shp,b'<',-1/N);term(rr,co,1);term(rr,cz[:,None],-1);term(rr,cp,-1/N)
    rr=rows((t,),b'<',a['budget']);term(rr[None,:],cb,1)
    shp=(n,t);L=a['L'];U=a['U'];rr=rows(shp,b'>',a['rmin']);term(rr,cr,1);rr=rows(shp,b'>',L);term(rr,cb,1);rr=rows(shp,b'<',U);term(rr,cb,1)
    rr=rows(shp,b'>',-L/N);term(rr,cr,1);term(rr,cz[:,None],-L);term(rr,cb,-1/N)
    rr=rows(shp,b'>',-U);term(rr,cr,1);term(rr,cz[:,None],-U);term(rr,cb,-1)
    rr=rows(shp,b'<',-U/N);term(rr,cr,1);term(rr,cz[:,None],-U);term(rr,cb,-1/N)
    rr=rows(shp,b'<',-L);term(rr,cr,1);term(rr,cz[:,None],-L);term(rr,cb,-1)
    rr=rows((n,t-1),b'<',a['smooth']);term(rr,cb[:,:-1],1);term(rr,cb[:,1:],-1)
    rr=rows((6,),b'=',a['initial']);term(rr,cv[0],1)
    rr=rows((t-1,6),b'=',0);term(rr,cv[1:],1)
    for j in range(6):
        for l in np.flatnonzero(a['B'][j]):term(rr[:,j],cv[:-1,l],-a['B'][j,l])
        if a['e'][j]:
            term(rr[None,:,j],cb[:,:-1],-a['e'][j]);term(rr[None,:,j],cr[:,:-1],a['e'][j]*a['F'][:,None])
    rr=rows((1,),b'=',0);term(rr,cx,a['xprice']);term(rr,cb,a['bprice'][:,None]);term(rr,cv[:,3],a['Aprice']);term(rr,cv[-1,5],a['Dprice']);term(rr,ch,a['hprice']);term(rr,ct,-1)
    mat=sparse.coo_matrix((np.concatenate(termv),(np.concatenate(termr),np.concatenate(termc))),shape=(rc,nvar)).tocsc();del termr,termc,termv
    sense=np.concatenate(senses);rhs=np.concatenate(right);del senses,right;vt=np.full(nvar,b'C');vt[cx]=b'I';vt[cp]=b'B';lb=np.zeros(nvar);lb[cx]=1;lb[cz]=1/N;lb[ct]=bound-1e-7;ub=np.full(nvar,gp.GRB.INFINITY);ub[cx]=N;ub[cz]=1;ub[cp]=ub[co]=1;obj=np.zeros(nvar);obj[ct]=1;warm=np.zeros(nvar)
    warm[cx]=x;warm[cz]=1/x;warm[ch]=h;warm[cb]=b;warm[cr]=r;warm[cp[I,x-1]]=1;warm[co[I,x-1]]=1/x;warm[cv]=state;warm[ct]=upper
    error=mat@warm-rhs;error[sense==b'=']=np.abs(error[sense==b'=']);error[sense==b'>']*=-1
    if max(error)>1e-5:raise ValueError(('full native start',int(error.argmax()),max(error)))
    del error
    memory=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',memory['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nvar,numconstrs=rc,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,lb,ub,vt,sense,rhs;m.setAttr('Start',warm);del warm
            m.Params.MIPGap=1e-8;m.Params.NodefileStart=.5;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(12.,limit*.05));m.optimize()
            if not m.SolCount:raise ValueError(('No native treatment allocation',m.Status))
            val=np.asarray(m.getAttr('X'));native=m.ObjVal;best=max(bound,m.ObjBound);md=dict(actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),raw_status=m.Status,native_incumbents=m.SolCount,native_objective=native,independent_lower_bound=bound,native_best_bound=m.ObjBound,total_solve_limit_seconds=limit,remaining_gurobi_limit=m.Params.TimeLimit,peak_allocated_GB=m.MaxMemUsed,host_memory=memory,runtime_seconds=m.Runtime)
    selected=np.rint(val[cx]).astype(int);z=1/selected;one=J==selected[:,None];deviation=max(float(np.max(abs(val[cp]-one))),float(np.max(abs(val[co]-z[:,None]*one))),float(np.max(abs(val[cz]-z))))
    if deviation>1e-5:raise ValueError(('Native unary indicator or reciprocal mismatch',deviation))
    pt=dict(facilities=selected.tolist(),spending=val[cb].tolist(),treatment_ratios=val[cr].tolist(),states=val[cv].tolist(),excess_facilities=float(val[ch]))
    out=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective=native,best_bound=best,mip_gap=max(0.,native-best)/max(1.,abs(native)),treatment_plan=pt,solver_metadata=md);out['validation']=treatment_check(d,out)
    if not out['validation']['passed']:raise ValueError(out['validation'])
    return out
