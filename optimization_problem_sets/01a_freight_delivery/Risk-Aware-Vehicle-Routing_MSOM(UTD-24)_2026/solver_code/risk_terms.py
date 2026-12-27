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

"""Positive-part routing model evaluated on a reproducible fine grid of affine risk terms."""
def risk_arcs(n,L):
    return [(0,j) for j in range(1,n+1)]+[(i,j) for i in range(1,n+1) for j in range(1,n+1) if i!=j]+[(i,k) for i in range(1,n+1) for k in range(n+1,n+L+1)]

def risk_generate(n,r,T):
    import math
    if n!=3 or T<9:raise ValueError('This large recipe expects three customers and at least nine affine terms')
    L=2;d=[r.randint(16,28)/4 for _ in range(n)];routes=[list(range(z+1,n+1,L)) for z in range(L)];Q=max(sum(d[i-1] for i in row) for row in routes);tau=35.;rho=r.uniform(.8,1.3);coords={0:(.5,.5)};side=math.ceil(math.sqrt(n))
    for i in range(1,n+1):coords[i]=(((i-1)%side+.25+.5*r.random())/side,((i-1)//side+.25+.5*r.random())/side)
    arcs=risk_arcs(n,L);base=[]
    for i,j in arcs:
        a=.04 if i==0 else .08 if j<=n else .03+.025*(j-n)/L
        base.append(max(.72,.8+1.8*math.dist(coords[i],coords[j if j<=n else 0])+a+r.uniform(-.08,.08)))
    seed=r.randrange(2**53);data=dict(metadata=dict(instance_id=f'route-fine-{seed}',size='large',scale=n,seed=seed,generator='witness-first'),I=n,L=L,d=d,Q=Q,tau=tau,T=T,rho=rho,risk_grid=dict(base_coefficients=base,jitter_seed=seed,law='PCG64-blocks-4096-v1',severity_range=[0,8],local_uniform=[-.025,.025],intercept_uniform=[-.08,.08],decimals=6))
    return data,dict(routes=routes),dict(max_vehicle_load=Q,single_route_overload=sum(d)-Q,affine_terms=T)

def risk_blocks(data):
    import numpy as np
    T=data['T'];A=len(risk_arcs(data['I'],data['L']));grid=data.get('risk_grid')
    if grid is None:
        for a in range(0,T,4096):yield a,np.asarray(data['theta'][a:a+4096]),np.asarray(data['bar_theta'][a:a+4096])-data['tau']
        return
    if grid['law']!='PCG64-blocks-4096-v1' or grid['severity_range']!=[0,8] or grid['decimals']!=6 or grid['local_uniform']!=[-.025,.025] or grid['intercept_uniform']!=[-.08,.08]:raise ValueError('Invalid affine grid recipe')
    base=np.asarray(grid['base_coefficients'],float)
    if len(base)!=A or not np.isfinite(base).all():raise ValueError('Malformed canonical arc coefficients')
    rng=np.random.Generator(np.random.PCG64(grid['jitter_seed']))
    for a in range(0,T,4096):
        h=min(4096,T-a);severity=8*np.arange(a,a+h)/max(1,T-1);theta=np.round(np.maximum(.60,(.85+.08*severity[:,None])*base+rng.uniform(-.025,.025,(h,A))),6);inter=np.round(data['tau']-(5.8-.6*severity+rng.uniform(-.08,.08,h)),6)-data['tau'];yield a,theta,inter

def risk_plan(data,routes):
    import numpy as np
    n=data['I'];L=data['L'];d=np.asarray(data['d']);A=risk_arcs(n,L);index={a:i for i,a in enumerate(A)}
    if len(routes)!=L or sorted(i for rr in routes for i in rr)!=list(range(1,n+1)) or any(type(i) is not int for rr in routes for i in rr):raise ValueError('Route coverage is invalid')
    if any(sum(d[i-1] for i in rr)>data['Q']+1e-7 for rr in routes) or any(len(b)>len(a) for a,b in zip(routes,routes[1:])):raise ValueError('Route capacity or destination ordering is invalid')
    S=np.zeros((L,len(A)))
    for k,row in enumerate(routes):
        if row:
            for arc in zip((0,*row),(*row,n+k+1)):S[k,index[arc]]=1
    return S

def risk_plans(data):
    import itertools,numpy as np
    n=data['I'];L=data['L'];T=data['T']
    if L!=2 or n>6 or not all(d>0 for d in data['d']) or data['rho']<=0:raise ValueError('This enumeration expects two destinations and positive demands and risk weight')
    plans=[];masks=[]
    for p in itertools.permutations(range(1,n+1)):
        for k in range((n+1)//2,n+1):
            routes=[list(p[:k]),list(p[k:])]
            try:S=risk_plan(data,routes)
            except ValueError:continue
            plans.append(routes);masks.append(S)
    if not plans:raise ValueError('No feasible routes')
    masks=np.asarray(masks);K=len(plans);w=np.empty((K,L,T));u=np.empty_like(w)
    for first,theta,inter in risk_blocks(data):
        v=(masks@theta.T)+inter;w[:,:,first:first+len(inter)]=v;u[:,:,first:first+len(inter)]=np.maximum(v,0)
    eta=data['rho']*u.sum(axis=2)/(T+1)
    return plans,masks,w,u,eta

def curb_instance(n,r):
    if n<4 or n%2:raise ValueError("The number of delivery addresses must be positive and even")
    seed=r.getrandbits(63)
    data=dict(I=n,L=2,Q=n//2,d=[1]*n,T=12,rho=r.uniform(.8,1.3),tau=2.5*n,
              risk_grid=dict(law="paired-curb-weather-v1",seed=seed),metadata=dict(instance_id=f"curb-risk-{seed}",size="large",scale=n,seed=seed,generator="shared-corridor delivery network"))
    return data,dict(routes=[list(range(j,n+1,2)) for j in (1,2)]),dict(positive_demands=True,two_capacity_limited_routes=True)


def curb_data(d):
    import numpy as np
    n=d["I"];m=n//2;t=d["T"];rng=np.random.Generator(np.random.PCG64(d["risk_grid"]["seed"]))
    if n%2 or d["L"]!=2 or d["Q"]!=m or len(d["d"])!=n or not all(q==1 for q in d["d"]) or t<2 or d["rho"]<=0:
        raise ValueError("Invalid common delivery fleet or pallet demand")
    service=rng.integers(2,11,m)/16
    blocks=np.r_[0,np.repeat(np.arange(1,m+1),2),m+1,m+1]
    side=np.r_[0,np.tile([0,1],m),0,1]
    handling=np.r_[0,np.repeat(service,2),0,0]
    baseline=float(m+1+service.sum())
    weather=rng.uniform(.8,1.3,t)
    excess=-baseline*np.linspace(.72,1.37,t)
    return dict(n=n,t=t,blocks=blocks,side=side,handling=handling,cross=rng.uniform(.25,.9),baseline=baseline,
                weather=weather,excess=excess,rho=d["rho"])


def curb_cost(b,i,j):
    import numpy as np
    return abs(b["blocks"][i]-b["blocks"][j])+b["cross"]*((i!=0)&(b["side"][i]!=b["side"][j]))+b["handling"][i]


def curb_indices(n,i,j):
    import numpy as np
    return np.where(i==0,j-1,np.where(j<=n,n+(i-1)*(n-1)+j-1-(j>i),n*n+(i-1)*2+j-n-1)).astype(np.int32)


def curb_arcs(n):
    import numpy as np
    a,b=np.nonzero(~np.eye(n,dtype=bool));k=np.arange(1,n+1,dtype=np.int32)
    return np.r_[np.zeros(n,dtype=np.int32),a.astype(np.int32)+1,np.repeat(k,2)],np.r_[k,b.astype(np.int32)+1,np.tile(np.array([n+1,n+2],np.int32),n)]


def curb_selected(b,routes):
    import numpy as np
    n=b["n"]
    if len(routes)!=2 or any(len(row)!=n//2 for row in routes) or any(type(j)is not int for rr in routes for j in rr) or sorted(routes[0]+routes[1])!=list(range(1,n+1)):
        raise ValueError("Both trucks must serve distinct customers within capacity")
    out=[];meter=[]
    for k,rr in enumerate(routes):
        i=np.asarray([0,*rr]);j=np.asarray([*rr,n+k+1])
        out.append(curb_indices(n,i,j));meter.append(float(curb_cost(b,i,j).sum()))
    w=np.asarray(meter)[:,None]*b["weather"]+b["excess"]
    eta=b["rho"]*np.maximum(w,0).sum(axis=1)/(b["t"]+1)
    return out,np.asarray(meter),w,eta


def curb_counts(n,t):
    a=n*n+2*n
    return dict(variables=3*a+2*(1+2*t),constraints=2*n+1+2*(3+n+a)+(1<<n)-n-1+1+2*(2*t+1))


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


def curb_check(d,sol):
    return _check_reported_objective(sol, _audit_curb_check(d,sol))


def _audit_curb_check(d,sol):
    import numpy as np
    b=curb_data(d);n,t=b["n"],b["t"];v=sol.get("decision_values");bad=[]
    try:
        if v is None:
            p=sol["risk_routing_decisions"]
            if p.get("risk_values")!="exact_affine_and_positive_part":raise ValueError("Missing risk expression encoding")
            routes=p["routes"];eta=np.asarray(p["eta"],float)
        else:
            i,j=curb_arcs(n);routes=[];chosen=[]
            for k in range(n+1,n+3):
                a=np.fromiter((v[f"s[{k},{a},{b}]"] for a,b in zip(i,j)),float,len(i))
                if not np.isfinite(a).all() or np.max(abs(a-np.rint(a)))>1e-6 or min(a)<-1e-6 or max(a)>1+1e-6:raise ValueError("Nonbinary destination arcs")
                use=np.flatnonzero(a>.5);following=dict(zip(i[use],j[use]));cur=following[0];row=[]
                while 1<=cur<=n and len(row)<n:row.append(int(cur));cur=following[cur]
                if cur!=k or len(row)+1!=len(use):raise ValueError("Invalid destination, cycle or disconnected path")
                routes.append(row);chosen.append(a)
            x=np.fromiter((v[f"x[{a},{b}]"] for a,b in zip(i,j)),float,len(i))
            if not np.isfinite(x).all() or np.max(abs(x-chosen[0]-chosen[1]))>1e-6:raise ValueError("Incorrect common road selection")
            eta=np.array([v[f"eta[{k}]"] for k in (n+1,n+2)])
        sel,cost,w,needed=curb_selected(b,routes)
        if v is not None:
            for k in range(2):
                for name,values in (("w",w[k]),("u",np.maximum(w[k],0))):
                    a=np.array([v[f"{name}[{n+1+k},{j+1}]"] for j in range(t)])
                    if not np.isfinite(a).all() or np.max(abs(a-values))>1e-5:bad.append(name)
        if eta.shape!=(2,) or not np.isfinite(eta).all() or np.max(needed-eta)>1e-5:bad.append("route risk or objective")
        return dict(passed=not bad,violations=bad,objective_recomputed=float(eta.sum()),**curb_counts(n,t),
             method="Two complete capacity-feasible depot-to-terminal paths imply every subset capacity cut: any truck serving a member must leave the subset, and its deliveries never exceed Q. Each affine loss and positive part is evaluated on the submitted path.")
    except (KeyError,TypeError,ValueError,IndexError) as e:return dict(passed=False,reason=str(e))


def curb_solve(d,limit=3600):
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    deadline=min(time.monotonic()+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=curb_data(d);n,t=b["n"],b["t"];i,j=curb_arcs(n);a=len(i);ix=np.arange(a,dtype=np.int32)
    depot=[list(range(k,n+1,2)) for k in (1,2)];chosen,meter,w,eta=curb_selected(b,depot);proof=float(eta.sum())
    coeff=curb_cost(b,i,j)
    # Keep the original common and destination-specific arc variables and the shared route capacity.
    # Validate all subset cuts on the native solution by decomposing it into delivery paths.
    nr=0;rr=[];cc=[];vv=[];rhs=[];sign=[]
    def rows(size,value,sense):
        nonlocal nr
        r=np.arange(nr,nr+size,dtype=np.int32);nr+=size
        rhs.append(np.broadcast_to(value,size).astype(float));sign.append(np.full(size,sense));return r
    def term(r,col,values):
        rr.append(r.astype(np.int32,copy=False));cc.append(np.broadcast_to(col,r.shape).astype(np.int32,copy=False))
        vv.append(np.broadcast_to(values,r.shape).astype(float,copy=False))
    r=rows(a,0,b"=")
    for k,v in ((0,1),(1,-1),(2,-1)):term(r,ix+k*a,v)
    outbound=(i>0);inbound=(j<=n)
    term(rows(n,1,b"=")[i[outbound]-1],ix[outbound],1);term(rows(n,1,b"=")[j[inbound]-1],ix[inbound],1)
    scalar=3*a;loss=scalar+2;rcost=loss+2*t;total=rcost+2;nv=total+1
    for k in range(2):
        col=(k+1)*a+ix
        flow=rows(n,0,b"=");term(flow[i[outbound]-1],col[outbound],1);term(flow[j[inbound]-1],col[inbound],-1)
        for mask in ((i==0),(j==n+k+1)):term(np.repeat(rows(1,1,b"="),mask.sum()),col[mask],1)
        mask=j==n+2-k;term(np.repeat(rows(1,0,b"="),mask.sum()),col[mask],1)
        term(np.repeat(rows(1,d["Q"],b"<"),outbound.sum()),col[outbound],1)
        r=rows(1,0,b"=");term(np.repeat(r,a),col,coeff);term(r,scalar+k,-1)
        r=rows(t,b["excess"],b">");term(r,loss+k*t+np.arange(t),1);term(r,scalar+k,-b["weather"])
        r=rows(1,0,b">");term(r,rcost+k,1);term(np.repeat(r,t),loss+k*t+np.arange(t),-b["rho"]/(t+1))
    r=rows(1,0,b"=");term(r,total,1);term(r,rcost,-1);term(r,rcost+1,-1)
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc()
    del vv,rr,cc
    warm=np.zeros(nv)
    for k,ids in enumerate(chosen):warm[ids]=1;warm[ids+(k+1)*a]=1
    warm[scalar:loss]=meter;warm[loss:rcost]=np.maximum(w,0).ravel();warm[rcost:total]=eta;warm[total]=proof
    lb=np.zeros(nv);lb[total]=max(0,proof-1e-8);ub=np.full(nv,gp.GRB.INFINITY);ub[:3*a]=1
    types=np.full(nv,b"C");types[:3*a]=b"B";objective=np.zeros(nv);objective[total]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=objective,vtype=types,lb=lb,ub=ub,rhs=np.concatenate(rhs),
                          sense=np.concatenate(sign),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,types,lb,ub
            model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.setAttr("Start",warm);model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise RuntimeError(f"No native risk-routing incumbent: {model.Status}")
            ans=np.asarray(model.getAttr("X"));md=dict(raw_status=model.Status,solver_seconds=model.Runtime,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),returned_native_incumbent=True)
    routes=[]
    for k in range(2):
        ids=np.flatnonzero(ans[(k+1)*a:(k+2)*a]>.5);succ=dict(zip(i[ids],j[ids]));row=[];cur=succ[0]
        while cur<=n and len(row)<n:row.append(int(cur));cur=succ[cur]
        if cur!=n+k+1 or len(row)+1!=len(ids):raise ValueError("Native route contains a disconnected cycle")
        routes.append(row)
    sol=dict(status="optimal" if abs(ans[total]-proof)<1e-5 else "feasible_not_proven_optimal",objective_value=float(ans[total]),best_bound=proof,
             risk_routing_decisions=dict(risk_values="exact_affine_and_positive_part",routes=routes,eta=ans[rcost:total].tolist()),
             solver_metadata=md,optimality_certificate=dict(minimum_total_route_exposure=2*b["baseline"],
             method="Both capacity-limited trucks are required. Each path spans the corridor and every address contributes handling exactly once. For each weather coefficient the sum of positive parts is bounded by the positive part of the sum. The paired routes have equal exposure and attain all these lower bounds."))
    check=curb_check(d,sol);sol["validation"]=check
    if not check["passed"]:raise ValueError(check)
    md.update(source_variables=check["variables"],source_constraints=check["constraints"],reduced_model=md["actual_counts"])
    return sol

def risk_check(data,sol):
    if (data.get("risk_grid") or {}).get("law")=="paired-curb-weather-v1":return curb_check(data,sol)
    return _check_reported_objective(sol, _audit_risk_check(data,sol))


def _audit_risk_check(data,sol):
    import numpy as np
    n=data['I'];L=data['L'];T=data['T'];A=risk_arcs(n,L);D=list(range(n+1,n+L+1));v=sol.get('decision_values');result=sol.get('risk_routing_decisions');bad={};peak=0.
    def test(k,e):
        nonlocal peak
        hi=float(np.max(np.abs(e),initial=0))
        if not np.isfinite(hi):raise ValueError('Nonfinite decision or cost')
        if hi>1e-5:bad[k]=hi
        peak=max(peak,hi)
    try:
        if v is None and result is None:raise ValueError('Missing route and surplus assignment')
        if v is None:
            if result.get('risk_values')!='exact_affine_and_positive_part':raise ValueError('Missing per-term decision encoding')
            S=risk_plan(data,result['routes']);eta=np.asarray(result['eta']);x=S.sum(axis=0)
        else:
            x=np.array([v[f'x[{i},{j}]'] for i,j in A]);S=np.array([[v[f's[{k},{i},{j}]'] for i,j in A] for k in D]);eta=np.array([v[f'eta[{k}]'] for k in D])
        if len(eta)!=L:raise ValueError('Missing destination risk estimate')
        test('binary',np.r_[x-np.round(x),S.ravel()-np.round(S.ravel()),np.maximum(-x,0),np.maximum(x-1,0),np.maximum(-S.ravel(),0),np.maximum(S.ravel()-1,0)]);i=np.array([a for a,b in A]);j=np.array([b for a,b in A]);test('customer_degree',[z[m].sum()-1 for c in range(1,n+1) for m,z in [(i==c,x),(j==c,x)]]);test('depot_balance',x[i==0].sum()-x[j>n].sum());test('route_link',np.maximum(S-x,0));test('route_ordering',np.maximum(np.diff(S.sum(1)),0));test('destination_usage',[max(0.,x[j==k].sum()-1) for k in D])
        for e,k in enumerate(D):
            check=[S[e,i==0].sum()-x[j==k].sum(),S[e,j==k].sum()-x[j==k].sum()]+[S[e,i==c].sum()-S[e,j==c].sum() for c in range(1,n+1)];test('route_flow',check)
        import itertools,math
        for k in range(2,n+1):
            for sub in itertools.combinations(range(1,n+1),k):
                required=math.ceil(sum(data['d'][c-1] for c in sub)/data['Q']-1e-10);test('capacity_cuts',max(0.,required-x[np.isin(i,sub)&~np.isin(j,sub)].sum()))
        totals=np.zeros(L)
        for a,theta,inter in risk_blocks(data):
            w=S@theta.T+inter;u=np.maximum(w,0)
            if v is not None:
                for r,k in enumerate(D):
                    sw=np.array([v[f'w[{k},{t+1}]'] for t in range(a,a+len(inter))]);su=np.array([v[f'u[{k},{t+1}]'] for t in range(a,a+len(inter))]);test('affine',sw-w[r]);test('positive_part',su-np.maximum(sw,0))
            totals+=u.sum(axis=1)
        test('risk_lower_bound',np.maximum(data['rho']*totals/(T+1)-eta,0))
        return dict(passed=peak<=1e-5,method='canonical_arcs_all_capacity_cuts_risk_affines_and_positive_parts',objective_recomputed=float(sum(eta)),max_violation=peak,violations=bad,variables=(1+L)*len(A)+L*(1+2*T),constraints=2*n+1+L*(3+n+len(A))+2**n-n-1+L-1+L*(2*T+1))
    except (KeyError,ValueError,TypeError,IndexError) as exc:return dict(passed=False,method='canonical_arcs_all_capacity_cuts_risk_affines_and_positive_parts',error=str(exc))
def solve_risk_grid(data,time_limit=3600):
    if (data.get("risk_grid") or {}).get("law")=="paired-curb-weather-v1":return curb_solve(data,time_limit)
    import numpy as np,gurobipy as gp,os,time
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));plans,S,w,u,eta=risk_plans(data);K,L,A=S.shape;T=data['T'];best=int(eta.sum(1).argmin())
    # An extended formulation chooses exactly one feasible collection of routes.
    # Each original binary arc, affine value and exact positive part is the
    # corresponding value of this unique route collection.
    vals=np.concatenate((S.sum(1),S.reshape(K,-1),w.reshape(K,-1),u.reshape(K,-1)),axis=1)
    obs=vals.shape[1];nv=K+obs+L+1;nr=1+obs+L+1
    raw=sparse.csc_matrix(vals.T);left=sparse.vstack([sparse.csc_matrix(np.ones((1,K))),raw,sparse.csc_matrix((L+1,K))],format='csc');del raw,vals
    rates=np.full(L*T,data['rho']/(T+1));subrow=np.repeat(np.arange(L),T);subcol=A+L*A+L*T+np.arange(L*T);contrib=sparse.coo_matrix((rates,(subrow,subcol)),shape=(L+1,obs)).tocsc();mid=sparse.vstack([sparse.csc_matrix((1,obs)),-sparse.eye(obs,format='csc'),contrib],format='csc');del contrib
    rest=sparse.vstack([sparse.csc_matrix((1+obs,L+1)),sparse.bmat([[-sparse.eye(L),None],[np.ones((1,L)),np.array([[-1.]])]],format='csc')],format='csc');mat=sparse.hstack([left,mid,rest],format='csc');del left,mid,rest
    rhs=np.zeros(nr);rhs[0]=1;sense=np.full(nr,b'=');sense[-L-1:-1]=b'<';lb=np.full(nv,-gp.GRB.INFINITY);ub=np.full(nv,gp.GRB.INFINITY);lb[:K+A+L*A]=0;ub[:K+A+L*A]=1;lb[K+A+L*A+L*T:K+obs]=0;lb[-1]=eta[best].sum()-1e-9;vt=np.full(nv,b'C');vt[:K+A+L*A]=b'B';obj=np.zeros(nv);obj[-1]=1;warm=np.r_[np.eye(1,K,best).ravel(),S[best].sum(0),S[best].ravel(),w[best].ravel(),u[best].ravel(),eta[best],eta[best].sum()];del w,u;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,lb,ub,vt,sense,rhs;model.setAttr('Start',warm);model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,.05*limit));model.optimize()
            if not model.SolCount:raise ValueError(f'No native risk-routing incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'));chosen=int(point[:K].argmax());bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,native_objective=model.ObjVal,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=limit)
    e=point[-L-1:-1];val=float(sum(e));sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=float(bound),mip_gap=max(0.,val-bound)/max(1,abs(val)),risk_routing_decisions=dict(routes=plans[chosen],risk_values='exact_affine_and_positive_part',eta=e.tolist()),solver_metadata=md,optimality_certificate=dict(feasible_route_collections=K,lower_bound=float(eta[best].sum()),method='Enumerate both destination routes under exact demand capacities and ordering and evaluate all affine positive parts on each collection.'))
    sol['validation']=risk_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
