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


"""Finite-sample portfolio SOCP, retaining every observation cone and the common asset allocation."""
def portfolio_sample(n,m,seed):
    import random,math,numpy as np
    if n<4 or m<2:raise ValueError('Expected at least four observations and two assets')
    r=random.Random(seed);query=np.array([r.uniform(-.1,.1) for _ in range(3)]);x=np.fromiter((r.uniform(-.18,.18) for _ in range(3*n)),float,count=3*n).reshape(n,3)
    y=np.fromiter((r.uniform(-.14,.19) for _ in range(n*m)),float,count=n*m).reshape(n,m);wave=.01*np.asarray([math.sin(i) for i in range(n+m)])
    for j in range(m):y[:,j]+=wave[j:j+n]
    dist=np.sum((x-query)**2,axis=1);rho=.25*float(dist.max())+r.uniform(.02,.05)
    return query,dist,y,rho

def portfolio_generate_compact(n,m,seed):
    import numpy as np
    query,dist,y,rho=portfolio_sample(n,m,seed);alpha=np.r_[np.full(m-1,1/(m-1)),0.];w=.55;eps=.25;eta=.08;l1=(alpha@alpha)/((1-w)*eps);res=y@alpha-eta/2;l2=float(np.max((res**2/w-eta**2/4)/eps-dist*l1));z=eps*dist*l1+eps*l2+eta**2/4;first=(1-w)*eps*l1-alpha@alpha;second=float(np.min(w*z-res**2))
    if min(first,second)<-1e-10:raise ValueError('Equal-investment reference violates a cone')
    return dict(sample_size=n,asset_count=m,side_information_dimension=3,outcome_dimension=m,query_side_information=query.tolist(),sample_recipe=dict(seed=seed,distribution='source_uniform_draws_and_sinusoidal_asset_returns_v1'),tradable=[True]*(m-1)+[False],rho=rho,epsilon=eps,eta=eta),dict(alpha=alpha.tolist(),beta=0.,lambda_1=float(l1),lambda_2=l2,w=w,theta_rule='zero on each observation',z_rule='original per-observation equality'),dict(first_cone_slack=float(first),min_second_cone_slack=second,forbidden_allocation_probe={'asset':m-1,'allocation':.01})

def portfolio_arrays(d):
    import numpy as np
    n=d['sample_size'];m=d['asset_count']
    if 'sample_recipe' in d:
        recipe=d['sample_recipe']
        if recipe['distribution']!='source_uniform_draws_and_sinusoidal_asset_returns_v1':raise ValueError('Unsupported observation generator')
        query,dist,y,rho=portfolio_sample(n,m,recipe['seed'])
        if not np.array_equal(query,d['query_side_information']):raise ValueError('Source query vector mismatch')
    else:
        x=np.asarray(d['sample_side_information'],float);y=np.asarray(d['sample_outcomes'],float);dist=np.sum((x-np.asarray(d['query_side_information']))**2,axis=1)
    trad=np.asarray(d['tradable'],bool)
    if n<4 or y.shape!=(n,m) or trad.shape!=(m,) or not trad.any() or not np.isfinite(y).all() or not np.isfinite(dist).all():raise ValueError('Invalid sample shape or nonfinite outcome')
    return n,m,dist,y,trad,float(d['epsilon']),float(d['rho']),float(d['eta'])

def portfolio_encode(x):
    import base64,zlib,numpy as np
    return base64.b64encode(zlib.compress(np.asarray(x,dtype='<f8').tobytes(),6)).decode('ascii')

def portfolio_decode(x,n):
    import base64,zlib,numpy as np
    if isinstance(x,str):
        stream=zlib.decompressobj()
        try:raw=stream.decompress(base64.b64decode(x,validate=True),8*n+1)
        except (ValueError,zlib.error) as exc:raise ValueError("Invalid compressed observation decisions") from exc
        if len(raw)!=8*n or not stream.eof or stream.unused_data:
            raise ValueError("Compressed portfolio vector length or stream differs from its sample size")
        v=np.frombuffer(raw,dtype='<f8')
    else:v=np.asarray(x,dtype=float)
    if v.shape!=(n,) or not np.isfinite(v).all():raise ValueError('Incorrect or nonfinite observation decisions')
    return v

def portfolio_check_arrays(d,c,arrays):
    import numpy as np
    try:
        n,m,dist,y,trad,eps,rho,eta=arrays;raw=c.get('decision_values');pt=c.get('portfolio_plan',c.get('decisions',c.get('variables')))
        if raw is None and isinstance(pt,dict) and 'alpha' not in pt:raw=pt
        if raw is not None:
            alpha=np.array([raw[f'alpha[{j}]'] for j in range(m)]);beta,l1,l2,w=(raw[k] for k in ('beta','lambda_1','lambda_2','w'));theta=np.array([raw[f'theta[{i}]'] for i in range(n)]);z=np.array([raw[f'z[{i}]'] for i in range(n)]);residual=np.array([raw[f'loss_residual[{i}]'] for i in range(n)]);aux1,aux2=raw['one_minus_w'],raw['epsilon_lambda_1']
        else:
            alpha=np.asarray(pt['alpha'],float);beta,l1,l2,w=(float(pt[k]) for k in ('beta','lambda_1','lambda_2','w'));theta=portfolio_decode(pt['theta'],n);z=portfolio_decode(pt['z'],n);residual=y@alpha-beta-eta/2;aux1=1-w;aux2=eps*l1
        if alpha.shape!=(m,) or not all(np.isfinite(q).all() for q in (alpha,theta,z,residual,np.array([beta,l1,l2,w,aux1,aux2]))):raise ValueError('Missing or nonfinite portfolio decision')
        obj=rho*l1+eps*l2+theta.mean();violation=max(0.,abs(alpha.sum()-1),-alpha.min(),alpha.max()-1,np.max(np.abs(alpha[~trad]),initial=0),-l1,-w,w-1,-aux1,aux1-1,-aux2,abs(aux1+w-1),abs(aux2-eps*l1),-theta.min(),-z.min(),np.linalg.norm(np.r_[2*alpha,aux1-aux2])-(aux1+aux2),np.max(np.abs(z-eps*theta-eps*dist*l1-eps*l2-eta**2/4-eta*beta)),np.max(abs(residual-(y@alpha-beta-eta/2))),np.max(np.hypot(2*residual,z-w)-(z+w)))
        if not np.isfinite((obj,violation)).all():raise ValueError('Nonfinite portfolio replay')
        # Keep the physical and conic residual independent of the score claim.
        claims=[c[k] for k in ('objective','objective_value') if c.get(k) is not None]
        valid=all(type(v) in (int,float) and np.isfinite(v) and abs(v-obj)<=1e-5 for v in claims)
        explicit_long_only=int(trad.sum()) if "investment_universe" in d else 0
        return dict(passed=bool(violation<=1e-5 and valid), feasibility_passed=bool(violation<=1e-5),
                    objective_verified=bool(valid), constraint_tolerance=1e-5, method='all_original_sample_loss_definitions_rotated_cones_and_budget_domains',variables=3*n+m+6,constraints=3*n+4+int((~trad).sum())+explicit_long_only,linear_rows=2*n+3+int((~trad).sum())+explicit_long_only,quadratic_rows=n+1,max_violation=float(violation),objective_recomputed=float(obj))
    except (KeyError,IndexError,TypeError,ValueError,OverflowError) as exc:return dict(passed=False,method='original_sample_portfolio_cones',error=str(exc))
def portfolio_check(d,candidate):
    return portfolio_check_arrays(d,candidate,portfolio_arrays(d))

def portfolio_certificate(arrays,alpha,beta,w):
    import numpy as np
    from scipy.optimize import minimize
    n,m,di,y,trad,e,rho,eta=arrays
    if not 0<e<=1 or not 0<w<1 or rho<=e*di.max():return None
    allowed=y[:,trad];x=alpha[trad];x=x.clip(0,1);x/=x.sum();l1=(x@x)/(e*(1-w));loss=(allowed@x-beta-eta/2)**2/w-e*di*l1;mass=e*n;ceil=int(np.ceil(mass));ids=np.argpartition(-loss,ceil-1)[:ceil];min_idx=int(np.argmin(loss[ids]));weight=np.full(ceil,1/mass);weight[min_idx]=(mass-ceil+1)/mass
    # Any fractional top-tail distribution is dual feasible. Eliminating beta
    # analytically leaves a smooth perspective-quadratic lower bound on the simplex.
    yy=allowed[ids];mean=weight@yy;center=yy-mean;cov=center.T@(weight[:,None]*center);C=(rho-e*float(weight@di[ids]))/e
    def fun(z):
        a=z[:-1];t=z[-1];var=float(a@cov@a);norm=float(a@a);val=C*norm/(1-t)+var/t-eta*(mean@a)+eta**2*(1-t)/4
        grad=np.r_[2*C*a/(1-t)+2*(cov@a)/t-eta*mean,C*norm/(1-t)**2-var/t**2-eta**2/4]
        return val,grad
    v=minimize(fun,np.r_[x,w],jac=True,method='SLSQP',bounds=[(0.,1.)]*len(x)+[(1e-8,1-1e-8)],constraints=[dict(type='eq',fun=lambda z:sum(z[:-1])-1,jac=lambda z:np.r_[np.ones(len(z)-1),0])],options=dict(ftol=1e-14,maxiter=160))
    aa=v.x[:-1].clip(0,1);aa/=aa.sum();ww=float(np.clip(v.x[-1],1e-8,1-1e-8));value,grad=fun(np.r_[aa,ww]);lb=value+grad[:-1].min()-grad[:-1]@aa+min(-ww*grad[-1],(1-ww)*grad[-1])-1e-8
    return float(lb)


def portfolio_point(arrays):
    """Minimize the original SOCP after eliminating its separable sample epigraphs."""
    import numpy as np
    from scipy.optimize import minimize
    n,m,distance,y,trad,eps,rho,eta=arrays
    allowed=y[:,trad]
    mass=n*eps
    length=int(np.ceil(mass))
    if not (0<eps<1 and rho>eps*distance.max() and eta>=0):
        raise ValueError("The positive transport dual coefficient is required")
    def cost(point):
        alpha,beta,w=point[:-2],point[-2],point[-1]
        l1=(alpha@alpha)/((1-w)*eps)
        residual=allowed@alpha-beta-eta/2
        risk=residual**2/w-eps*distance*l1
        tail=np.argpartition(risk,n-length)[n-length:]
        weights=np.full(length,1/mass)
        boundary=np.argmin(risk[tail])
        weights[boundary]=(mass-length+1)/mass
        positive=rho-eps*(distance[tail]@weights)
        scale=2*weights*residual[tail]/w
        da=2*positive*alpha/((1-w)*eps)+scale@allowed[tail]
        db=-scale.sum()-eta
        dw=positive*l1/(1-w)-weights@(residual[tail]**2)/w**2
        value=rho*l1+risk[tail]@weights-eta**2/4-eta*beta
        return value,np.r_[da,db,dw]
    count=allowed.shape[1]
    x=np.r_[np.full(count,1/count),0.,0.2]
    opt=minimize(cost,x,jac=True,method="SLSQP",
                 bounds=[(0.,1.)]*count+[(float(y.min()-eta/2),float(y.max())),(1e-8,1-1e-8)],
                 constraints=[dict(type="eq",fun=lambda z: z[:-2].sum()-1)],
                 options=dict(ftol=1e-13,maxiter=240))
    alpha=np.zeros(m)
    alpha[trad]=np.clip(opt.x[:-2],0,1)
    alpha/=alpha.sum()
    beta,w=map(float,opt.x[-2:])
    l1=float(alpha@alpha/((1-w)*eps))
    residual=y@alpha-beta-eta/2
    risk=residual**2/w-eps*distance*l1
    threshold=float(np.partition(risk,n-length)[n-length])
    l2=(threshold-eta**2/4-eta*beta)/eps
    theta=np.maximum(risk-threshold,0)/eps
    z=eps*(theta+distance*l1+l2)+eta**2/4+eta*beta
    point=dict(alpha=alpha.tolist(),beta=beta,lambda_1=l1,lambda_2=l2,w=w,
               theta=portfolio_encode(theta),z=portfolio_encode(z))
    return point,float(rho*l1+eps*l2+theta.mean()),residual


def portfolio_support_bound(arrays,point,residual,deadline):
    """Replace each rotated cone by its globally valid tangent and optimize the full-dimensional LP."""
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    n,m,di,y,trad,eps,rho,eta=arrays
    nv=3*n+m+6
    beta,l1,l2,w,u,v=range(m,m+6)
    ix=np.arange(n,dtype=np.int32)
    theta=m+6+ix
    z=theta+n
    res=z+n
    forbidden=np.flatnonzero(~trad)
    base=4+len(forbidden)
    nr=base+3*n
    row=[];col=[];value=[]
    def add(rr,cc,vv):
        rr,cc,vv=np.broadcast_arrays(rr,cc,vv)
        row.append(rr.ravel().astype(np.int32));col.append(cc.ravel().astype(np.int32));value.append(vv.ravel())
    add(0,np.arange(m),1.);add(1+np.arange(len(forbidden)),forbidden,1.)
    k=1+len(forbidden)
    add(k,[w,u],[1.,1.]);add(k+1,[v,l1],[1.,-eps])
    # Perspective support for v >= alpha'alpha/u; u = 1-w.
    weight=np.asarray(point["alpha"])/(1-point["w"])
    add(k+2,np.arange(m),-2*weight);add(k+2,[u,v],[weight@weight,1.])
    add(base+ix,z,1.);add(base+ix,theta,-eps);add(base+ix,l1,-eps*di)
    add(base+ix,l2,-eps);add(base+ix,beta,-eta)
    add(base+n+ix,res,1.);add(base+n+ix,beta,1.)
    for j in range(m):
        add(base+n+ix,j,-y[:,j])
    # Perspective support for z_i >= residual_i²/w, for every observation i.
    slope=residual/point["w"]
    add(base+2*n+ix,z,1.);add(base+2*n+ix,res,-2*slope);add(base+2*n+ix,w,slope**2)
    mat=sparse.coo_matrix((np.concatenate(value),(np.concatenate(row),np.concatenate(col))),shape=(nr,nv)).tocsc()
    del row,col,value
    rhs=np.zeros(nr);rhs[0]=rhs[k]=1.;rhs[base:base+n]=eta**2/4;rhs[base+n:base+2*n]=-eta/2
    sense=np.full(nr,b"=");sense[k+2]=b">";sense[base+2*n:]=b">"
    obj=np.zeros(nv);obj[l1]=rho;obj[l2]=eps;obj[theta]=1/n
    lb=np.zeros(nv);ub=np.full(nv,gp.GRB.INFINITY)
    lb[[beta,l2]]=-gp.GRB.INFINITY;lb[res]=-gp.GRB.INFINITY
    ub[:m]=1.;ub[[w,u]]=1.
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",1);env.setParam("LogToConsole",0)
        if os.environ.get("BENCHMARK_SOLVER_LOG"):
            env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.setParam("Threads",1);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,
                 vtype=np.full(nv,b"C"),sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat
            model.Params.TimeLimit=max(0.01,deadline-time.monotonic()-10)
            model.Params.SoftMemLimit=memory_settings()["soft_mem_limit_gb"]
            model.Params.OptimalityTol=1e-9
            model.Params.FeasibilityTol=1e-8
            model.Params.Method=2
            model.Params.Crossover=0
            model.Params.BarConvTol=1e-9
            model.optimize()
            bound=float(model.ObjVal)-1e-8 if model.Status==gp.GRB.OPTIMAL else None
            return bound,dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                      gurobi_runtime_seconds=float(model.Runtime),raw_status=int(model.Status),
                      gurobi_peak_gb=float(model.MaxMemUsed),method="one supporting plane for each original rotated cone")


def asset_universe(n,m,seed):
    if not 4<=n<=128 or m<3:raise ValueError("Provide 4 to 128 observations and at least three instruments.")
    data,witness,audit=portfolio_generate_compact(n,m,seed)
    data["investment_universe"]={"security_id_rule":"SEC-{1-based asset index:07d}","count":m,
          "common_budget":1.0,"forbidden_security":f"SEC-{m:07d}","source":"one independently sampled return coordinate per instrument and observation"}
    return data,witness,audit


def asset_primary_point(array,allocation,initial=None):
    import numpy as np
    from scipy.optimize import minimize
    n,m,di,Y,trad,eps,rho,eta=array
    a=np.maximum(0.,np.asarray(allocation,float)).copy();a[~trad]=0.;a/=a.sum()
    portfolio_returns=Y@a
    norm=float(a@a)
    mass=n*eps
    tail=int(np.ceil(mass))
    def score(t):
        beta,w=t;l1=norm/(eps*(1-w));res=portfolio_returns-beta-eta/2
        risk=res**2/w-eps*di*l1
        selected=np.argsort(-risk,kind="stable")[:tail]
        weights=np.full(tail,1./mass);weights[-1]=(mass-tail+1)/mass
        objective=rho*l1+weights@risk[selected]-eta**2/4-eta*beta
        dw=(rho-eps*weights@di[selected])*l1/(1-w)-weights@(res[selected]**2)/w**2
        return objective,np.array([-2*weights@res[selected]/w-eta,dw])
    base=(float(portfolio_returns.mean()-eta/2),.35) if initial is None else initial
    best=minimize(score,base,jac=True,method="SLSQP",bounds=[(-1.,1.),(1e-7,1-1e-7)],options={"maxiter":170,"ftol":1e-15})
    beta,w=map(float,best.x);l1=norm/(eps*(1-w));res=portfolio_returns-beta-eta/2
    risk=res**2/w-eps*di*l1
    threshold=float(np.partition(risk,n-tail)[n-tail]);l2=(threshold-eta**2/4-eta*beta)/eps
    theta=np.maximum(risk-threshold,0)/eps
    z=eps*(theta+di*l1+l2)+eta**2/4+eta*beta
    z=np.maximum(z,0.)
    point=dict(alpha=a.tolist(),beta=beta,lambda_1=l1,lambda_2=l2,w=w,theta=portfolio_encode(theta),z=portfolio_encode(z))
    return point,float(rho*l1+eps*l2+theta.mean())


def asset_mean_bound(array):
    """A globally valid lower bound and feasible sample-weighted starting portfolio."""
    import numpy as np
    n,m,di,Y,trad,eps,rho,eta=array
    cost=(rho-eps*di.mean())/eps
    mean=Y.mean(0)
    if cost<=0:raise ValueError("Expected a positive concentration coefficient.")
    # Any admissible tail probability supports the original empirical tail;
    # the uniform probability is always admissible. After minimizing out beta,
    # dropping its nonnegative variance and perspective penalties gives this
    # strictly convex quadratic over the original long-only investment simplex.
    raw=eta*mean[trad]/(2*cost)
    ordered=np.sort(raw)[::-1];ids=np.arange(1,len(raw)+1)
    threshold=(np.cumsum(ordered)-1)/ids
    support=int(np.flatnonzero(ordered>threshold)[-1])
    alloc=np.zeros(m);alloc[trad]=np.maximum(0.,raw-threshold[support]);alloc/=alloc.sum()
    value=cost*(alloc@alloc)-eta*(mean@alloc)
    return alloc,float(value-1e-9)


def asset_tail_bound(array,point,raw_prob):
    """Independent feasible-dual/minorant bound using only vectors of asset length."""
    import numpy as np
    n,m,di,Y,allowed,epsilon,rho,eta=array
    probs=np.asarray(raw_prob,float)
    ceiling=1/(n*epsilon)
    low=float(probs.min()-ceiling);high=float(probs.max())
    for _ in range(65):
        shift=(low+high)/2
        if np.clip(probs-shift,0,ceiling).sum()>1:low=shift
        else:high=shift
    p=np.clip(probs-high,0,ceiling)
    # Correct only roundoff in the capped probability simplex.
    for j in range(n):
        p[j]+=min(1-p.sum(),ceiling-p[j])
    if min(p)<-1e-12 or max(p)>ceiling+1e-12 or abs(p.sum()-1)>1e-12:raise ValueError("Invalid empirical tail law")
    C=(rho-epsilon*(p@di))/epsilon
    a=np.asarray(point["alpha"]);w=point["w"];returns=Y@a
    slope=(returns-p@returns)/w
    variance_bound=float(p@(slope**2))
    unit_cost=((2*slope-eta)*p)@Y
    costs=unit_cost[allowed]
    sorted_cost=np.sort(costs)
    ranks=np.arange(1,len(costs)+1);cumsum=np.cumsum(sorted_cost)
    breakpoints=np.maximum.accumulate(ranks*sorted_cost-cumsum)
    fixed=eta**2/4+variance_bound
    def evaluate(u):
        k=max(1,int(np.searchsorted(breakpoints,2*C/u,side="right")))
        level=(2*C/u+cumsum[k-1])/k
        allocation=np.maximum(level-costs,0)*u/(2*C)
        allocation/=allocation.sum()
        norm=allocation@allocation
        value=C*norm/u+costs@allocation+u*fixed-variance_bound
        derivative=fixed-C*norm/u**2
        return value,derivative,allocation
    lo,hi=0.,1.
    for _ in range(32):
        mid=(lo+hi)/2;_,du,_=evaluate(mid)
        if du<0:lo=mid
        else:hi=mid
    u=(lo+hi)/2;value,du,allocation=evaluate(u)
    grad=2*C*allocation/u+costs
    # At any feasible point the affine support of this convex perspective
    # is globally valid over the simplex and 0 <= u <= 1.
    return float(value+min(-u*du,(1-u)*du)+grad.min()-grad@allocation-2e-9)


def asset_native_cones(array,deadline):
    """Load the original SOCP with one real short-sale restriction per tradable asset."""
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    n,m,distance,Y,trad,eps,rho,eta=array
    forbidden=np.flatnonzero(~trad);active=np.flatnonzero(trad)
    nv=m+6+3*n;beta,l1,l2,w,u,v=range(m,m+6);theta=m+6+np.arange(n);z=theta+n;res=z+n
    k=len(active);banned=len(forbidden)
    budget=k+banned;complement=budget+1;scale=budget+2;zdef=budget+3;rdef=zdef+n;nr=rdef+n
    # Assemble by column: dense returns are generated data for genuine securities.
    # Each physical asset has exactly one domain or eligibility row and the
    # common budget. The return equations add one coefficient per observation.
    row_for=np.empty(m,dtype=np.int32);row_for[active]=np.arange(k,dtype=np.int32);row_for[forbidden]=k+np.arange(banned,dtype=np.int32)
    row=np.empty((m,n+2),np.int32);co=np.empty((m,n+2),float)
    row[:,0]=row_for;row[:,1]=budget;row[:,2:]=rdef+np.arange(n);co[:,:2]=1.;co[:,2:]=-Y.T
    assetblock=sparse.csc_matrix((co.ravel(),row.ravel(),np.arange(0,(m+1)*(n+2),n+2,dtype=np.int32)),shape=(nr,m),copy=False)
    rr=[];cc=[];vv=[]
    def add(r,c,x):
        r,c,x=np.broadcast_arrays(r,c,x);rr.extend(r.ravel().tolist());cc.extend((c.ravel()-m).tolist());vv.extend(x.ravel().tolist())
    add(complement,[u,w],1.);add(scale,[v,l1],[1.,-eps])
    obs=np.arange(n);add(zdef+obs,z,1.);add(zdef+obs,theta,-eps);add(zdef+obs,l1,-eps*distance);add(zdef+obs,l2,-eps);add(zdef+obs,beta,-eta)
    add(rdef+obs,res,1.);add(rdef+obs,beta,1.)
    extra=sparse.coo_matrix((vv,(rr,cc)),shape=(nr,nv-m)).tocsc()
    mat=sparse.hstack([assetblock,extra],format="csc")
    del assetblock,row,co,extra
    rhs=np.zeros(nr);rhs[budget]=rhs[complement]=1.;rhs[zdef:zdef+n]=eta**2/4;rhs[rdef:]=-eta/2
    sense=np.full(nr,b"=");sense[:k]=b">"
    lb=np.zeros(nv);ub=np.full(nv,gp.GRB.INFINITY)
    lb[:m]=-gp.GRB.INFINITY;lb[[beta,l2]]=-gp.GRB.INFINITY;lb[res]=-gp.GRB.INFINITY;ub[[w,u]]=1.
    obj=np.zeros(nv);obj[l1]=rho;obj[l2]=eps;obj[theta]=1/n
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",1);env.setParam("LogToConsole",0);env.setParam("Threads",1)
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=np.full(nv,b"C"),sense=sense,rhs=rhs,
                    constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat
            ids=np.arange(m,dtype=np.int32)
            quadratic=sparse.coo_matrix((np.r_[np.ones(m),-1.],(np.r_[ids,u],np.r_[ids,v])),shape=(nv,nv)).tocsr()
            first=model.addMQConstr(quadratic,None,"<",0.,name="investment_concentration");del quadratic
            # Each sample cone has three coordinates. Selecting these three
            # explicitly avoids allocating a million-row empty sparse matrix.
            variables=model.getVars()
            little=sparse.csr_matrix(np.array([[1.,0.,0.],[0.,0.,-1.],[0.,0.,0.]]))
            for i in range(n):
                selected=[variables[res[i]],variables[w],variables[z[i]]]
                model.addMQConstr(little,None,"<",0.,xQ_L=selected,xQ_R=selected,name=f"sample_{i}")
            del variables
            model.Params.TimeLimit=max(.01,deadline-time.monotonic()-35)
            model.Params.SoftMemLimit=memory_settings()["soft_mem_limit_gb"]
            model.Params.BarQCPConvTol=1e-9;model.Params.FeasibilityTol=1e-8;model.Params.QCPDual=1
            model.optimize()
            metadata=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumQConstrs,
                  linear_rows=model.NumConstrs,quadratic_rows=model.NumQConstrs),native_runtime_seconds=model.Runtime,
                  native_incumbents=model.SolCount,peak_allocated_GB=model.MaxMemUsed)
            if not model.SolCount:return None,None,None,metadata
            candidate=np.asarray(model.getAttr("X"))
            upper=float(model.ObjVal);metadata["native_objective"]=upper
            try:tail=-np.asarray(model.getAttr("Pi")[zdef:zdef+n])
            except gp.GurobiError:tail=None
            return candidate[:m],(float(candidate[beta]),float(np.clip(candidate[w],1.e-7,1-1.e-7))),tail,metadata


def solve_asset_universe(data,seconds=3600):
    import os,time
    import numpy as np
    begin=time.monotonic();deadline=min(begin+min(float(seconds),3600),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    array=portfolio_arrays(data);n,m,_,Y,trad,_,_,_=array
    spec=data["investment_universe"]
    if spec["count"]!=m or spec["security_id_rule"]!="SEC-{1-based asset index:07d}" or spec["forbidden_security"]!=f"SEC-{m:07d}":
        raise ValueError("The security universe and return axis differ.")
    distinct=int(np.unique(Y[0]).size)
    if distinct!=m:raise ValueError("Two instruments have identical first observed returns.")
    start,bound=asset_mean_bound(array)
    point,upper=asset_primary_point(array,start)
    a,initial,dual_tail,info=asset_native_cones(array,deadline)
    if a is not None:
        candidate,value=asset_primary_point(array,a,initial)
        if value<upper:point,upper=candidate,value
    if dual_tail is not None:
        bound=max(bound,asset_tail_bound(array,point,dual_tail))
        info["empirical_tail_multiplier"]=dual_tail.tolist()
    if bound>upper+1e-7:raise ValueError(("Independent cone support exceeds the checked primal",bound,upper))
    gap=max(0.,upper-bound)
    result=dict(status="optimal" if gap<=1e-6 and info["raw_status"]==2 else "feasible_not_proven_optimal",
        objective_value=upper,best_bound=bound,absolute_gap=gap,portfolio_plan=point,solver_metadata=info,
        optimality_certificate=dict(distinct_first_observed_returns=distinct,
            economic_decisions=int(trad.sum())+1,long_only_explicit_rows=int(trad.sum()),
            finite_sample_tail_lower_bound="Uniform empirical tail law and exact simplex projection of the concentration lower bound",
            native_formulation="Every original finite sample rotated cone and all tradable long-only restrictions, with one shared budget."))
    result["validation"]=portfolio_check_arrays(data,result,array)
    if not result["validation"]["passed"]:raise ValueError(("Original finite-sample checker rejected investment plan",result["validation"]))
    info.update(solve_wall_seconds=time.monotonic()-begin,time_limit_seconds=min(float(seconds),3600))
    return result


def solve_portfolio_samples(data,seconds=3600):
    if 'investment_universe' in data:return solve_asset_universe(data,seconds)
    import os,time
    import numpy as np
    begin=time.monotonic()
    deadline=min(begin+min(float(seconds),3600),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    arrays=portfolio_arrays(data)
    point,upper,residual=portfolio_point(arrays)
    analytic=portfolio_certificate(arrays,np.asarray(point["alpha"]),point["beta"],point["w"])
    bound,metadata=portfolio_support_bound(arrays,point,residual,deadline)
    bounds=[v for v in (analytic,bound) if v is not None]
    if not bounds or max(bounds)>upper+1e-6:
        raise ValueError("Independent portfolio bounds are inconsistent")
    lower=max(bounds);gap=max(0.,upper-lower)
    result=dict(status="optimal" if gap<=1e-6 else "feasible_not_proven_optimal",objective_value=upper,
                portfolio_plan=point,best_bound=lower,absolute_gap=gap,
                optimality_certificate=dict(transport_dual_lower=analytic,full_support_lp_lower=bound,
                    tolerance=1e-6,method="globally valid cone support and direct audit of every original sample cone"),
                solver_metadata=metadata)
    result["validation"]=portfolio_check_arrays(data,result,arrays)
    if not result["validation"]["passed"]:
        raise ValueError("Full sample cone feasibility validation failed")
    metadata.update(original_cones=result["validation"]["quadratic_rows"],original_rows=result["validation"]["constraints"],
                    solve_wall_seconds=time.monotonic()-begin,time_limit_seconds=3600)
    return result
