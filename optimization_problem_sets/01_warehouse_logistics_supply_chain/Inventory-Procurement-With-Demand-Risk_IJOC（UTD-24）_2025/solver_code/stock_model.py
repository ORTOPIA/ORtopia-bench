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

def stock_coefficients(data):
    import numpy as np
    n=int(data['N']);keys=['1','2'];eye={'1':[1.,0.],'2':[0.,1.]}
    if not (list(data['I'])==keys and data['D']==[[1,-1,0,0],[0,0,1,-1]] and list(data['d'])[1::2]==[0,0] and data['dual_norm']=='linf'
            and data['a_i_matrix']==dict.fromkeys(keys,[0.,0.]) and data['a_i_intercept']==eye and data['b_i_linear']==eye
            and data['a_1_matrix']==[0.,0.] and data['a_1_intercept']==[1.,0.] and data['b_i_intercept']==dict.fromkeys(keys,0.) and data['ell_1']==0):
        raise ValueError('Unrecognized two-stock coefficient structure')
    samples=data['xi_hat^j']
    if len(samples)!=n:raise ValueError('A complete input sample is required')
    obs=np.asarray([samples[str(i)] for i in range(1,n+1)],dtype=float)
    c=np.asarray(data['c'],dtype=float);limits=np.asarray(data['d'][::2],dtype=float)
    eps=float(data['epsilon']);theta=float(data['theta'])
    if obs.shape!=(n,2) or not np.isfinite(obs).all() or c.shape!=(2,) or not np.isfinite(c).all() or not np.isfinite(limits).all() or not 0<eps<1 or not np.isfinite(theta) or theta<0:raise ValueError('Invalid risk-model data')
    return n,obs,c,limits,eps,theta

def stock_names(n):
    for name in ('x_0','x_1','bar_y','gamma','dual_norm'):yield name
    for name in ('z','s','y','u0','u1','w0','w1'):
        for j in range(1,n+1):
            yield f'{name[0]}_{j}_{name[1]}' if len(name)==2 else f'{name}_{j}'

def catalog_arrays(m,seed,k):
    import numpy as np
    rng=np.random.Generator(np.random.PCG64(seed))
    base=rng.uniform(2.,9.,m);cost=rng.uniform(.5,2.7,m)
    cap=base+rng.uniform(4.,6.,m);shock=rng.uniform(.5,2.,k)
    return base,cost,cap,shock


def catalog_instance(m,r):
    import numpy as np
    if m<2:raise ValueError("At least two stocks are required")
    seed=r.getrandbits(63);K=8;eps=.25
    *_,shock=catalog_arrays(m,seed,K)
    t=float(shock.max()+r.uniform(.35,.65))
    theta=float(np.sort(t-shock)[:int(K*eps)].sum()/K)
    data=dict(procurement_layout="joint-market-stock-f64-v1",N=K,epsilon=eps,theta=theta,
                joint_catalog=dict(skus=m,seed=seed,observations="sku demand baseline plus observed common market shock",
                                   support="positive SKU upper bounds and nonnegative procurement",dual_norm="linf"),
                metadata=dict(generator="joint demand-risk procurement",model_variant="coupled_extension"))
    return data,dict(rule="Purchase the demand baseline plus the coupled reliability margin for each SKU"),dict(
        sku_count=m,risk_radius=theta,number_of_shared_observations=K)


def catalog_data(d):
    import numpy as np
    spec=d["joint_catalog"];m=spec["skus"];n=d["N"];eps=d["epsilon"];theta=d["theta"]
    if type(m) is not int or m<2 or n<2 or not 0<eps<1 or theta<=0 or spec["dual_norm"]!="linf":
        raise ValueError("Unexpected procurement data")
    mass=n*eps;tail=int(mass)
    if mass!=tail or not 1<=tail<n:raise ValueError("An integral nonempty empirical tail is required")
    base,c,cap,obs=catalog_arrays(m,spec["seed"],n)
    # For this catalog family the service radius places the boundary above all observations.
    target=float((n*theta+np.sort(obs)[-tail:].sum())/tail)
    if target<obs.max() or (base+target>cap).any():raise ValueError("Empty or unsupported joint service boundary")
    return m,n,eps,theta,tail,base,c,cap,obs,target


def catalog_pack(x,bar,gamma,norm,z,slack,y):
    import numpy as np,base64,zlib
    return base64.b64encode(zlib.compress(np.asarray(np.r_[x,bar,gamma,norm,z,slack,y],dtype="<f8").view("u1"),3)).decode("ascii")


def catalog_unpack(payload,m,n):
    import numpy as np,base64,zlib
    count=m+3+3*n;stream=zlib.decompressobj();raw=stream.decompress(base64.b64decode(payload,validate=True),8*count+1)
    if len(raw)!=8*count or not stream.eof or stream.unused_data or stream.unconsumed_tail:raise ValueError("Incomplete or trailing catalog choices")
    v=np.frombuffer(raw,dtype="<f8");return (v[:m],*v[m:m+3],*v[m+3:].reshape(3,n))


def check_catalog(d,sol,tol=1.e-5):
    import numpy as np
    m,n,eps,theta,tail,base,c,cap,obs,target=catalog_data(d)
    explicit=None
    if "stock_primal" in sol:x,bar,gamma,norm,z,slack,y=catalog_unpack(sol["stock_primal"],m,n)
    else:
        explicit=sol.get("decision_values",sol.get("variables",{}))
        if len(explicit)!=m+3+(2*m+3)*n:raise ValueError("Incomplete explicit catalog stock decisions")
        x=np.fromiter((explicit[f"x_{i}"] for i in range(m)),float,m)
        bar,gamma,norm=(explicit[k] for k in ("bar_y","gamma","dual_norm"))
        z,slack,y=(np.array([explicit[f"{k}_{j+1}"] for j in range(n)]) for k in ("z","s","y"))
    claim=float(sol.get("objective",sol.get("objective_value")))
    if not all(np.isfinite(v).all() for v in (x,z,slack,y,[bar,gamma,norm,claim])):raise ValueError("Nonfinite stock plan")
    errors={}
    def check(k,a):errors[k]=max(errors.get(k,0.),float(np.asarray(a).max(initial=0.)))
    check("binary",np.minimum(abs(z),abs(1-z)));check("nonnegative",[-gamma,-norm,-slack.min(),y.max()])
    check("linf",1-norm);check("risk",theta*norm-eps*gamma-y.mean());check("coverage",n-tail+1-z.sum())
    check("risk_aux",y+gamma-slack)
    for j in range(n):
        if explicit is None:u,w=x*z[j],x*(1-z[j])
        else:
            u,w=(np.fromiter((explicit[f"{k}_{j+1}_{i}"] for i in range(m)),float,m) for k in ("u","w"))
            if not np.isfinite(u).all() or not np.isfinite(w).all():raise ValueError("Nonfinite disaggregation")
        check("epigraph",max(c@u,c@w)-bar);check("u_lower",-u);check("w_lower",-w)
        check("u_upper",u-cap*z[j]);check("w_upper",w-cap*(1-z[j]))
        check("stock_link",abs(x-u-w));check("joint_service",(base+obs[j])*z[j]+slack[j]-u)
    check("objective",abs(claim-bar))
    return dict(passed=bool(max(errors.values())<=tol),variables=m+3+(2*m+3)*n,constraints=(6*m+3)*n+2*m+2,
                residuals=errors,objective_recomputed=float(bar),method="Original Wasserstein sample coverage, excess, infinity norm, procurement disaggregation and cost epigraph for every stock and observation.")


def solve_catalog(d,limit):
    import os,time,numpy as np,gurobipy as gp
    from scipy import sparse
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    m,n,eps,theta,tail,base,c,cap,obs,tstar=catalog_data(d)
    # t is the minimum SKU margin over baseline demand. For every purchase
    # vector each sample has exactly that common margin minus its market shock.
    # Pricing the bottom empirical tail gives the exact feasible t >= tstar.
    rows=np.r_[np.arange(m),np.arange(m),m];cols=np.r_[np.arange(m),np.full(m,m),m]
    coef=np.r_[np.ones(m),-np.ones(m),1.]
    matrix=sparse.coo_matrix((coef,(rows,cols)),shape=(m+1,m+1)).tocsc();del rows,cols,coef
    lb=np.zeros(m+1);ub=np.r_[cap,cap.max()];obj=np.r_[c,0.];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=m+1,numconstrs=m+1,obj=obj,lb=lb,ub=ub,vtype=np.full(m+1,b"C"),
                          rhs=np.r_[base,tstar],sense=np.full(m+1,b">"),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as native:
            del matrix
            native.Params.TimeLimit=max(0.,deadline-time.monotonic()-12.);native.optimize()
            if not native.SolCount:raise ValueError("No Gurobi joint procurement incumbent")
            vec=np.asarray(native.getAttr("X"));counts=dict(variables=native.NumVars,constraints=native.NumConstrs)
            md=dict(raw_status=native.Status,actual_counts=counts,reduced_model=counts,solver_seconds=native.Runtime,
                    returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),host_memory=mem)
    x=vec[:m];bar=float(c@x);margin=float(np.min(x-base));slack=margin-obs;gamma=float(np.sort(slack)[tail-1])
    y=np.minimum(0.,slack-gamma);z=np.ones(n);cost_floor=float(c@(base+tstar))
    sol=dict(status="optimal" if abs(bar-cost_floor)<=1.e-6 else "feasible_not_proven_optimal",
             objective=bar,objective_value=bar,best_bound=cost_floor,solver_metadata=md,
             stock_primal=catalog_pack(x,bar,gamma,1.,z,slack,y),
             optimality_certificate=dict(required_common_margin=tstar,lower_bound=cost_floor,smallest_sku_headroom=float(np.min(cap-x)),
                method="For binary coverage the split stocks are uniquely u=z*x and w=(1-z)*x. A joint sample margin equals the minimum purchase above its SKU baseline minus its observed market shock. The sum of the lowest epsilon*N nonnegative sample margins is the exact common Wasserstein service constraint. This generator's boundary covers all observations and attains equality."))
    sol["validation"]=check_catalog(d,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    md.update(source_variables=sol["validation"]["variables"],source_constraints=sol["validation"]["constraints"])
    return sol

def check_stock(data,solution,tolerance=1e-5):
    if data.get("procurement_layout")=="joint-market-stock-f64-v1":return check_catalog(data,solution,tolerance)
    import numpy as np
    import math
    n,obs,c,lim,eps,theta=stock_coefficients(data)
    mapping=solution['decision_values']
    if len(mapping)!=5+7*n:raise ValueError('Supply all decisions exactly once')
    v=np.fromiter((mapping[k] for k in stock_names(n)),dtype=float,count=5+7*n)
    if not np.isfinite(v).all():raise ValueError('Nonfinite stock decision')
    x1,x2,bar,gamma,norm=v[:5];z,sl,y,u0,u1,w0,w1=v[5:].reshape(7,n)
    checks={}
    def test(label,residual):
        checks[label]=max(0.,float(np.max(residual)))
    test('binary',np.minimum(abs(z),abs(z-1)));test('nonnegative',max(-gamma,-norm,-sl.min(),y.max()))
    test('linf',1-norm)
    test('11b_u',c[0]*u0+c[1]*u1-bar);test('11b_w',c[0]*w0+c[1]*w1-bar)
    for dim,(u,w,x) in enumerate([(u0,w0,x1),(u1,w1,x2)]):
        test('11d_u_min_'+str(dim),-u);test('11d_u_max_'+str(dim),u-lim[dim]*z)
        test('11d_w_min_'+str(dim),-w);test('11d_w_max_'+str(dim),w-lim[dim]*(1-z))
        test('11e_'+str(dim),abs(x-u-w));test('11f_'+str(dim),obs[:,dim]*z+sl-u)
    test('11f_aux',y+gamma-sl)
    test('11c',theta*norm-eps*gamma-y.mean());test('11g',(n-math.floor(n*eps)+int(theta>0))-z.sum())
    claim=solution.get('objective',solution.get('objective_value',bar))
    return dict(passed=bool(max(checks.values())<=tolerance and abs(claim-bar)<=tolerance),method='full_wasserstein_stock_rows',variables=5+7*n,constraints=15*n+6,residuals=checks,objective_recomputed=bar)

def bound_stock(data,n,obs,c,limits,eps,theta,deadline,objective_tolerance=2e-6):
    """Globally bound the same two-stock MILP using its exact empirical robust chance constraint."""
    import heapq,math,time
    import numpy as np
    if theta<=0 or np.min(c)<=0 or np.min(limits)<0:return None
    mass=n*eps
    count=int(math.ceil(mass));fraction=mass-math.floor(mass)
    if math.floor(mass)<1:return None
    weights=np.ones(count)
    if fraction:weights[0]=fraction
    weight_sum=np.cumsum(weights)
    target=n*theta
    def boundary(delta):
        # For x=(y+delta,y), slack in observation j is
        # max(0,y-max(a_j-delta,b_j)); z is one on covered observations.
        # Optimizing gamma makes the risk left side the sum of the lowest
        # epsilon*n slacks (fractional boundary) divided by n.
        # Only the largest epsilon*n thresholds contribute to that sum.
        thresholds=np.maximum(obs[:,0]-delta,obs[:,1])
        tail=np.partition(thresholds,n-count)[-count:];tail.sort()
        vals=(target+np.cumsum(weights*tail))/weight_sum
        last=np.searchsorted(tail-vals,0.,side='right')-1
        # Positive theta imposes the additional original cardinality row
        # count(z) >= n-floor(n*eps)+1, including fractional n*eps.
        y=max(float(vals[last]),float(tail[1 if fraction else 0]),0.,-delta)
        return np.array([y+delta,y])
    best=None;best_cost=float('inf');evaluations=0
    def evaluate(delta):
        nonlocal best,best_cost,evaluations
        point=boundary(delta);evaluations+=1
        score=float(c@point)
        if score<best_cost and np.all(point<=limits):best,best_cost=point,score
        return point
    work=[];sequence=0
    def push(lo,hi,pl,pr):
        nonlocal sequence
        # Along the lower frontier x_1 is nondecreasing and x_2 nonincreasing:
        # raising delta by d decreases every threshold by between zero and d.
        if pl[0]>limits[0] or pr[1]>limits[1]:return
        lower=float(c[0]*pl[0]+c[1]*pr[1])-1e-9
        if lower<=best_cost:sequence+=1;heapq.heappush(work,(lower,sequence,lo,hi,pl,pr))
    lo,hi=-float(limits[1]),float(limits[0]);push(lo,hi,evaluate(lo),evaluate(hi))
    for _ in range(100000):
        if not work:break
        if time.monotonic()>=deadline:return None
        lower,_,lo,hi,pl,pr=heapq.heappop(work)
        if best is not None and best_cost-lower<=objective_tolerance:
            return best,lower,best_cost,evaluations
        mid=(lo+hi)/2
        if mid==lo or mid==hi:break
        pm=evaluate(mid);push(lo,mid,pl,pm);push(mid,hi,pm,pr)
    if not work and best is not None:return best,best_cost-1e-9,best_cost,evaluations
    return None

def solve_stock(data):
    import time
    started=time.monotonic()
    deadline=started+3600
    import gurobipy as gp
    import numpy as np
    import math,os
    from scipy import sparse
    n,obs,c,lim,eps,theta=stock_coefficients(data)
    ix=np.arange(n,dtype=np.int32)
    names=('z','s','y','u0','u1','w0','w1')
    cols={key:5+j*n+ix for j,key in enumerate(names)}
    cols.update({key:np.full(n,j,dtype=np.int32) for j,key in enumerate(('x0','x1','bar','gamma','norm'))})
    rr=[];cc=[];vv=[];senses=[];right=[]
    def series(terms,sense,b):
        rows=len(senses)*n+ix
        for key,coeff in terms:
            if np.isscalar(coeff) and coeff==0:continue
            rr.append(rows);cc.append(cols[key]);vv.append(np.broadcast_to(coeff,(n,)))
        right.append(np.full(n,b));senses.append(sense)
    series([('u0',c[0]),('u1',c[1]),('bar',-1)],'<',0)
    series([('w0',c[0]),('w1',c[1]),('bar',-1)],'<',0)
    for j in (0,1):
        u,w,x='u'+str(j),'w'+str(j),'x'+str(j)
        series([(u,1),('z',-lim[j])],'<',0);series([(u,-1)],'<',0)
        series([(w,1),('z',lim[j])],'<',lim[j]);series([(w,-1)],'<',0)
        series([(x,1),(u,-1),(w,-1)],'=',0)
        series([('z',obs[:,j]),('s',1),(u,-1)],'<',0)
    series([('y',1),('gamma',1),('s',-1)],'<',0)
    r=len(senses)*n
    # Four linf epigraph inequalities for affine components (1,0).
    rr.extend([r+np.arange(4),np.full(n,r+4),np.array([r+4,r+4]),np.full(n,r+5)])
    cc.extend([np.full(4,4),cols['y'],np.array([4,3]),cols['z']])
    vv.extend([np.full(4,-1.),np.full(n,-1./n),np.array([theta,-eps]),np.full(n,-1.)])
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(r+6,5+7*n)).tocsc()
    del rr,cc,vv
    rhs=np.r_[np.concatenate(right),[-1.,1.,0.,0.,0.,-(n-math.floor(n*eps)+int(theta>0))]]
    sense=np.r_[np.repeat(np.asarray(senses,dtype='S1'),n),np.full(6,b'<')]
    lb=np.full(5+7*n,-gp.GRB.INFINITY);ub=np.full(5+7*n,gp.GRB.INFINITY);lb[[3,4]]=0;lb[cols['s']]=0;ub[cols['y']]=0
    lb[cols['z']]=0;ub[cols['z']]=1
    typ=np.full(5+7*n,b'C');typ[cols['z']]=b'B'
    obj=np.zeros(5+7*n);obj[2]=1.
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('TimeLimit',3600)
        env.setParam('SoftMemLimit',available['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(obj),numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,vtype=typ,rhs=rhs,sense=sense,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            certificate=bound_stock(data,n,obs,c,lim,eps,theta,deadline)
            if certificate is not None:
                stock,global_lower,global_upper,evaluations=certificate
                distances=np.min(stock[None,:]-obs,axis=1);covered=distances>=0
                sl=np.maximum(0.,distances)
                q=int(math.ceil(n*eps))-1
                gamma=float(np.partition(sl,q)[q])
                start=np.zeros(len(obj));start[:5]=[*stock,float(c@stock),gamma,1.]
                start[cols['z']]=covered
                start[cols['s']]=sl
                start[cols['y']]=np.minimum(0.,sl-gamma)
                for j in (0,1):
                    start[cols['u'+str(j)]]=stock[j]*covered
                    start[cols['w'+str(j)]]=stock[j]*(~covered)
                model.setAttr('Start',model.getVars(),start)
                model.Params.BestObjStop=global_upper+1e-7
                del start
            else:
                margin=theta/eps;stock=obs.max(axis=0)+margin
                if np.all(stock<=lim):
                    start=np.zeros(len(obj));start[:5]=[*stock,c@stock,margin,1.];start[cols['z']]=1;start[cols['s']]=margin
                    for j in (0,1):start[cols['u'+str(j)]]=stock[j]
                    for group in names:start[cols[group][::1024]]=gp.GRB.UNDEFINED
                    model.setAttr('Start',model.getVars(),start);del start
            model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise RuntimeError(f'Wasserstein MIP returned {model.Status} without an incumbent')
            result=dict(decision_values=dict(zip(stock_names(n),model.getAttr('X'))),objective_value=model.ObjVal,status='optimal' if model.Status==gp.GRB.OPTIMAL else 'feasible_not_proven_optimal',
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,raw_status=model.Status,runtime_seconds=model.Runtime,host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,elapsed_seconds=time.monotonic()-started),best_bound=model.ObjBound if abs(model.ObjBound)<gp.GRB.INFINITY else None)
            result['validation']=check_stock(data,result)
            if certificate is not None and result['validation']['passed']:
                result['certified_objective_interval']=[global_lower,model.ObjVal]
                result['frontier_evaluations']=evaluations
                result['optimality_gap_upper_bound']=max(0.,model.ObjVal-global_lower)
                if model.ObjVal < global_lower-1e-7:raise ArithmeticError('Native incumbent below independent global lower bound')
            return result
