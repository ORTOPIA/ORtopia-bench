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

"""Exact diagonal specialization of the original information-acquisition MILP."""
def diagonal_instance(n,r):
    import numpy as np
    cap=max(1,n//3);k=2 if n<10 else 3;cs=np.array([[r.uniform(.7,1.4) for _ in range(n)] for _ in range(3)]);uses=np.array([[r.uniform(.7,1.6) for _ in range(n)] for _ in range(3)]);low=np.sort(uses,axis=1)[:,:cap].sum();high=np.sort(uses,axis=1)[:,-cap:].sum();h=float(low+.3*(high-low));b=[r.uniform(.7,1.3) for _ in range(n)];data=dict(K=list(range(1,k+1)),diagonal_uncertainty=dict(cost_diagonals=cs.tolist(),usage_rows=uses.tolist(),identity_A=True,cardinality=cap),b=b,h=[h],M=float(3*cs.max()));return data,dict(construction='select the prescribed cardinality of smallest resource usages in each of the three decision families'),dict(resource_slack_at_witness=h-low,excluded_high_usage_slack=h-high,binary_cardinality=cap)

def project_arrays(n, seed):
    import numpy as np
    rng = np.random.Generator(np.random.PCG64(seed))
    costs = rng.uniform(.7, 1.4, (3, n))
    usage = rng.uniform(.7, 1.6, (3, n))
    return costs, usage, rng.uniform(.7, 1.3, n)


def project_selection(scores, cap):
    import numpy as np
    pick = np.argpartition(scores, cap-1, axis=1)[:, :cap]
    selected = np.zeros_like(scores, dtype=bool)
    np.put_along_axis(selected, pick, True, axis=1)
    return selected


def project_instance(n, seed):
    if n < 3:
        raise ValueError("At least three projects are required")
    costs, usage, b = project_arrays(n, seed)
    cap = n // 3
    selected = project_selection(costs*b + usage, cap)
    capacity = float(usage[selected].sum())
    minimum = project_selection(usage, cap)
    slack = capacity - float(usage[minimum].sum())
    data = dict(project_information_layout="diagonal-joint-resource-f64-v1",
                diagonal_uncertainty=dict(project_count=n, coefficient_seed=seed,
                                          cardinality=cap, identity_A=True),
                K=[1, 2, 3], h=[capacity], M=float(3*costs.max()))
    witness = dict(construction="Choose the lowest resource usages in each family")
    return data, witness, dict(binary_cardinality=cap, common_resource_slack=slack)


def project_pack(vec):
    import base64, zlib
    import numpy as np
    return base64.b64encode(zlib.compress(np.asarray(vec, dtype="<f8").tobytes(), 3)).decode("ascii")


def project_unpack(payload, size):
    import base64, zlib
    import numpy as np
    stream = zlib.decompressobj()
    raw = stream.decompress(base64.b64decode(payload, validate=True), size*8+1)
    if len(raw) != size*8 or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("The decoded project allocation has the wrong length")
    return np.frombuffer(raw, dtype="<f8")


def project_expand(layout, allocation, beta, scenario_dual):
    import numpy as np
    ix = layout["ix"]
    vector = np.zeros(layout["nv"])
    vector[ix["x"]], vector[ix["w"]], vector[ix["y"]] = allocation
    vector[ix["alpha"][0]] = 1.
    for group, family in enumerate(("bar_x_k","bar_w_k","bar_y_k")):
        vector[ix[family][0]] = allocation[group]
    vector[ix["beta"]] = beta
    vector[ix["beta_k"][0]] = scenario_dual
    vector[ix["gamma_k"][0]] = beta
    vector[ix["bar_gamma_k"][0]] = beta
    return vector


def solve_project_information(data, limit):
    import os, time
    import gurobipy as gp
    import numpy as np
    from scipy import sparse
    start = time.monotonic()
    deadline = min(start + min(3600, limit), float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    p = diagonal_layout(data)
    n, cap, h = p["n"], p["cap"], p["h"]
    cost, use, b = p["cs"], p["use"], p["b"]
    price = 1.
    adjusted = cost*b + price*use
    priced = project_selection(adjusted, cap)
    lower = float(adjusted[priced].sum() - price*h)
    allowance = 2.e-11 * (1 + abs(lower))
    bound = lower - allowance
    allocation = priced if float(use[priced].sum()) <= h + 1.e-8 else project_selection(use, cap)
    minimum = project_selection(use, cap)
    slack = h - float(use[minimum].sum())
    one_swap = float(np.ptp(use, axis=1).max())
    if slack < -1.e-8:
        raise ValueError("The minimum-resource allocation exceeds capacity")
    # With one active policy, all policies can repeat its feasible recourse.
    # Keep both original dual allocations and the information-dependent upper bound.
    I = sparse.eye(n, format="csc")
    def diag(a): return sparse.diags(a, format="csc")
    ones = sparse.csr_matrix(np.ones((1,n)))
    def empty(): return sparse.csc_matrix((1,n))
    single = sparse.csc_matrix((1,1))
    rows = [[ones,empty(),empty(),empty(),empty(),single],
            [empty(),ones,empty(),empty(),empty(),single],
            [empty(),empty(),ones,empty(),empty(),single],
            [sparse.csr_matrix(u) for u in use] + [empty(),empty(),single],
            [-diag(cost[0]),-diag(cost[1]),-diag(cost[2]),I,I,None],
            [None,-p["M"]*I,None,I,None,None],
            [empty(),empty(),empty(),sparse.csr_matrix(b),sparse.csr_matrix(b),sparse.csc_matrix([[-1.]])]]
    matrix = sparse.bmat(rows,format="csc")
    rhs = np.r_[cap,cap,cap,h,np.zeros(2*n+1)]
    senses = np.concatenate((np.full(3,b"="),[b"<"],np.full(n,b"="),np.full(n,b"<"),[b"="]))
    obj = np.zeros(5*n+1); obj[-1] = 1
    lb = np.zeros_like(obj); lb[-1] = bound
    ub = np.full_like(obj, gp.GRB.INFINITY); ub[:3*n] = 1
    vt = np.full(obj.size,b"C"); vt[:3*n] = b"B"
    scenario = (cost*allocation).sum(axis=0)
    initial = np.r_[allocation.ravel(),np.zeros(n),scenario,b@scenario]
    mem = memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0); env.setParam("Threads",1)
        env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
        env.start()
        with gp.loadModel(env=env,numvars=obj.size,numconstrs=rhs.size,obj=obj,lb=lb,ub=ub,
                          vtype=vt,rhs=rhs,sense=senses,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
            del rows, matrix
            m.setAttr("Start",initial)
            m.Params.TimeLimit = max(0., deadline-time.monotonic()-10.)
            m.optimize()
            native = bool(m.SolCount)
            solution = np.asarray(m.getAttr("X")) if native else initial
            counts = dict(variables=m.NumVars,constraints=m.NumConstrs)
            md = dict(raw_status=m.Status, actual_counts=counts, reduced_model=counts,
                      solver_seconds=m.Runtime,returned_native_incumbent=native,host_memory=mem,
                      total_solve_limit_seconds=min(3600,limit))
    vector = project_expand(p,solution[:3*n].reshape(3,n),solution[3*n:4*n],solution[4*n:5*n])
    value = float(b @ (solution[3*n:4*n]+solution[4*n:5*n]))
    proven = abs(value-lower) <= max(1.e-7, 2*allowance)
    cert = dict(resource_price=price, original_global_lower_bound=bound, roundoff_allowance=allowance,
                feasible_value=value, minimum_usage_slack=slack, largest_one_swap_usage=one_swap,
                adjustable_first_stage_coordinates=2*n if slack>=one_swap else None,
                method="Every original policy is resource-feasible. Price the common resource and select the prescribed cardinality of cheapest projects in each family. Summing original dual balances gives their convex combination as the objective.")
    answer = dict(objective=value, objective_value=value, best_bound=bound,
                  status="optimal" if proven else "feasible_not_proven_optimal", solver_metadata=md,
                  optimality_certificate=cert, diagonal_primal=project_pack(vector))
    answer["validation"] = diagonal_check(data,answer)
    if not answer["validation"]["passed"]:
        raise ValueError(answer["validation"])
    md.update(source_variables=answer["validation"]["variables"],source_constraints=answer["validation"]["constraints"])
    return answer

def diagonal_layout(data):
    import numpy as np
    K=data['K'];k=len(K);dd=data['diagonal_uncertainty'];cap=dd['cardinality'];end=0
    if data.get("project_information_layout")=="diagonal-joint-resource-f64-v1":
        n=dd["project_count"];cs,use,b=project_arrays(n,dd["coefficient_seed"])
    else:
        b=np.asarray(data['b']);n=len(b);cs=np.asarray(dd['cost_diagonals']);use=np.asarray(dd['usage_rows'])
    if dd['identity_A'] is not True or cs.shape!=(3,n) or use.shape!=(3,n) or np.min(b)<0 or min(cs.min(),use.min())<0 or not 0<cap<n or k<1:raise ValueError('Invalid cardinality and diagonal coefficient specification')
    def block(shape):
        nonlocal end
        size=int(np.prod(shape));v=np.arange(end,end+size,dtype=np.int32).reshape(shape);end+=size;return v
    ix={f:block((n,)) for f in ('x','w','beta')};ix['alpha']=block((k,));ix.update({f:block((k,n)) for f in ('y','beta_k','gamma_k','bar_gamma_k','bar_x_k','bar_w_k','bar_y_k')});return dict(b=b,cs=cs,use=use,cap=cap,h=data['h'][0],M=data['M'],k=k,n=n,ix=ix,nv=end)

def diagonal_warm(b):
    import numpy as np
    c=b['cs']*b['b'];a=b['use'];cap=b['cap'];h=b['h'];ix=b['ix'];best=None;lower=-np.inf;price=0.
    def each(lam):
        nonlocal best,lower,price
        ck=c+lam*a;ids=np.argpartition(ck,cap-1,axis=1)[:,:cap];g=np.arange(3)[:,None];usage=float(a[g,ids].sum());obj=float(c[g,ids].sum());bound=obj+lam*(usage-h)
        if bound>lower:lower=bound;price=lam
        if usage<=h+1.e-9 and (best is None or obj<best[0]):best=obj,ids.copy()
        return usage
    if each(0.)>h:
        lo,hi=0.,1.
        while each(hi)>h:
            hi*=2
            if hi>1.e20:raise ValueError('Infeasible common resource budget')
        for _ in range(55):
            mid=(lo+hi)*.5
            if each(mid)>h:lo=mid
            else:hi=mid
    if best is None:raise ValueError('No feasible diagonal allocation')
    alloc=np.zeros((3,b['n']));alloc[np.arange(3)[:,None],best[1]]=1;v=np.zeros(b['nv']);v[ix['x']]=alloc[0];v[ix['w']]=alloc[1];v[ix['y']]=alloc[2];v[ix['alpha'][0]]=1;v[ix['bar_x_k'][0]]=alloc[0];v[ix['bar_w_k'][0]]=alloc[1];v[ix['bar_y_k'][0]]=alloc[2];v[ix['beta_k'][0]]=(b['cs']*alloc).sum(axis=0);allowance=5.e-10*(1+abs(lower))
    return v,dict(lower_bound=lower-allowance,roundoff_allowance=allowance,common_resource_price=price,feasible_objective=best[0],method='Summing the diagonal scenario balances and dual link cancels bar_gamma. The policy objective is a convex combination of three-family cardinality allocations satisfying the shared resource; price the common resource and minimize each family by its cheapest prescribed cardinality.')

def diagonal_matrix(b):
    import numpy as np
    from scipy import sparse
    ix=b['ix'];k=b['k'];n=b['n'];rows=[];cols=[];vals=[];rhs=[];sense=[];start=0
    def term(row,j,v):
        ra,ca,va=np.broadcast_arrays(row,j,v);rows.append(ra.astype(np.int32,copy=False).ravel());cols.append(ca.astype(np.int32,copy=False).ravel());vals.append(va.astype(float,copy=False).ravel())
    def add(shape,ss,r,*terms):
        nonlocal start
        nvar=int(np.prod(shape));row=np.arange(start,start+nvar,dtype=np.int32).reshape(shape);start+=nvar
        for j,v in terms:term(row,j,v)
        sense.append(np.full(nvar,ss));rhs.append(np.broadcast_to(r,shape).astype(float,copy=False).ravel());return row
    for f in ('x','w'):term(add((1,),b'=',b['cap']),ix[f],1)
    term(add((k,),b'=',b['cap'])[:,None],ix['y'],1);term(add((1,),b'=',1),ix['alpha'],1);row=add((n,),b'=',0,(ix['beta'],1));term(row[None,:],ix['bar_gamma_k'],-1)
    add((k,n),b'=',0,(ix['beta_k'],1),(ix['bar_gamma_k'],1),*((ix[g],-b['cs'][j]) for j,g in enumerate(('bar_x_k','bar_w_k','bar_y_k'))));row=add((k,),b'<',b['h']);
    for j,f in enumerate(('x','w','y')):term(row[:,None],ix[f],b['use'][j])
    for f,g in [('x','bar_x_k'),('w','bar_w_k'),('y','bar_y_k')]:
        add((k,n),b'<',0,(ix[g],1),(ix[f],-1));add((k,n),b'<',0,(ix[g],1),(ix['alpha'][:,None],-1));add((k,n),b'>',-1,(ix[g],1),(ix['alpha'][:,None],-1),(ix[f],-1))
    G,B,W,M=ix['gamma_k'],ix['bar_gamma_k'],ix['w'],b['M'];add((k,n),b'<',M,(B,1),(G,-1),(W,M));add((k,n),b'<',0,(B,1),(W,-M));add((k,n),b'>',0,(B,1),(W,M));add((k,n),b'>',-M,(B,1),(G,-1),(W,-M));nv=b['nv'];mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(start,nv)).tocsc();vt=np.full(nv,b'C');ub=np.full(nv,np.inf);lb=np.zeros(nv);c=np.zeros(nv)
    for f in ('x','w','y'):vt[ix[f]]=b'B';ub[ix[f]]=1
    lb[G]=lb[B]=-np.inf;c[ix['beta']]=b['b'];c[ix['beta_k']]=b['b'];return mat,np.concatenate(rhs),np.concatenate(sense),c,lb,ub,vt

def diagonal_check(data,sol):
    import numpy as np
    b=diagonal_layout(data);ix=b['ix'];N=b['n'];K=data['K'];report={};rows=0;v={}
    if "diagonal_primal" in sol:
        if data.get("project_information_layout")!="diagonal-joint-resource-f64-v1":
            raise ValueError("Unexpected project allocation encoding")
        values=project_unpack(sol["diagonal_primal"],b["nv"])
        v={f:values[index] for f,index in ix.items()}
    elif 'diagonal_decisions' in sol:v={g:np.asarray(sol['diagonal_decisions'][g],dtype=float) for g in ix}
    else:
        vals=sol.get('decision_values',sol.get('variables'))
        if not isinstance(vals,dict) or len(vals)!=b['nv']:raise ValueError('Incomplete native allocation')
        names={'y':'y','beta_k':'beta','gamma_k':'gamma','bar_gamma_k':'bar_gamma','bar_x_k':'bar_x','bar_w_k':'bar_w','bar_y_k':'bar_y'}
        for f in ix:
            if f in ('x','w','beta'):v[f]=np.array([vals[f+'_'+str(j)] for j in range(N)])
            elif f=='alpha':v[f]=np.array([vals[f+'_'+str(k)] for k in K])
            else:v[f]=np.array([[vals[names[f]+'_'+str(k)+'_'+str(j)] for j in range(N)] for k in K])
    if any(a.shape!=ix[g].shape or not np.isfinite(a).all() for g,a in v.items()):raise ValueError('Invalid diagonal decision shape or value')
    def add(k,z):
        nonlocal rows
        a=np.asarray(z);report[k]=max(report.get(k,0.),float(a.max(initial=0)));rows+=a.size
    for f in ('x','w','y'):add('cardinality',abs(v[f].sum(axis=-1)-b['cap']))
    add('mix',abs(v['alpha'].sum()-1));add('link',abs(v['beta']-v['bar_gamma_k'].sum(axis=0)));add('balance',abs(v['beta_k']+v['bar_gamma_k']-sum(b['cs'][j]*v[f] for j,f in enumerate(('bar_x_k','bar_w_k','bar_y_k')))));add('resource',v['y']@b['use'][2]+b['use'][0]@v['x']+b['use'][1]@v['w']-b['h']);alpha=v['alpha'][:,None]
    for f,g in [('x','bar_x_k'),('w','bar_w_k'),('y','bar_y_k')]:
        add('product upper decision',v[g]-v[f]);add('product upper mix',v[g]-alpha);add('product lower',alpha-1+v[f]-v[g]);
    w=v['w'];B=v['bar_gamma_k'];G=v['gamma_k'];M=b['M'];add('gamma upper 1',B-G-M*(1-w));add('gamma upper 2',B-M*w);add('gamma lower 1',-M*w-B);add('gamma lower 2',G-M*(1-w)-B);dom=max([-v[f].min() for f in v if f not in ('bar_gamma_k','gamma_k')]+[float(0.)]);
    for f in ('x','w','y'):dom=max(dom,v[f].max()-1,abs(v[f]-np.rint(v[f])).max())
    report['domains']=float(dom);obj=float(b['b']@(v['beta']+v['beta_k'].sum(axis=0)));report['objective']=abs(obj-sol.get('objective_value',sol.get('objective')));return dict(passed=bool(max(report.values())<=1.e-5),variables=b['nv'],constraints=rows,residuals=report,objective_recomputed=obj,method='Original binary domains, cardinality rows, dual links, scenario resource rows, all McCormick and gamma rows, and complete objective')

def solve_diagonal_uncertainty(data,limit=3600):
    if data.get("project_information_layout")=="diagonal-joint-resource-f64-v1":return solve_project_information(data,limit)
    import os,time,numpy as np,gurobipy as gp
    now=time.monotonic();deadline=min(now+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=diagonal_layout(data);initial,cert=diagonal_warm(b);mat,rhs,sense,c,lb,ub,vt=diagonal_matrix(b);mem=memory_settings();upper=float(c@initial)
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=b['nv'],numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,rhs=rhs,sense=sense,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.setAttr('Start',initial);m.Params.BestObjStop=cert['lower_bound']+1.e-4*max(1.,abs(upper));m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else initial;bound=max(cert['lower_bound'],m.ObjBound) if abs(m.ObjBound)<gp.GRB.INFINITY else cert['lower_bound'];md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        obj=float(c@v);return dict(status='optimal' if native and md['raw_status']==2 and v is not initial else 'feasible_not_proven_optimal',objective_value=obj,best_bound=bound,mip_gap=abs(obj-bound)/max(1.,abs(obj)),independent_bound=cert,solver_metadata=md,diagonal_decisions={f:v[ix].tolist() for f,ix in b['ix'].items()})
    sol=export(v);sol['validation']=diagonal_check(data,sol)
    if not sol['validation']['passed']:sol=export(initial);sol['validation']=diagonal_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
