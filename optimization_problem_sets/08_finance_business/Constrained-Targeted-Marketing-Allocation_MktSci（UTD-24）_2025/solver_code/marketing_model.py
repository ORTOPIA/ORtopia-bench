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

"""Sparse matrix and certificate for the benchmark's three-action marketing LP."""
def marketing_coefficients(data):
    import numpy as np
    spec=data['population']
    if spec['encoding']!='individual_actions_pcg64_v1' or data['J']!=['mail','push','voucher'] or data['K']!=['A','B','C']:
        raise ValueError('Unexpected marketing index sets')
    n=spec['individuals_per_group']
    if type(n)is not int or n<2:raise ValueError('Invalid group size')
    shape=(3,n,3);rng=np.random.Generator(np.random.PCG64(spec['coefficient_seed']))
    return tuple(rng.uniform(lo,hi,size=shape) for lo,hi in ((.2,3.),(.4,1.6),(.6,1.4)))

def make_population(n,r):
    import numpy as np
    groups=['A','B','C'];actions=['mail','push','voucher']
    data=dict(J=actions,K=groups,population=dict(encoding='individual_actions_pcg64_v1',individuals_per_group=n,coefficient_seed=r.getrandbits(63)))
    price,cost,impact=marketing_coefficients(data)
    generator=np.random.Generator(np.random.PCG64(r.getrandbits(63)))
    witness=generator.uniform(.1,.6,size=(3,n,3));witness/=witness.sum(axis=2,keepdims=True)
    shares=witness.sum(axis=1);spend=np.einsum('gij,gij->g',cost,witness);effect=np.einsum('gij,gij->g',impact,witness)
    def by_action(values):return {g:dict(zip(actions,values[k].tolist())) for k,g in enumerate(groups)}
    data.update({'a_k^j':by_action(.92*shares),'b_k^j':by_action(1.06*shares),
                 'L_k':dict(zip(groups,(.965*spend).tolist())),'U_k':dict(zip(groups,(1.035*spend).tolist())),
                 'λ_j^{k_1k_2}':{j:{g:{h:1. for h in groups if h!=g} for g in groups} for j in actions},
                 'g_j^{k_1k_2}':{j:{g:{h:float((shares[k,a]-shares[l,a])/n+.012) for l,h in enumerate(groups) if h!=g} for k,g in enumerate(groups)} for a,j in enumerate(actions)},
                 'γ^{k_1k_2}':{g:{h:1. for h in groups if h!=g} for g in groups},
                 'h^{k_1k_2}':{g:{h:float((effect[k]-effect[l])/n+.015) for l,h in enumerate(groups) if h!=g} for k,g in enumerate(groups)}})
    return data,dict(generation='normalized positive random allocations, individually capped at one'),dict(group_spend=spend.tolist(),group_action_mass=shares.tolist(),max_individual_use=1.)

def marketing_ranges(data):
    """Use group subtotals to evaluate the original action, budget and fairness rows."""
    import numpy as np
    groups=data['K'];actions=data['J'];n=data['population']['individuals_per_group']
    lower=[];upper=[];weights=[]
    def row(terms,lo,hi):
        w=np.zeros(15)
        for i,v in terms.items():w[i]=v
        weights.append(w);lower.append(lo);upper.append(hi)
    for g,G in enumerate(groups):
        for j,J in enumerate(actions):
            row({3*g+j:1.},data['a_k^j'][G][J],data['b_k^j'][G][J])
        row({9+g:1.},data['L_k'][G],data['U_k'][G])
    for g,G in enumerate(groups):
        for l,L in enumerate(groups):
            if l==g:continue
            for j,J in enumerate(actions):
                row({3*g+j:1./n,3*l+j:-data['λ_j^{k_1k_2}'][J][G][L]/n},-np.inf,data['g_j^{k_1k_2}'][J][G][L])
            row({12+g:1./n,12+l:-data['γ^{k_1k_2}'][G][L]/n},-np.inf,data['h^{k_1k_2}'][G][L])
    return np.array(weights),np.array(lower),np.array(upper)

def verify_allocation(data,price,cost,impact,x,tol=1e-5):
    import numpy as np
    group=np.r_[x.sum(axis=1).ravel(),np.einsum('gij,gij->g',cost,x),np.einsum('gij,gij->g',impact,x)]
    rows,lower,upper=marketing_ranges(data);actual=rows@group
    residuals=dict(individual_cap=float(np.max(x.sum(axis=2)-1,initial=0)),lower_bound=float(np.max(-x,initial=0)),upper_bound=float(np.max(x-1,initial=0)),
                   group_lower=float(np.max(lower-actual,initial=0)),group_upper=float(np.max(actual-upper,initial=0)))
    Nv=x.size;numrows=x.shape[0]*x.shape[1]+len(rows)+int(np.isfinite(lower).sum())
    return dict(passed=max(residuals.values())<=tol,variables=Nv,constraints=numrows,residuals=residuals,
                objective_recomputed=float(np.einsum('gij,gij->',price,x)),method='full_individual_and_group_marketing_constraints')

def check_marketing(data,candidate,tol=1e-5):
    import numpy as np
    price,cost,impact=marketing_coefficients(data);n=price.shape[1];named=candidate['decision_values']
    if len(named)!=price.size:raise ValueError('Provide every individual-action variable')
    x=np.fromiter((named[f'x_{G}{i}_{a}'] for G in data['K'] for i in range(n) for a in data['J']),dtype=float,count=price.size).reshape(price.shape)
    if not np.isfinite(x).all():raise ValueError('Nonfinite individual action')
    report=verify_allocation(data,price,cost,impact,x,tol)
    claim=candidate.get('objective',candidate.get('objective_value'))
    if claim is not None and abs(float(claim)-report['objective_recomputed'])>max(tol,1e-9*abs(report['objective_recomputed'])):report['passed']=False
    return report

def solve_marketing(data):
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    import time
    started=time.monotonic();deadline=started+3600
    price,cost,impact=marketing_coefficients(data);group_count,n,action_count=price.shape;people=group_count*n;columns=price.size
    # Original fairness/budget rows use just fifteen shared sums. Explicit
    # equalities for these sums preserve the projection onto all original x.
    group_matrix,lower,upper=marketing_ranges(data)
    ids=np.arange(columns,dtype=np.int32);person=ids//3;group=person//n;act=ids%3
    row=np.concatenate((person,people+3*group+act,people+9+group,people+12+group))
    col=np.tile(ids,4);val=np.r_[np.ones(2*columns),cost.ravel(),impact.ravel()]
    xmatrix=sparse.coo_matrix((val,(row,col)),shape=(people+15,columns)).tocsc()
    del ids,person,group,act,row,col,val
    base=sparse.hstack((xmatrix,sparse.vstack((sparse.csc_matrix((people,15)),-sparse.eye(15)))) ,format='csc')
    del xmatrix
    positive=np.isfinite(lower)
    normrows=np.r_[group_matrix,group_matrix[positive]]
    tail=sparse.hstack((sparse.csc_matrix((len(normrows),columns)),sparse.csc_matrix(normrows)),format='csc')
    matrix=sparse.vstack((base,tail),format='csc');del base,tail
    rhs=np.r_[np.ones(people),np.zeros(15),upper,lower[positive]]
    sense=np.r_[np.full(people,b'<'),np.full(15,b'='),np.full(len(upper),b'<'),np.full(positive.sum(),b'>')]
    objective=np.r_[price.ravel(),np.zeros(15)]
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.start()
        with gp.loadModel(env=env,numvars=columns+15,numconstrs=len(rhs),obj=objective,ub=np.r_[np.ones(columns),np.full(15,gp.GRB.INFINITY)],modelsense=-1,sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            # The unconstrained per-person maximizer is a valid candidate for
            # the coupled model only after checking every group/resource row.
            top=np.argmax(price,axis=2);start=np.eye(3)[top];verify=verify_allocation(data,price,cost,impact,start)
            if verify['passed']:
                vb=np.full(columns+15,-1,dtype=int);vb[np.arange(people)*3+top.ravel()]=0;vb[columns:]=0
                cb=np.zeros(len(rhs),dtype=int);cb[:people+15]=-1
                model.setAttr('VBasis',model.getVars(),vb);model.setAttr('CBasis',model.getConstrs(),cb)
                model.Params.LPWarmStart=1;model.Params.Method=1
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise RuntimeError(f'Marketing LP has no incumbent, Gurobi status {model.Status}')
            x=np.asarray(model.getAttr('X')[:columns]).reshape(price.shape);native_obj=model.ObjVal
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,
                      host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
    report=verify_allocation(data,price,cost,impact,x)
    bound=float(price.max(axis=2).sum());optimal=report['passed'] and abs(bound-native_obj)<=1e-6*max(1.,abs(bound))
    named={}
    for g,G in enumerate(data['K']):
        for i in range(n):
            for j,J in enumerate(data['J']):
                value=x[g,i,j];named[f'x_{G}{i}_{J}']=int(value) if value==0 or value==1 else float(value)
    result=dict(status='optimal' if meta['raw_status']==2 or optimal else 'feasible_not_proven_optimal',objective=native_obj,decision_values=named,
                validation=report,solver_metadata=meta,original_variables=columns,original_constraints=report['constraints'],individual_price_upper_bound=bound)
    if optimal:result['optimality_certificate']='At most one unit of action mass per person and nonnegative prices give the sum of individual maximum prices as an upper bound. The returned allocation satisfies each coupled group constraint and attains the sum.'
    return result
