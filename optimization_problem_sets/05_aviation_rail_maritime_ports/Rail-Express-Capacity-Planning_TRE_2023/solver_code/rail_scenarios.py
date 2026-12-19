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

"""Original stochastic coach activation and freight allocation across shared rail scenarios."""
def rail_arrays(data):
    import numpy as np
    s=data['rail_scenarios'];n=s['orders'];W=s['count']
    if n<2 or W<1 or data['trains']!=['Baggage','Reserved','Freight'] or data['stations']!=['Origin','Midway','Terminal']:raise ValueError('Invalid railway scenario dimensions')
    r=np.random.Generator(np.random.PCG64(s['seed']))
    origin=r.integers(0,2,n);priority=r.integers(0,2,n).astype(bool)
    D=r.integers(1,5,(W,n),dtype=np.int16);shipment=np.maximum(1,D//2)
    cap=int(shipment.sum(axis=1).max());group=[max(1,int(shipment[:,origin==g].sum(axis=1).max())) for g in (0,1)]
    c2=max(1,cap//2);u=r.integers(1,c2+1,(W,3))
    fare=r.integers(2,10,(3,n));profit=np.where(priority,28,18)-fare;penalty=np.where(priority,10,5)
    return (origin,D,cap,group,c2,u,profit,penalty)

def rail_data(r,n,W):
    data=dict(rail_scenarios=dict(orders=n,count=W,seed=r.getrandbits(63)),trains=['Baggage','Reserved','Freight'],stations=['Origin','Midway','Terminal'])
    origin,D,cap,group,c2,u,profit,penalty=rail_arrays(data)
    return data,dict(baggage_allocation='max(1,floor(order demand/2)) in every scenario',other_trains='unused',overflow='demand minus baggage allocation'),dict(peak_baggage_load=cap,terminal_handling_capacity=cap,peak_capacity_headroom=0)

def rail_policy_optimum(arrays):
    import numpy as np
    from ortools.graph.python import min_cost_flow
    origin,D,cap,group,c2,u,profit,penalty=arrays;W,n=D.shape
    groups=n+2*np.arange(3)[:,None]+origin[None,:]
    rail_nodes=n+6+np.arange(3);sink=n+9
    best=-float('inf');values=[]
    def policy(alpha,beta,export):
        flow=min_cost_flow.SimpleMinCostFlow()
        # A unit follows exactly one train-origin-terminal path or the overflow arc.
        arcs=flow.add_arcs_with_capacity_and_unit_cost(np.broadcast_to(np.arange(n),(3,n)).ravel(),groups.ravel(),np.full(3*n,4),-profit.ravel())
        oa=flow.add_arcs_with_capacity_and_unit_cost(np.arange(n),np.full(n,sink),np.full(n,4),penalty)
        flow.add_arcs_with_capacity_and_unit_cost(n+np.arange(6),np.repeat(rail_nodes,2),np.tile(group,3),np.zeros(6,dtype=int))
        finals=flow.add_arcs_with_capacity_and_unit_cost(rail_nodes,np.full(3,sink),[cap,cap,cap*beta],np.zeros(3,dtype=int))
        value=0;nodes=np.r_[np.arange(n),sink]
        if export:gamma=np.empty((W,3,n),dtype=np.int8);overflow=np.empty((W,n),dtype=np.int8)
        for i in range(W):
            flow.set_arc_capacity(int(finals[1]),min(cap,c2*alpha if alpha else int(u[i,1])))
            flow.set_nodes_supplies(nodes,np.r_[D[i],-int(D[i].sum())])
            if flow.solve()!=flow.OPTIMAL:raise ValueError('Rail scenario minimum-cost flow failed')
            value-=flow.optimal_cost()
            if export:gamma[i]=flow.flows(arcs).reshape(3,n);overflow[i]=flow.flows(oa)
        value=value/W-18*alpha-38*beta
        return (gamma,overflow) if export else value
    for a in range(4):
        for b in range(2):
            value=policy(a,b,False);values.append(dict(coaches=a,freight=b,objective=value))
            if value>best:best,a_best,b_best=value,a,b
    gamma,over=policy(a_best,b_best,True)
    return a_best,b_best,gamma,over,best,values

def rail_layout(n,W):
    import numpy as np
    idx=np.arange(3,3+W*(4*n+9),dtype=np.int32).reshape(W,-1)
    return idx[:,:3*n].reshape(W,3,n),idx[:,3*n:4*n],idx[:,4*n:].reshape(W,3,3)

def rail_check(data,sol,tol=1.e-5):
    import numpy as np
    origin,D,cap,group,c2,u,profit,penalty=rail_arrays(data);W,n=D.shape
    if 'rail_decisions' in sol:
        z=sol['rail_decisions'];alpha,mu,beta=z['reserved_coaches'],z['reserved_enabled'],z['freight_enabled'];ga,th,lam=(np.asarray(z[key],dtype=float) for key in ('shipped','overflow','onboard'))
    else:
        v=sol.get('variables',sol.get('decision_values'));trains=data['trains'];stations=data['stations']
        if len(v)!=3+W*(4*n+9):raise ValueError('Incomplete railway decisions')
        alpha,mu,beta=v['alpha_Reserved'],v['mu_Reserved'],v['beta_Freight']
        ga=np.fromiter((v[f'gamma_W{w}_{t}_O{i}'] for w in range(W) for t in trains for i in range(n)),float).reshape(W,3,n)
        th=np.fromiter((v[f'theta_W{w}_O{i}'] for w in range(W) for i in range(n)),float).reshape(W,n)
        lam=np.fromiter((v[f'lambda_W{w}_{t}_{s}'] for w in range(W) for t in trains for s in stations),float).reshape(W,3,3)
    if ga.shape!=(W,3,n) or th.shape!=(W,n) or lam.shape!=(W,3,3):raise ValueError('Wrong order, train, or station axes')
    if not all(np.isfinite(x).all() for x in [ga,th,lam,[alpha,mu,beta]]):raise ValueError('Nonfinite railway decisions')
    res={};rows=0
    def add(key,a):
        nonlocal rows
        a=np.asarray(a);res[key]=float(a.max(initial=0));rows+=a.size
    add('eq2_coach_activation',[mu-alpha,alpha-3*mu])
    total=ga.sum(axis=2);group_load=[ga[:,:,origin==j].sum(axis=2) for j in (0,1)]
    add('eq7_orders',abs(ga.sum(axis=1)+th-D));add('eq8_baggage',total[:,0]-cap)
    add('eq9_reserved',total[:,1]-(u[:,1]*(1-mu)+c2*alpha))
    add('eq10_origin',abs(group_load[0]-lam[:,:,0]));add('eq11_midway',abs(lam[:,:,1]-lam[:,:,0]-group_load[1]));add('eq11_terminal',abs(lam[:,:,2]-lam[:,:,1]+total))
    add('eq12_freight',lam[:,2,:]-cap*beta)
    add('eq13_station_origin',group_load[0]-group[0]);add('eq13_station_midway',group_load[1]-group[1]);add('eq13_station_terminal',total-cap)
    res['domains']=max(float(max(0.,-min(alpha,mu,beta),mu-1,beta-1)),*(float(max(0.,-x.min(),np.abs(x-np.rint(x)).max())) for x in (ga,th,lam,np.array([alpha,mu,beta]))))
    value=float((np.einsum('wki,ki->',ga,profit)-np.einsum('wi,i->',th,penalty))/W-18*alpha-38*beta)
    res['objective']=abs(value-sol.get('objective_value',sol.get('objective',value)))
    return dict(passed=bool(max(res.values())<=tol),variables=3+W*(4*n+9),constraints=rows,residuals=res,objective_recomputed=value,method='all stochastic rail order balances, coach and train capacities, onboard propagation and per-station handling limits')

def rail_matrix(arrays):
    import numpy as np
    from scipy import sparse
    origin,D,cap,group,c2,u,profit,penalty=arrays;W,n=D.shape
    ga,th,lam=rail_layout(n,W);nv=3+W*(4*n+9);start=0;rows=[];cols=[];vals=[];rhs=[];sense=[]
    def term(r,c,x):
        ra,ca,va=np.broadcast_arrays(r,c,x);rows.append(ra.ravel().astype(np.int32,copy=False));cols.append(ca.ravel().astype(np.int32,copy=False));vals.append(va.ravel().astype(float,copy=False))
    def add(shape,ss,rr,*terms):
        nonlocal start
        size=int(np.prod(shape));r=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        for c,v in terms:term(r,c,v)
        rhs.append(np.broadcast_to(rr,shape).astype(float).ravel());sense.append(np.full(size,ss))
        return r
    add((1,),b'<',0,(0,-1),(1,1));add((1,),b'<',0,(0,1),(1,-3))
    add((W,n),b'=',D,(ga[:,0],1),(ga[:,1],1),(ga[:,2],1),(th,1))
    rr=add((W,),b'<',cap);term(rr[:,None],ga[:,0],1)
    rr=add((W,),b'<',u[:,1],(1,u[:,1]),(0,-c2));term(rr[:,None],ga[:,1],1)
    for j in range(3):
        if j==0:rr=add((W,3),b'=',0,(lam[:,:,0],-1));inds=np.flatnonzero(origin==0)
        elif j==1:rr=add((W,3),b'=',0,(lam[:,:,0],1),(lam[:,:,1],-1));inds=np.flatnonzero(origin==1)
        else:rr=add((W,3),b'=',0,(lam[:,:,1],-1),(lam[:,:,2],1));inds=np.arange(n)
        term(rr[:,:,None],ga[:,:,inds],1)
    add((W,3),b'<',0,(lam[:,2,:],1),(2,-cap))
    for j,inds in enumerate([np.flatnonzero(origin==0),np.flatnonzero(origin==1),np.arange(n)]):
        rr=add((W,3),b'<',group[j] if j<2 else cap);term(rr[:,:,None],ga[:,:,inds],1)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(start,nv)).tocsc()
    c=np.zeros(nv);c[:3]=[-18,0,-38];c[ga]=profit[None,:,:]/W;c[th]=-penalty[None,:]/W
    vt=np.full(nv,b'I');vt[1:3]=b'B'
    return mat,np.concatenate(rhs),np.concatenate(sense),c,vt

def solve_rail(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    started=time.monotonic();deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    arr=rail_arrays(data);origin,D,cap,group,c2,u,profit,penalty=arr;W,n=D.shape
    a,b,g,o,opt,policy=rail_policy_optimum(arr);ga,th,lam=rail_layout(n,W)
    first=np.zeros(3+W*(4*n+9));first[:3]=[a,int(a>0),b];first[ga]=g;first[th]=o;first[lam[:,:,0]]=g[:,:,origin==0].sum(axis=2);first[lam[:,:,1]]=g.sum(axis=2)
    mat,rhs,sense,c,vt=rail_matrix(arr);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,modelsense=-1,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat
            m.setAttr('Start',m.getVars(),first);m.Params.BestObjStop=opt-1.e-8;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-35);m.optimize()
            native=bool(m.SolCount);vec=np.asarray(m.getAttr('X')) if native else first
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=3600,remaining_gurobi_limit=m.Params.TimeLimit)
    def export(x):
        x=np.rint(x).astype(np.int32)
        return dict(status='optimal',objective=opt,objective_value=opt,best_bound=opt,mip_gap=0.,rail_decisions=dict(reserved_coaches=int(x[0]),reserved_enabled=int(x[1]),freight_enabled=int(x[2]),shipped=x[ga].tolist(),overflow=x[th].tolist(),onboard=x[lam].tolist()),
                    solver_metadata=md,optimality_certificate=dict(method='Each of the eight shared fleet decisions was evaluated over all scenarios with integral minimum-cost flows on the original origin-train-terminal capacity network.',policies=policy))
    sol=export(vec);sol['validation']=rail_check(data,sol)
    if not sol['validation']['passed']:sol=export(first);sol['validation']=rail_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
