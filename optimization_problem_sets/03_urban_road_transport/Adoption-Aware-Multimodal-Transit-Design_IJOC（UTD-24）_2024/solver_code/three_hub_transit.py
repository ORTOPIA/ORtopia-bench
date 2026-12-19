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

"""Three-hub transit network with shared services and core and potential riders."""
def transit_population(seed,per_class):
    return dict(three_hub_travelers=dict(hubs=['h0','h1','h2'],core_trips=per_class,potential_trips=per_class,seed=seed),Z_fixed=[])

def transit_arrays(data):
    import numpy as np,random
    if 'three_hub_travelers' in data:
        p=data['three_hub_travelers'];n=p['core_trips'];m=p['potential_trips'];h=p['hubs'];rng=random.Random(p['seed']);H=len(h)
        def matrices(count,lo,hi):
            a=np.zeros((count,H,H));mask=~np.eye(H,dtype=bool);a[:,mask]=np.fromiter((rng.uniform(lo,hi) for _ in range(count*H*(H-1))),float).reshape(count,-1);return a
        beta=matrices(1,.4,1)[0];tau=matrices(n+m,.08,.2);gamma=matrices(n+m,2,5);wt=np.fromiter((rng.uniform(.8,2) for _ in range(n+m)),float);o=np.arange(n+m)%H;dest=(o+1)%H;phi=1.1;M=np.full(m,10*H);trip=[f't{i}' for i in range(n+m)]
    else:
        h=data['H'];trip=data['T'];n=len(data['T_{core}']);m=len(data['T_{latent}']);H=len(h);o=np.array([h.index(data['origin_r'][r]) for r in trip]);dest=np.array([h.index(data['destination_r'][r]) for r in trip]);phi=data['varphi'];M=np.array([data['M_pi_r'][r]['p'] for r in trip[n:]]);wt=np.array([data['p_r'][r] for r in trip]);beta=np.array([[data['beta_hl'][i][j] for j in h] for i in h]);tau,gamma=[np.array([[[data[k][r][i][j] for j in h] for i in h] for r in trip]) for k in ('tau_hl_r','gamma_ij_r')]
        if data['N']!=h or trip!=data['T_{core}']+data['T_{latent}'] or any(data['x_pi'][r]!={'p':[[h[o[i]],h[dest[i]]]]} or data['RP_r'][r] or data['A_r'][r]!=['p'] or data['g_pi'][r]['p']!=tau[i,o[i],dest[i]] for i,r in enumerate(trip) if i>=n):raise ValueError('Expected a direct potential adoption path per latent trip')
    if H!=3 or n<1 or m<1 or (o==dest).any() or not np.isfinite(tau).all() or not np.isfinite(gamma).all() or min(np.min(tau),np.min(gamma),np.min(beta),np.min(wt))<0 or (M<gamma[np.arange(n,n+m),o[n:],dest[n:]].max(initial=0)).any():raise ValueError('Unsupported three-hub demand or adoption bound')
    # Path activation has nonpositive objective coefficient for all generated latent trips.
    rr=np.arange(n+m);direct=tau[rr,o,dest];
    if (direct[n:]>phi).any():raise ValueError('A latent adoption cost is positive')
    return dict(n=n,m=m,R=n+m,h=h,trip=trip,o=o,d=dest,other=3-o-dest,wt=wt,beta=beta,tau=tau,gamma=gamma,phi=phi,M=M,direct=direct,fixed=[(h.index(i),h.index(j)) for i,j in data['Z_fixed']])

def transit_plan(b):
    import itertools,numpy as np
    N=b['n'];R=b['R'];r=np.arange(R);o,d,k=b['o'],b['d'],b['other'];indices=[(i,j) for i in range(3) for j in range(3) if i!=j];best=np.inf;tested=0
    for bits in itertools.product((0,1),repeat=6):
        z=np.zeros((3,3),dtype=np.int8);z[tuple(np.array(indices).T)]=bits
        if any(not z[i,j] for i,j in b['fixed']) or np.any(z.sum(1)!=z.sum(0)):continue
        tested+=1
        direct=np.where(z[o,d],np.minimum(b['tau'][r,o,d],b['gamma'][r,o,d]),b['gamma'][r,o,d]);a=np.where(z[o,k],np.minimum(b['tau'][r,o,k],b['gamma'][r,o,k]),b['gamma'][r,o,k]);c=np.where(z[k,d],np.minimum(b['tau'][r,k,d],b['gamma'][r,k,d]),b['gamma'][r,k,d]);goods=np.minimum(direct,a+c);value=float((b['beta']*z).sum()+b['wt'][:N]@goods[:N]+ (b['wt'][N:]*(b['direct'][N:]-b['phi']))@z[o[N:],d[N:]])
        if value<best:best=value;Z=z.copy()
    if not np.isfinite(best):raise ValueError('No balanced network satisfies the fixed arcs')
    z=Z;transit=(z[None,:,:]>0)&(b['tau']<=b['gamma']);price=np.where(transit,b['tau'],b['gamma']);walk=(price[r,o,k]+price[r,k,d]<price[r,o,d]);adopt=z[o[N:],d[N:]]>0;walk[N:]&=~adopt;x=np.zeros((R,3,3),np.int8);y=x.copy();g=np.zeros(R)
    def pick(rids,a,dest,force=None):
        v=transit[rids,a,dest];v=v if force is None else (v|force);x[rids[v],a[v],dest[v]]=1;y[rids[~v],a[~v],dest[~v]]=1;g[rids]+=np.where(v,b['tau'][rids,a,dest],b['gamma'][rids,a,dest])
    take=r[~walk];pick(take,o[take],d[take],np.r_[np.zeros(N,dtype=bool),adopt][take]);take=r[walk];pick(take,o[take],k[take]);pick(take,k[take],d[take]);return Z,x,y,g,adopt.astype(float),best,tested

def transit_check(data,sol):
    import numpy as np
    b=transit_arrays(data);R,N,m=b['R'],b['n'],b['m'];r=np.arange(R);h=b['h'];tr=b['trip'];o,d=b['o'],b['d'];raw=sol.get('decision_values',sol.get('variables'))
    if raw is not None:
        z=np.array([[raw[f'z_{i}_{j}'] for j in h] for i in h],float);x,y=[np.array([[[raw[f'{k}_{a}_{i}_{j}'] for j in h] for i in h] for a in tr],float) for k in ('x','y')];g=np.array([raw[f'g_{a}'] for a in tr],float);f,lam=[np.array([raw[f'{k}_{a}_p'] for a in tr[N:]],float) for k in ('f','lambda')]
    else:
        p=sol['transit_network'];z=np.array(p['active_services'],float);g=np.array(p['trip_costs'],float);f=np.array(p['f'],float);lam=np.array(p['lambda'],float);x,y=[np.zeros((R,3,3)) for _ in range(2)];
        for name,val in [('transit_arcs',x),('shuttle_arcs',y)]:
            if len(p[name])!=R:raise ValueError('Route count mismatch')
            for i,codes in enumerate(p[name]):
                if not isinstance(codes,list) or any(type(k)!=int or not 0<=k<9 for k in codes) or len(set(codes))!=len(codes):raise ValueError('Invalid trip arc')
                val[i].ravel()[codes]=1
    if any(a.shape!=shape or not np.isfinite(a).all() for a,shape in [(z,(3,3)),(x,(R,3,3)),(y,(R,3,3)),(g,(R,)),(f,(m,)),(lam,(m,))]):raise ValueError('Invalid traveler decisions')
    bad={};peak=0.
    def test(k,q,eq=False):
        nonlocal peak
        e=float((np.abs(q) if eq else np.asarray(q)).max(initial=0));peak=max(peak,e)
        if e>1e-5:bad[k]=e
    for k,var in [('z',z),('x',x),('y',y),('f',f),('lambda',lam)]:test(k+'_integrality',var-np.rint(var),True);test(k+'_domain',np.maximum(-var,var-1))
    test('g_lower',-g);test('balance',z.sum(1)-z.sum(0),True)
    for i,j in b['fixed']:test('fixed_arc',z[i,j]-1,True)
    cost=(x*b['tau']+y*b['gamma']).sum((1,2));test('generalized_cost',cost-g,True);expected=np.zeros((R,3));expected[r,o]=1;expected[r,d]=-1;used=x+y;test('trip_flow',used.sum(2)-used.sum(1)-expected,True);test('service_link',x-z[None,:,:]);a=z[o[N:],d[N:]];test('path_cover',f-a,True);test('adoption_cost_upper',g[N:]-b['direct'][N:]-b['M']*(1-f));test('adoption_active',lam-f);outside=x[N:].copy();chosen=outside[np.arange(m),o[N:],d[N:]].copy();outside[np.arange(m),o[N:],d[N:]]=0;test('adoption_outside',lam[:,None,None]+outside-1);test('adoption_lower',chosen-outside.sum((1,2))-lam);obj=float((b['beta']*z).sum()+b['wt'][:N]@g[:N]+(b['wt'][N:]*(b['direct'][N:]-b['phi']))@lam);claimed=float(sol.get('objective_value',sol.get('objective')))
    if not np.isfinite(claimed):raise ValueError('Nonfinite reported transit cost')
    test('objective',obj-claimed,True);return dict(passed=peak<=1e-5,method='explicit_balanced_hub_service_trip_flow_adoption_and_path_cost_inequalities',variables=9+19*R+2*m,constraints=3+len(b['fixed'])+13*R+13*m,objective_recomputed=obj,max_violation=peak,violations=bad)

def solve_transit(data,limit=3600,reference=None):
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=transit_arrays(data);Z,X,Y,G,F,lower,tested=transit_plan(b);R,N,m=b['R'],b['n'],b['m'];r=np.arange(R);k=np.arange(m);h=np.arange(3);z=np.arange(9,dtype=np.int32).reshape(3,3);x=9+np.arange(R*9,dtype=np.int32).reshape(R,3,3);y=x+9*R;g=9+18*R+np.arange(R,dtype=np.int32);f=9+19*R+np.arange(m,dtype=np.int32);lam=f+m;nv=int(lam[-1]+1);a=b['o'][N:];d=b['d'][N:];rows=[];cols=[];vals=[];rhs=[];sense=[];i=0
    def add(cnt,v,s):
        nonlocal i
        rr=np.arange(i,i+cnt,dtype=np.int32);i+=cnt;rhs.append(np.broadcast_to(v,(cnt,)).astype(float,copy=False));sense.append(np.full(cnt,s));return rr
    def term(row,col,val):
        rr,cc,vv=np.broadcast_arrays(row,col,val);rows.append(rr.astype(np.int32,copy=False).ravel());cols.append(cc.astype(np.int32,copy=False).ravel());vals.append(vv.astype(float,copy=False).ravel())
    q=add(3,0,b'=');term(q[:,None],z,1);term(q[None,:],z,-1)
    for ij in b['fixed']:q=add(1,1,b'=');term(q,z[ij],1)
    q=add(R,0,b'=');term(q,g,1);term(q[:,None,None],x,-b['tau']);term(q[:,None,None],y,-b['gamma']);target=np.zeros((R,3));target[r,b['o']]=1;target[r,b['d']]=-1;q=add(3*R,target.ravel(),b'=').reshape(R,3)
    for arc in (x,y):term(q[:,:,None],arc,1);term(q[:,None,:],arc,-1)
    q=add(9*R,0,b'<').reshape(R,3,3);term(q,x,1);term(q,z[None,:,:],-1);q=add(m,0,b'<');term(q,f,1);term(q,z[a,d],-1);q=add(m,0,b'<');term(q,z[a,d],1);term(q,f,-1);q=add(m,b['direct'][N:]+b['M'],b'<');term(q,g[N:],1);term(q,f,b['M']);q=add(m,0,b'<');term(q,lam,1);term(q,f,-1);outside=np.arange(9)[None,:]!=((a*3+d)[:,None]);other=x[N:].reshape(m,9)[outside].reshape(m,8);q=add(8*m,1,b'<').reshape(m,8);term(q,lam[:,None],1);term(q,other,1);q=add(m,0,b'<');term(q,lam,-1);term(q,x[N:][k,a,d],1);term(q[:,None],other,-1);q=add(1,0,b'=');term(q,z,b['beta']);term(q,g[:N],b['wt'][:N]);term(q,lam,b['wt'][N:]*(b['direct'][N:]-b['phi']));term(q,nv,-1)
    M=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(i,nv+1)).tocsc();M.eliminate_zeros();del rows,cols,vals;rhs=np.concatenate(rhs);sense=np.concatenate(sense);ub=np.ones(nv+1);ub[g]=ub[-1]=gp.GRB.INFINITY;lb=np.zeros(nv+1);lb[-1]=lower-1e-7;vt=np.full(nv+1,b'B');vt[g]=vt[-1]=b'C';obj=np.zeros(nv+1);obj[-1]=1;warm=np.empty(nv+1);warm[z]=Z;warm[x]=X;warm[y]=Y;warm[g]=G;warm[f]=warm[lam]=F;warm[-1]=lower;mem=memory_settings()
    if reference is not None:warm=reference
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=i,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(M.data,M.indices,M.indptr)) as model:
            del M,lb,ub,vt,rhs,sense;model.setAttr('Start',warm);model.Params.Presolve=0;model.Params.MIPGap=1.e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-15);model.optimize()
            if not model.SolCount:raise ValueError(f'No Gurobi transit network incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'));bound=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=model.Params.TimeLimit,native_objective=model.ObjVal)
    def paths(indices):
        rows=[[] for _ in range(R)];idx,j=np.nonzero(point[indices].reshape(R,9)>.5)
        for rr,cc in zip(idx.tolist(),j.tolist()):rows[rr].append(cc)
        return rows
    plan=dict(active_services=np.rint(point[z]).astype(int).tolist(),trip_costs=point[g].tolist(),f=np.rint(point[f]).astype(int).tolist(),transit_arcs=paths(x),shuttle_arcs=paths(y));plan['lambda']=np.rint(point[lam]).astype(int).tolist();objective=float((b['beta']*point[z]).sum()+b['wt'][:N]@point[g[:N]]+(b['wt'][N:]*(b['direct'][N:]-b['phi']))@point[lam]);sol=dict(status='optimal' if abs(objective-lower)<=1e-5 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=abs(objective-bound)/max(1.,abs(objective)),transit_network=plan,solver_metadata=md,optimality_certificate=dict(lower_bound=lower,balanced_designs_tested=tested,method='Enumerate every balanced directed three-hub service design; self arcs have zero cost and do not help travel. Core trips take a cheapest simple path. Potential riders can adopt their only candidate precisely when its direct service is open.' ));sol['validation']=transit_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol,point
