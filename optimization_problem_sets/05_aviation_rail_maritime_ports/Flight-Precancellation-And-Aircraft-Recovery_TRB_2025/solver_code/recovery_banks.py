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

"""Nonanticipative advance cancellations and two connected flight banks for one aircraft."""
def air_recovery_population(count,seed):
    if count<1:raise ValueError('Positive scenario count is required')
    return dict(recovery_population=dict(scenarios=count,seed=seed,aircraft=['a0'],banks=2,airports=['A','B'],flights=['f0_0','f0_1','f1_0','f1_1'])),dict(scope='The planted aircraft operates its own first-bank flight and the non-cancelled second-bank flight; each window is sized to the copy used by the planted path.')

def air_arrays(data):
    import numpy as np,random
    fs=['f0_0','f0_1','f1_0','f1_1']
    if 'recovery_population' in data:
        p=data['recovery_population'];W=p['scenarios'];rng=random.Random(p['seed']);early=np.array([rng.randint(9,19) for _ in fs]);pen=rng.randint(5,15);cancel=np.empty((W,4));sw=np.zeros((W,4));cap=np.zeros((W,2,2));
        if not W>=1 or p['aircraft']!=['a0'] or p['banks']!=2 or p['flights']!=fs or p['airports']!=['A','B']:raise ValueError('Invalid recovery population')
        for w in range(W):
            cancel[w]=early+[rng.randint(5,20) for _ in fs];cap[w,0,rng.randrange(2)]=1;sw[w,1]=rng.randint(1,5);rng.randrange(2);cap[w,1,rng.randrange(2)]=1;sw[w,3]=rng.randint(1,5)
        delay=np.arange(1,W+1,dtype=float);probs=np.full(W,1/W)
    else:
        if data['flights']!=fs or list(data['aircraft'])!=['a0'] or data['base_requirement']!={'A':1}:raise ValueError('Expected a single two-bank flight recovery network')
        W=len(data['scenarios']);early=np.array([data['advance_cancel_cost'][j] for j in fs]);pen=data['base_penalty']['A'];cap=np.zeros((W,2,2));sw=np.zeros((W,4));cancel=np.empty((W,4));delay=np.empty(W);probs=np.empty(W)
        for w in range(W):
            sc=data['scenarios'][f's{w}'];copies=sc['flight_copies'];probs[w]=sc['probability'];cancel[w]=[sc['cancel_cost'][j] for j in fs];delay[w]=copies[1]['delay_cost'];
            if len(copies)!=8 or not sc['horizon']==40:raise ValueError('Invalid recovery horizon or flight copies')
            for j in range(4):
                bank=j//2;src,dest=(('A','B') if not bank else ('B','A'));sw[w,j]=copies[2*j]['swap_cost']['a0']
                for d in range(2):
                    cp=copies[2*j+d];tm=bank*20+2+5*d;ds=f'{src}_dep_{tm}';ar=f'{dest}_arr_{tm+8}';load=sc['slot_capacity'][ds]
                    if cp['flight']!=fs[j] or cp['origin']!=src or cp['destination']!=dest or cp['departure']!=tm or cp['arrival']!=tm+8 or cp['slot_use']!={ds:1,ar:1} or cp['compatible_aircraft']!=['a0'] or cp['swap_cost']['a0']!=sw[w,j] or cp['delay_cost']!=d*delay[w] or sc['slot_capacity'][ar]!=load:raise ValueError('Invalid calibrated flight-copy pattern')
                    cap[w,bank,d]=load
    if not np.isfinite(cap).all() or not (cap>=0).all() or not (cancel>early).all() or not (probs>0).all() or abs(sum(probs)-1)>1e-8:raise ValueError('Invalid recovery costs, slots or probabilities')
    paths=[()];
    for i in range(4):
        paths.append((i,));paths.extend((i,j) for j in range(4,8))
    used=np.zeros((21,4),dtype=np.int8);window=np.zeros((21,2,2),dtype=np.int8);ends=np.ones(21,dtype=np.int8)
    for j,route in enumerate(paths):
        for cp in route:used[j,cp//2]=1;window[j,cp//4,cp%2]=1
        ends[j]=int(len(route)!=1)
    rc=sw@used.T+delay[:,None]*window[:,:,1].sum(1);feas=np.all(window[None,:,:,:]<=cap[:,None,:,:],axis=(2,3));return dict(W=W,fs=fs,early=early,cancel=cancel,probs=probs,pen=pen,cap=cap,used=used,window=window,paths=paths,ends=ends,rc=rc,feas=feas)

def air_optimum(b):
    import numpy as np,itertools
    residual=b['cancel'].sum(1)[:,None]-b['cancel']@b['used'].T;cost=b['rc']+b['pen']*(1-b['ends'][None,:])+residual;cost[~b['feas']]=np.inf;best=np.inf;r=np.arange(b['W'])
    for bits in itertools.product((0,1),repeat=4):
        a=np.array(bits);permitted=np.flatnonzero((b['used']@a)==0);base=cost[:,permitted];ix=permitted[base.argmin(1)];val=float(b['early']@a+b['probs']@(cost[r,ix]-b['cancel']@a))
        if val<best:X=a;chosen=ix;best=val
    Y=1-X[None,:]-b['used'][chosen];return X,Y,chosen,1-b['ends'][chosen],best

def air_check(data,sol):
    import numpy as np
    b=air_arrays(data);W=b['W'];rr=np.arange(W);fs=b['fs'];raw=sol.get('decision_values',sol.get('variables'));S=sol.get('air_recovery_decisions')
    if raw is not None:
        X=np.array([raw[f'advance_cancel[{f}]'] for f in fs],float);Y=np.array([[raw[f'late_cancel[s{w},{f}]'] for f in fs] for w in range(W)],float);Z=np.array([[raw[f'route[s{w},a0,{j}]'] for j in range(21)] for w in range(W)],float);V=np.array([raw[f'base_shortage[s{w},A]'] for w in range(W)],float)
    elif S is not None:
        X=np.asarray(S['advance'],float);Y=np.asarray(S['late'],float);V=np.asarray(S['base_shortage'],float);idx=np.asarray(S['route_index']);
        if idx.shape!=(W,) or not np.issubdtype(idx.dtype,np.integer) or np.any((idx< -1)|(idx>=21)):raise ValueError('Invalid path index')
        Z=np.zeros((W,21));Z[rr[idx>=0],idx[idx>=0]]=1
    else:
        X=np.array([f in sol['advance_cancellations'] for f in fs],float);Y=np.zeros((W,4));Z=np.zeros((W,21));V=np.zeros(W)
        for w in range(W):
            sc=sol['recovery'][f's{w}'];late=sc['late_cancellations'];seq=sc['routes']['a0'];V[w]=sc['base_shortage']['A'];
            if not set(late)<=set(fs) or len(set(late))!=len(late):raise ValueError('Invalid late cancellation')
            Y[w]=[f in late for f in fs]
            for path in seq:
                ids=tuple(fs.index(cid.rsplit('_d',1)[0])*2+int(cid.rsplit('_d',1)[1]) for cid in path['copies']);z=b['paths'].index(ids);Z[w,z]+=1
    if any(v.shape!=shape or not np.isfinite(v).all() for v,shape in ((X,(4,)),(Y,(W,4)),(Z,(W,21)),(V,(W,)))):raise ValueError('Invalid recovery decisions')
    bad={};peak=0.
    def test(k,val,eq=False):
        nonlocal peak
        e=float((np.abs(val) if eq else np.asarray(val)).max(initial=0));peak=max(peak,e)
        if e>1e-5:bad[k]=e
    for key,v in [('advance',X),('late',Y),('route',Z),('shortage',V)]:
        test(key+'_integer',v-np.rint(v),True);test(key+'_lower',-v)
        if key!='shortage':test(key+'_upper',v-1)
    test('flight_coverage',Z@b['used']+X+Y-1,True);test('aircraft',Z.sum(1)-1);test('airport_windows',np.einsum('wr,rij->wij',Z,b['window'])-b['cap']);test('base',1-Z@b['ends']-V);objective=float(X@b['early']+b['probs']@((Y*b['cancel']).sum(1)+(Z*b['rc']).sum(1)+b['pen']*V));claimed=float(sol.get('objective_value',sol.get('objective')))
    if not np.isfinite(claimed):raise ValueError('Nonfinite recovery objective')
    test('objective',objective-claimed,True);return dict(passed=peak<=1e-5,method='all_connected_copy_paths_nonanticipative_flight_coverage_airport_slots_and_base_shortfalls',variables=4+26*W,constraints=14*W,objective_recomputed=objective,max_violation=peak,violations=bad)

def solve_air_banks(data,limit=3600):
    import numpy as np,os,time,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=air_arrays(data);W=b['W'];X,Y,chosen,V,lower=air_optimum(b);xx=np.arange(4,dtype=np.int32);yy=np.arange(4,4+4*W,dtype=np.int32).reshape(W,4);zz=4+4*W+np.arange(W*21,dtype=np.int32).reshape(W,21);vv=4+25*W+np.arange(W,dtype=np.int32);nv=4+26*W;i=0;rhs=[];sense=[];rows=[];cols=[];vals=[]
    def add(count,val,sg):
        nonlocal i
        r=np.arange(i,i+count,dtype=np.int32);i+=count;rhs.append(np.broadcast_to(val,(count,)).astype(float,copy=False));sense.append(np.full(count,sg));return r
    def term(row,col,val):
        a,c,v=np.broadcast_arrays(row,col,val);rows.append(a.astype(np.int32,copy=False).ravel());cols.append(c.astype(np.int32,copy=False).ravel());vals.append(v.astype(float,copy=False).ravel())
    r=add(W*4,1,b'=').reshape(W,4);term(r,xx[None,:],1);term(r,yy,1);k,j=np.nonzero(b['used']);term(r[:,j],zz[:,k],1);r=add(W,1,b'<');term(r[:,None],zz,1)
    for bank in range(2):
        for delay in range(2):
            ix=np.flatnonzero(b['window'][:,bank,delay]);
            for airport in ('departure','arrival'):
                r=add(W,b['cap'][:,bank,delay],b'<');term(r[:,None],zz[:,ix],1)
    r=add(W,1,b'>');term(r[:,None],zz[:,b['ends']>0],1);term(r,vv,1);r=add(1,0,b'=');coef=np.r_[b['early'],(b['probs'][:,None]*b['cancel']).ravel(),(b['probs'][:,None]*b['rc']).ravel(),b['probs']*b['pen']];ix=np.flatnonzero(coef);term(r,ix,coef[ix]);term(r,nv,-1);a=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(i,nv+1)).tocsc();del vals,rows,cols;rhs=np.concatenate(rhs);sense=np.concatenate(sense);lb=np.zeros(nv+1);lb[-1]=lower-1e-8;ub=np.ones(nv+1);ub[vv]=ub[-1]=gp.GRB.INFINITY;obj=np.zeros(nv+1);obj[-1]=1;vt=np.full(nv+1,b'B');vt[vv]=b'I';vt[-1]=b'C';warm=np.zeros(nv+1);warm[xx]=X;warm[yy]=Y;warm[zz[np.arange(W),chosen]]=1;warm[vv]=V;warm[-1]=lower;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=i,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(a.data,a.indices,a.indptr)) as m:
            del a,rhs,sense,lb,ub,vt;m.setAttr('Start',warm);m.Params.Presolve=0;m.Params.MIPGap=1e-8;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize()
            if not m.SolCount:raise ValueError(f'No returned recovery incumbent: {m.Status}')
            point=np.asarray(m.getAttr('X'));bound=m.ObjBound;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,nonzeros=m.NumNZs,host_memory=mem,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit,native_objective=m.ObjVal,returned_native_incumbent=True)
    if np.abs(point[:-1]-np.rint(point[:-1])).max()>1.e-6:raise ValueError('Noninteger recovery solution')
    z=np.rint(point[zz]);chosen=np.where(z.sum(1),z.argmax(1),-1);objective=float(coef@np.rint(point[:-1]));sol=dict(status='optimal' if abs(objective-lower)<1e-5 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=abs(objective-bound)/max(1.,abs(objective)),solver_metadata=md,air_recovery_decisions=dict(advance=np.rint(point[xx]).astype(int).tolist(),late=np.rint(point[yy]).astype(int).tolist(),route_index=chosen.tolist(),base_shortage=np.rint(point[vv]).astype(int).tolist(),route_indices='Depth-first order including empty path, the four first-bank copies and their four second-bank extensions each. -1 means no route.'),optimality_certificate=dict(lower_bound=lower,method='Enumerate all 16 advance cancellation sets. In each scenario compare the costs of every connected aircraft route that obeys all airport windows and avoids advance-cancelled flights, including staying at the initial base. Minimize the resulting expected recourse plus the shared early cost.'));sol['validation']=air_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
