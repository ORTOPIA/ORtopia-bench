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

"""Joint warehouse routing with two robots, one picker, and rack-specific SKUs."""
def warehouse_arcs(n):
    import numpy as np
    pairs=[(i,j) for i in [n,*range(n)] for j in [*range(n),n+1] if i!=j];ij=np.full((n+2,n+2),-1,np.int32);src,dst=np.array(pairs,dtype=np.int32).T;ij[src,dst]=np.arange(len(src),dtype=np.int32)
    return dict(src=src,dst=dst,ij=ij,fr=np.stack([np.flatnonzero(src==s) for s in range(n)]),to=np.stack([np.flatnonzero(dst==s) for s in range(n)]),first=np.flatnonzero(src==n),last=np.flatnonzero(dst==n+1))

def warehouse_data(d):
    import numpy as np
    S=d['racks'];U=d['skus'];I=d['orders'];R=d['robots'];P=d['pickers'];n=len(S);h=d['handling_time'];M=d['time_M'];N=2*n
    if len(I)!=N or len(U)!=n or len(R)!=2 or len(P)!=1 or d['max_orders']!=n or d.get('homogeneous_symmetry') or h<0 or M<=0:raise ValueError('Unsupported warehouse axes')
    W=np.array([d['sku_weight'][u] for u in U]);V=np.array([d['sku_volume'][u] for u in U]);loads=np.asarray([[d['order_demand'][i][u] for u in U] for i in I]);stock=np.asarray([[d['inventory'][s][u] for u in U] for s in S]);qty=loads[np.arange(N),np.arange(N)//2];
    if (qty<1).any() or not np.array_equal(loads.sum(1),qty) or np.any(loads<0) or not np.array_equal(stock,np.diag(qty.reshape(n,2).sum(1))):raise ValueError('Expected one SKU per order, held only on its corresponding rack')
    a=warehouse_arcs(n);aa=warehouse_arcs(2);src=a['src'];dst=a['dst'];travel=np.array([((abs(int(i)-int(j))+1) if j<n else n-int(i)) if i<n else (int(j)+1 if j<n else 0) for i,j in zip(src,dst)]);e='__end'
    for k in ('robot','picker'):
        tt=d[k+'_travel'];ini=d[k+'_initial'];res=R if k=='robot' else P
        if any(tt[S[i]][S[j] if j<n else e]!=q for i,j,q in zip(src,dst,travel) if i<n) or any(ini[r][S[j] if j<n else e]!=(j+1 if j<n else 0) for r in res for j in [*range(n),n+1]):raise ValueError('Travel times differ from the rack-line geometry')
    off=0;ix={}
    for k,shape in [('alpha',(N,2)),('beta',(2,n)),('gamma',(1,n)),('quantity',(2,n,n)),('mu',(2,n,n)),('epsilon',(2,n+2)),('theta',(1,n+2)),('rho',(2,n)),('makespan',()),('delta',(2,len(src))),('delta_order',(2,n+2)),('varepsilon',(1,len(src))),('varepsilon_order',(1,n+2)),('sigma',(n,len(aa['src']))),('sigma_order',(n,4))]:
        count=int(np.prod(shape));ix[k]=np.arange(off,off+count,dtype=np.int32).reshape(shape);off+=count
    return dict(n=n,d=d,S=S,I=I,U=U,R=R,P=P,W=W,V=V,qty=qty,stock=stock,h=h,M=M,travel=travel,A=a,local=aa,ix=ix,nv=off)

def warehouse_assignment(b,seconds):
    import numpy as np,gurobipy as gp
    n=b['n'];q=b['qty'];d=b['d'];weight=q*np.repeat(b['W'],2);vol=q*np.repeat(b['V'],2);seed=np.tile([1.,0.],n)
    rng=np.random.default_rng(174);half=n//2
    for attempt in range(10000):
        seq=rng.permutation(n);test=np.zeros((n,2));test[seq[:half]]=1
        if n%2:test[seq[half],attempt%2]=1
        test=test.ravel()
        if all(sum(u)-cap<=u@test<=cap for u,cap in [(weight,d['weight_capacity']),(vol,d['volume_capacity'])]):seed=test;break
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.start()
        with gp.Model(env=env) as model:
            x=model.addMVar(2*n,vtype='B');z=model.addMVar(n,vtype='B');model.addConstr(x.sum()==n)
            for v,cap in [(weight,d['weight_capacity']),(vol,d['volume_capacity'])]:model.addConstr(v@x<=cap);model.addConstr(v@x>=sum(v)-cap)
            model.addConstr(z>=x[::2]-x[1::2]);model.addConstr(z>=x[1::2]-x[::2]);model.addConstr(z.sum()>=n%2);x.Start=seed;z.Start=np.abs(seed[::2]-seed[1::2]);model.setObjective(z.sum());model.Params.MIPGap=0;model.Params.TimeLimit=max(0.,seconds);model.optimize()
            if not model.SolCount:raise ValueError('No feasible capacity assignment')
            split=np.rint(x.X).astype(int);bound=float(model.ObjBound);md=dict(raw_status=model.Status,variables=model.NumVars,constraints=model.NumConstrs,runtime_seconds=model.Runtime,bound=bound,incumbent=float(model.ObjVal));return split,bound,md

def warehouse_plan(b,assignment):
    import numpy as np
    ix=b['ix'];a=b['A'];aa=b['local'];n=b['n'];Q=b['qty'];h=b['h'];v=np.zeros(b['nv']);assigned=np.c_[assignment,1-assignment];v[ix['alpha']]=assigned;loads=(assigned*Q[:,None]).reshape(n,2,2).sum(1).T;vis=loads>0;ss=np.arange(n);v[ix['quantity'][:,ss,ss]]=loads;v[ix['mu'][:,ss,ss]]=vis;v[ix['beta']]=vis;v[ix['gamma']]=1
    def path(x,order,arc,stops,nodes):
        seq=[stops,*nodes,stops+1];v[x[arc['ij'][seq[:-1],seq[1:]]]]=1;v[order[seq]]=np.arange(len(seq))
    for r in range(2):path(ix['delta'][r],ix['delta_order'][r],a,n,np.flatnonzero(vis[r]))
    path(ix['varepsilon'][0],ix['varepsilon_order'][0],a,n,ss);clock=1.;robot_end=np.zeros(2)
    for s in range(n):
        active=np.flatnonzero(vis[:,s]);path(ix['sigma'][s],ix['sigma_order'][s],aa,2,active);v[ix['theta'][0,s]]=clock
        for r in active:v[ix['epsilon'][r,s]]=clock;v[ix['rho'][r,s]]=clock;clock+=h;robot_end[r]=clock+n-s
        clock+=2 if s<n-1 else 1
    v[ix['epsilon'][:,n+1]]=robot_end;v[ix['theta'][0,n+1]]=clock;v[ix['makespan']]=max(robot_end);return v

def warehouse_rows(b,v=None):
    import numpy as np
    from scipy import sparse
    n=b['n'];N=2*n;h=b['h'];M=b['M'];a=b['A'];aa=b['local'];ix=b['ix'];al,be,ga,num,mu,ep,th,rho,C,dx,do,px,po,sg,so=ix.values();ss=np.arange(n);d=b['d'];rr=[];cc=[];vv=[];rhs=[];sense=[];off=0;errors={};peak=0
    def row(label,shape,right,sgn,*pieces):
        nonlocal off,peak
        cnt=int(np.prod(shape));ids=np.arange(off,off+cnt,dtype=np.int32).reshape(shape);off+=cnt
        if v is None:rhs.append(np.broadcast_to(right,shape).ravel());sense.append(np.full(cnt,sgn,dtype='S1'))
        else:lhs=np.zeros(shape)
        for col,val,*many in pieces:
            ia,ja,va=np.broadcast_arrays(ids[...,None] if many else ids,col,val)
            if v is None:rr.append(ia.ravel());cc.append(ja.ravel());vv.append(va.astype(float,copy=False).ravel())
            else:
                term=v[ja]*va;lhs+=term.sum(-1) if many else term
        if v is not None:
            dif=lhs-right;mx=float((abs(dif) if sgn=='=' else (dif if sgn=='<' else -dif)).max(initial=0));peak=max(peak,mx)
            if mx>1e-5:errors[label]=max(errors.get(label,0),mx)
    # The unique stocked SKU at each rack forces every off-diagonal quantity and activation to zero.
    diag=num[:,ss,ss];activated=mu[:,ss,ss];row('assign',(N,),1,'=',(al,1,1));row('order_cap',(2,),n,'<',(al.T,1,1));row('weight_cap',(2,),d['weight_capacity'],'<',(diag,b['W'],1));row('volume_cap',(2,),d['volume_capacity'],'<',(diag,b['V'],1));row('sku_orders',(2,n),0,'=',(al[::2].T,b['qty'][::2]),(al[1::2].T,b['qty'][1::2]),(diag,-1));row('one_picker',(n,),1,'<',(ga[0],1));row('picker_has_robot',(n,),0,'<',(ga[0],1),(be.T,-1,1));row('inventory',(n,n),b['stock'],'<',(num.transpose(1,2,0),1,1));row('robot_has_picker',(2,n),0,'<',(be,1),(ga,-1));row('robot_has_pick',(2,n),0,'<',(be,1),(activated,-1));row('robot_arrival_activation',(2,n),0,'<',(ep[:,:n],1),(be,-M));row('robot_service_activation',(2,n),0,'<',(rho,1),(be,-M));row('activation_min',(2,n,n),0,'<',(mu,1),(num,-1));row('quantity_activation',(2,n,n),0,'<',(num,1),(mu,-b['stock']));row('quantity_visit',(2,n,n),0,'<',(num,1),(be[:,:,None],-b['stock']));row('serve_arrival',(2,n),-2*M,'>',(rho,1),(ep[:,:n],-1),(be,-M),(ga,-M));row('serve_picker',(2,n),-2*M,'>',(rho,1),(th[:,:n],-1),(be,-M),(ga,-M));row('picker_activation',(n,),0,'<',(th[0,:n],1),(ga[0],-M))
    def path(x,order,vis,arc):
        nr,st=vis.shape;src,dst=arc['src'],arc['dst'];row('origin_order',(nr,),0,'=',(order[:,st],1));row('from_start',(nr,),1,'=',(x[:,arc['first']],1,1));row('to_end',(nr,),1,'=',(x[:,arc['last']],1,1));row('outgoing',(nr,st),0,'=',(x[:,arc['fr']],1,1),(vis,-1));row('incoming',(nr,st),0,'=',(x[:,arc['to']],1,1),(vis,-1));row('order_visit',(nr,st),0,'<',(order[:,:st],1),(vis[:,None,:],-1,1));row('arc_rank',(nr,len(src)),st+1,'<',(order[:,src],1),(order[:,dst],-1),(x,st+2))
    path(dx,do,be,a);path(px,po,ga,a);path(sg,so,be.T,aa);row('completion',(2,),0,'>',(C,1),(ep[:,n+1],-1));first=a['first'];dest=a['dst'][first];travel=b['travel'][first];row('robot_initial',(2,n+1),0,'>',(ep[:,dest],1),(dx[:,first],-travel));row('picker_initial',(1,n+1),0,'>',(th[:,dest],1),(px[:,first],-travel));ar=np.flatnonzero(a['src']<n);sr=a['src'][ar];ds=a['dst'][ar];tt=b['travel'][ar];row('robot_travel',(2,len(ar)),tt-M,'>',(ep[:,ds],1),(rho[:,sr],-1),(activated[:,sr],-h),(dx[:,ar],-M));row('picker_travel',(2,len(ar)),tt-M,'>',(th[:,ds],1),(rho[:,sr],-1),(activated[:,sr],-h),(px[:,ar],-M));row('rack_sequence',(2,n),-M,'>',(rho[::-1],1),(rho,-1),(activated,-h),(sg[:,aa['ij'][[0,1],[1,0]]].T,-M))
    if v is not None:return off,peak,errors
    return sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,b['nv'])).tocsc(),np.concatenate(rhs),np.concatenate(sense)

def warehouse_encode(b,v):
    import numpy as np
    arrays={}
    for key,idx in b['ix'].items():
        a=v[idx].ravel();i=np.r_[0,np.flatnonzero(a[1:]!=a[:-1])+1];arrays[key]=dict(lengths=np.diff(np.r_[i,len(a)]).tolist(),values=a[i].tolist())
    return dict(encoding='row-major runs; route arcs indexed by origin [start, stops], destination [stops, end], excluding equal endpoints; route order variables indexed by [stops, start, end]',arrays=arrays)

def warehouse_decode(b,sol):
    import numpy as np
    ix=b['ix'];v=np.zeros(b['nv']);dv=sol.get('decision_values',sol.get('variables'));S,R,U,I,P=[b[k] for k in ('S','R','U','I','P')];st=S+['__start','__end'];rt=R+['__start','__end']
    if dv is None:
        for key,ids in ix.items():
            rec=sol['warehouse_plan']['arrays'][key];ln=np.asarray(rec['lengths']);vs=np.asarray(rec['values'],float)
            if ln.ndim!=1 or ln.shape!=vs.shape or not np.issubdtype(ln.dtype,np.integer) or (ln<=0).any() or (ln>ids.size).any() or int(ln.sum())!=ids.size:raise ValueError('Malformed runs for '+key)
            v[ids.ravel()]=np.repeat(vs,ln)
        return v
    v[ix['makespan']]=dv['makespan'];axes={'alpha':[I,R],'beta':[R,S],'gamma':[P,S],'quantity':[R,S,U],'mu':[R,S,U],'epsilon':[R,st],'theta':[P,st],'rho':[R,S],'delta_order':[R,st],'varepsilon_order':[P,st],'sigma_order':[S,rt]}
    for k,coords in axes.items():
        for inds in np.ndindex(ix[k].shape):v[ix[k][inds]]=dv[k+'['+','.join(a[i] for a,i in zip(coords,inds))+']']
    for key,ar,res,ls in [('delta',b['A'],R,st),('varepsilon',b['A'],P,st),('sigma',b['local'],S,rt)]:
        for i,r in enumerate(res):v[ix[key][i]]=[dv[f'{key}[{r},{ls[s]},{ls[j]}]'] for s,j in zip(ar['src'],ar['dst'])]
    return v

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


def warehouse_check(data,sol):
    return _check_reported_objective(sol, _audit_warehouse_check(data,sol))


def _audit_warehouse_check(data,sol):
    import numpy as np,math
    b=warehouse_data(data);n=b['n'];ix=b['ix'];v=warehouse_decode(b,sol)
    if not np.isfinite(v).all():raise ValueError('Invalid warehouse decision values')
    nr,peak,bad=warehouse_rows(b,v)
    def test(k,val):
        nonlocal peak
        mx=float(np.asarray(val).max(initial=0));peak=max(peak,mx)
        if mx>1e-5:bad[k]=mx
    test('nonnegative',-v)
    for k in ('alpha','beta','gamma','mu','delta','varepsilon','sigma','delta_order','varepsilon_order','sigma_order'):
        a=v[ix[k]];test('integrality_'+k,abs(a-np.rint(a)));test('bound_'+k,a-((3 if k=='sigma_order' else n+1) if k.endswith('_order') else 1))
    num=v[ix['quantity']];mu=v[ix['mu']];visit=v[ix['beta']];alpha=v[ix['alpha']];loads=(alpha*b['qty'][:,None]).reshape(n,2,2).sum(1).T;test('full_order_quantity',abs(loads-num.sum(1)));test('full_weight',num.sum(1)@b['W']-data['weight_capacity']);test('full_volume',num.sum(1)@b['V']-data['volume_capacity']);test('full_visit',visit-mu.sum(2));M=b['M'];dur=b['h']*mu.sum(2);A=b['A'];ar=np.flatnonzero(A['src']<n);s=A['src'][ar];j=A['dst'][ar];t=b['travel'][ar];rho=v[ix['rho']];end=v[ix['epsilon']];theta=v[ix['theta']];test('full_robot_timing',rho[:,s]+dur[:,s]+t-M*(1-v[ix['delta']][:,ar])-end[:,j]);test('full_picker_timing',rho[:,s]+dur[:,s]+t-M*(1-v[ix['varepsilon']][:,ar])-theta[:,j]);test('full_precedence',rho+dur-M*(1-v[ix['sigma']][:,b['local']['ij'][[0,1],[1,0]]].T)-rho[::-1]);return dict(passed=not bad,method='warehouse_route_order_stock_full_pick_durations_synchronization_and_capacity_equations',variables=b['nv'],constraints=nr,objective_recomputed=float(v[ix['makespan']]),max_violation=peak,violations=bad)

def solve_warehouse(data,limit=3600):
    import numpy as np,gurobipy as gp,time,os
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=warehouse_data(data);n=b['n'];ix=b['ix'];assign,bound,master=warehouse_assignment(b,min(120,max(0.,deadline-time.monotonic()-25)));warm=warehouse_plan(b,assign);lower=2*n+b['h']*(n+bound);nv=b['nv'];mat,rhs,sense=warehouse_rows(b);ub=np.full(nv,gp.GRB.INFINITY);lb=np.zeros(nv);lb[ix['makespan']]=max(0,lower-1e-8);vt=np.full(nv,b'C');obj=np.zeros(nv);obj[ix['makespan']]=1
    for k in ('alpha','beta','gamma','mu','delta','varepsilon','sigma'):vt[ix[k]]=b'B';ub[ix[k]]=1
    for k in ('delta_order','varepsilon_order','sigma_order'):vt[ix[k]]=b'I';ub[ix[k]]=3 if k=='sigma_order' else n+1
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,ub,lb,vt;m.Params.Presolve=0;m.Params.MIPGap=1e-7;m.setAttr('Start',warm);m.Params.TimeLimit=max(0,deadline-time.monotonic()-12);m.optimize()
            if not m.SolCount:raise ValueError(f'No native warehouse incumbent; raw status {m.Status}')
            x=np.asarray(m.getAttr('X'));val=float(m.ObjVal);native_bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit,assignment_master=master)
    sol=dict(status='optimal' if abs(val-lower)<1e-5 else 'feasible_not_proven_optimal',objective_value=val,best_bound=native_bound,mip_gap=abs(val-native_bound)/max(1,abs(val)),solver_metadata=md,warehouse_plan=warehouse_encode(b,x),optimality_certificate=dict(lower_bound=lower,split_rack_lower_bound=bound,method='The shared picker must service every rack. Visiting all racks plus the final robot trip requires at least 2n travel time. The assignment master bounds the number of racks at which both robots must pick. A monotone picker route and its corresponding robot subsequences attain this sum when the bound is tight.'));sol['validation']=warehouse_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
