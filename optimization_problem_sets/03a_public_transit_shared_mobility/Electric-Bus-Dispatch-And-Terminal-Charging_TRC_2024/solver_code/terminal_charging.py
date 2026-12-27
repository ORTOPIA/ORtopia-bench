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

"""Two-route electric-bus headways and a shared terminal charger."""
def terminal_data(d):
    import numpy as np
    S=d['sets'];p=d['parameters'];B=S['B'];K=S['K'];Q=S['Q'];Y=S['YI'];n=len(B);H=len(Q);ny=len(Y);v=p['v'];sk=np.array([p['S_k'][k] for k in K]);a=np.array([p['a_k'][k] for k in K]);
    if len(K)!=2 or Q!=list(range(1,H+1)) or p['N']!=Q or len(S['Psi'])!=1 or sum(sk)!=n or min(sk)<=0 or max(sk)>H or (a!=0).any() or ny<1:raise ValueError('Unsupported route/slot axes')
    ix={};off=0
    for key,shape in [('I',(n,H,2)),('kappa',(H,2)),('N',(H,2)),('nu',(n,ny)),('Gs',(2,)),('Gd',(2,)),('Gb',()),('phi',(n,)),('Nk',(2,)),('Pk',(2,)),('gammaH',(H,2)),('gammaB',(n,)),('used_bus',(n,)),('used_slot',(H,2)),('total_cost',())]:
        sz=int(np.prod(shape));ix[key]=np.arange(off,off+sz,dtype=np.int32).reshape(shape);off+=sz
    return dict(d=d,p=p,B=B,K=K,Q=Q,Y=Y,sk=sk.astype(int),a=a,N=n,H=H,ny=ny,v=v,M=p['M'],power=p['W'],lam=np.array([p['lambda_b'][c] for c in B]),beta=np.array([p['beta_b'][c] for c in B]),cs=np.array([p['zeta']*(1+p['tau'])*p['mu_s'][c] for c in K]),cd=np.array([p['zeta']*p['mu_d'][c] for c in K]),gamma=np.arange(ny)*v/ny,end=np.arange(1,ny+1)*v/ny,pen=p['penalty_coefficients'],ix=ix,nv=off,sourcevars=off-n-2*H-1)

def terminal_start(b):
    import numpy as np
    n,H,ny,v=b['N'],b['H'],b['ny'],b['v'];ix=b['ix'];sk=b['sk'];lam=b['lam'];beta=b['beta'];rate=v*b['power']/ny;p=b['pen'];out=np.zeros(b['nv']);hours=np.arange(1,H+1)[:,None];used=hours<=sk[None];gH=np.where(used,v*(hours-.5)/sk,v);slots=list(zip(*np.where(used)));slots.sort(key=lambda s:gH[s]);last=gH[slots[-1]];mask=(b['gamma']>=lam.min()+1-1e-12)&(b['end']<=last-1+1e-12);charge=rate*mask.sum();sort=np.argsort(lam,kind='stable');candidate=None
    for bus in sort:
        if beta[bus]+charge>100+1e-9 or np.any(b['gamma'][mask]<lam[bus]+1-1e-12):continue
        seq=[*(i for i in sort if i!=bus),bus]
        if all(lam[i]<=gH[s]+1e-10 and beta[i]+(charge if i==bus else 0)>=b['cs'][s[1]]-1e-10 for i,s in zip(seq,slots)):
            candidate=(bus,seq);break
    # Any nonzero integer service/deadhead deviation costs at least min(Cs,Cd), and total charging is bounded by the whole horizon and the number of piles. In a no-deviation solution there are no idle buses, so the latest used headway is an upper bound on all departures.
    lower=min(-p['rho1']*charge,min(p['Cs'],p['Cd'])-p['rho1']*v*b['power']);out[ix['total_cost']]=0
    if candidate is None:
        out[ix['Gs']]=sk;out[ix['gammaH']]=out[ix['gammaB']]=v;out[ix['total_cost']]=p['Cs']*sk.sum();return out,lower,False
    bus,seq=candidate;out[ix['N'][sk-1,np.arange(2)]]=1;out[ix['Nk']]=sk;out[ix['Pk']]=v/sk;out[ix['kappa']]=used;out[ix['gammaH']]=gH;out[ix['used_bus']]=1;out[ix['used_slot']]=used;out[ix['nu'][bus,mask]]=1;out[ix['phi'][bus]]=charge
    for i,(h,k) in zip(seq,slots):out[ix['I'][i,h,k]]=1;out[ix['gammaB'][i]]=gH[h,k]
    out[ix['total_cost']]=-p['rho1']*charge;return out,lower,abs(out[ix['total_cost']]-lower)<1e-8

def terminal_matrix(b):
    import numpy as np
    from scipy import sparse
    ix=b['ix'];I,kp,F,nu,gs,gd,gb,phi,nk,pk,gH,gB,ub,us,total=ix.values();n,H,ny,M,v=b['N'],b['H'],b['ny'],b['M'],b['v'];h=np.arange(1,H+1)[:,None];lam=b['lam'];beta=b['beta'];p=b['pen'];rr=[];cc=[];vv=[];rhs=[];sense=[];off=0
    def row(shape,right,sg,*parts):
        nonlocal off
        size=int(np.prod(shape));ids=np.arange(off,off+size,dtype=np.int32).reshape(shape);off+=size;rhs.append(np.broadcast_to(right,shape).ravel());sense.append(np.full(size,sg,dtype='S1'))
        for c,val,*many in parts:
            a,c,val=np.broadcast_arrays(ids[...,None] if many else ids,c,val);rr.append(a.ravel());cc.append(c.ravel());vv.append(val.astype(float,copy=False).ravel())
    K=(2,);G=(H,2);A=(n,H,2);B=(n,);Y=(n,ny);row(B,0,'=',(ub,1),(I.reshape(n,-1),-1,1));row(G,0,'=',(us,1),(I.transpose(1,2,0),-1,1));row(K,b['sk'],'>',(gs,1),(kp.T,1,1));row(K,-b['sk'],'>',(gs,1),(kp.T,-1,1));row(K,b['a'],'>',(gd,1),(nk,1),(kp.T,-1,1));row(K,-b['a'],'>',(gd,1),(nk,-1),(kp.T,1,1));row(A,100-beta[:,None,None]-M,'>',(gb,1),(phi[:,None,None],1),(I,-M),(kp,2*M));row(B,1,'<',(ub,1));row(G,1,'<',(us,1));row((H-1,2),0,'<',(us[1:],1),(us[:-1],-1));row(K,0,'=',(nk,1),(F.T,-h.ravel(),1));row(K,0,'=',(nk,1),(us.T,-1,1));row(K,1,'<',(F.T,1,1));row(K,0,'=',(pk,1),(F.T,-v/h.ravel(),1));row(G,v,'>',(gH,1),(us,v+M));row(G,M,'<',(gH,1),(pk,-(h-.5)),(us,M));row(G,-M,'>',(gH,1),(pk,-(h-.5)),(us,-M));row(G,v,'<',(gH,1),(us,v-M));row(A,-M,'>',(gB[:,None,None],1),(gH,-1),(I,-M));row(A,M,'<',(gB[:,None,None],1),(gH,-1),(I,M));row(A,lam[:,None,None]-M,'>',(gH,1),(I,-M));row(A,beta[:,None,None]+M-b['cd'],'<',(kp,b['cs']-b['cd']),(I,M),(phi[:,None,None],-1));row(K,0,'<',(kp.T,1,1),(nk,-1));row(G,h-M,'>',(nk,1),(kp,-M));row(B,100-beta,'<',(phi,1));row(B,v,'>',(gB,1),(ub,v+M));row(B,v,'<',(gB,1),(ub,v-M));row((ny,),1,'<',(nu.T,1,1));row(Y,b['gamma']-lam[:,None]+M,'<',(nu,1+M));row(Y,b['end']-M,'>',(gB[:,None],1),(nu,-(1+M)));row(B,0,'<',(phi,1),(nu,-v*b['power']/ny,1));row((1,),0,'=',(total,1),(gs,-p['Cs'],1),(gd,-p['Cd'],1),(gb,-p['rho2']),(phi,p['rho1'],1));return sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,b['nv'])).tocsc(),np.concatenate(rhs),np.concatenate(sense)

def terminal_pack(b,v):
    import numpy as np
    out={}
    for k,ids in list(b['ix'].items())[:-3]:
        a=v[ids].ravel();i=np.r_[0,np.flatnonzero(a[1:]!=a[:-1])+1];out[k]=dict(lengths=np.diff(np.r_[i,len(a)]).tolist(),values=a[i].tolist())
    return dict(encoding='row-major value runs over the supplied bus, headway, route and charging-slot sets',arrays=out)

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


def terminal_check(data,cand):
    return _check_reported_objective(cand, _audit_terminal_check(data,cand))


def _audit_terminal_check(data,cand):
    import numpy as np,math
    b=terminal_data(data);ix=b['ix'];v=np.zeros(b['nv']);dv=cand.get('decision_values',cand.get('variables'));B,K,H,Y=(b[k] for k in ('B','K','Q','Y'));axes={'I':[B,H,K],'kappa':[H,K],'N':[H,K],'nu':[B,Y],'Gs':[K],'Gd':[K],'Gb':[],'phi':[B],'Nk':[K],'Pk':[K],'gammaH':[H,K],'gammaB':[B]}
    for k,coords in axes.items():
        idx=ix[k]
        if dv is None:
            rec=cand['terminal_policy']['arrays'][k];ln=np.asarray(rec['lengths']);vs=np.asarray(rec['values'],float)
            if ln.ndim!=1 or ln.shape!=vs.shape or not np.issubdtype(ln.dtype,np.integer) or (ln<=0).any() or (ln>idx.size).any() or int(ln.sum())!=idx.size:raise ValueError('Invalid compressed terminal array '+k)
            v[idx.ravel()]=np.repeat(vs,ln)
        else:
            for pos in np.ndindex(idx.shape):v[idx[pos]]=dv[k+'['+','.join(str(a[i]) for a,i in zip(coords,pos))+']' if coords else k]
    if not np.isfinite(v).all():raise ValueError('Nonfinite terminal policy')
    I,kp,F,nu,gs,gd,gb,phi,nk,pk,gH,gB=[v[idx] for idx in list(ix.values())[:-3]];sk=b['sk'];M=b['M'];vol=b['v'];p=b['pen'];beta=b['beta'];lam=b['lam'];n=b['N'];h=np.arange(1,b['H']+1)[:,None];A=I.sum((0,1));S=kp.sum(0);used=I.sum(0);bus=I.sum((1,2));peak=0.;bad={}
    def test(k,raw):
        nonlocal peak
        mx=float(np.asarray(raw).max(initial=0));peak=max(peak,mx)
        if mx>1e-5:bad[k]=mx
    test('variable_lower_bounds',-v[:b['sourcevars']]);test('charge_domain',phi-100)
    for k in ('I','kappa','N','nu'):
        a=v[ix[k]];test('integrality_'+k,abs(a-np.rint(a)));test('binary_upper_'+k,a-1)
    test('service_deviation',abs(sk-S)-gs);test('deadhead_deviation',abs(b['a']-A+S)-gd);test('SOC_penalty',100-phi[:,None,None]-beta[:,None,None]-M*(1-I+2*kp)-gb);test('one_assignment',bus-1);test('slot_capacity',used-1);test('prefix',used[1:]-used[:-1]);test('formation_count',abs(A-(h*F).sum(0)));test('Nk',abs(nk-A));test('one_formation',F.sum(0)-1);test('headway',abs(pk-(vol*F/h).sum(0)));test('slot_lower_1',vol*(1-used)-M*used-gH);test('slot_upper_1',gH-pk*(h-.5)-M*(1-used));test('slot_lower_2',pk*(h-.5)-M*(1-used)-gH);test('slot_upper_2',gH-vol*(1-used)-M*used);test('bus_slot_time',abs(gB[:,None,None]-gH)-M*(1-I));test('bus_arrival',lam[:,None,None]-M*(1-I)-gH);test('service_energy',b['cs']*kp+b['cd']*(1-kp)-M*(1-I)-beta[:,None,None]-phi[:,None,None]);test('kappa_count',S-A);test('kappa_rank',-M*(1-kp)+h-A);test('charged_SOC',beta+phi-100);test('idle_lower',vol*(1-bus)-M*bus-gB);test('idle_upper',gB-vol*(1-bus)-M*bus);test('pile_limit',nu.sum(0)-1);test('charging_open',nu-M*(1-nu)-b['gamma']+lam[:,None]);test('charging_close',nu-M*(1-nu)+b['end']-gB[:,None]);test('charge_amount',phi-vol*b['power']/b['ny']*nu.sum(1));value=float(p['Cs']*gs.sum()+p['Cd']*gd.sum()-p['rho1']*phi.sum()+p['rho2']*gb);H=b['H'];ny=b['ny'];rows=8+2*n*H+n+2*H+2*(H-1)+8+8*H+8*n*H+2+2*H+n+2*n+ny+2*n*ny+n;return dict(passed=not bad,method='original_service_deadhead_headway_bus_arrival_SOC_pile_capacity_and_charging_windows',variables=b['sourcevars'],constraints=rows,max_violation=peak,violations=bad,objective_recomputed=value)

def solve_terminal(d,limit=3600):
    import numpy as np,gurobipy as gp,time,os
    start=time.monotonic();end=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=terminal_data(d);nv=b['nv'];ix=b['ix'];warm,lower,attained=terminal_start(b);mat,rhs,sense=terminal_matrix(b);ub=np.full(nv,gp.GRB.INFINITY);lb=np.zeros(nv);lb[-1]=lower;vt=np.full(nv,b'C');ub[ix['phi']]=100
    for k in ('I','kappa','nu','N'):vt[ix[k]]=b'B';ub[ix[k]]=1
    c=np.zeros(nv);c[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,ub,lb,vt
            if attained:m.Params.Presolve=0
            m.setAttr('Start',warm);m.Params.MIPGap=1e-7;m.Params.TimeLimit=max(0.,end-time.monotonic()-18);m.optimize()
            if not m.SolCount:raise ValueError(f'No native terminal dispatch incumbent; status {m.Status}')
            x=np.asarray(m.getAttr('X'));value=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit)
    sol=dict(status='optimal' if abs(value-lower)<1e-6 or md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=value,best_bound=bound,mip_gap=abs(value-bound)/max(1,abs(value)),solver_metadata=md,terminal_policy=terminal_pack(b,x),optimality_certificate=dict(lower_bound=lower,attained=bool(abs(value-lower)<1e-6),method='Fleet service and deadhead counts are integer. Compare the minimum penalty for deviating with the most charging possible. For zero deviation, only charging slots between the earliest arrival and latest formed departure can earn charging credit.'));sol['validation']=terminal_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
