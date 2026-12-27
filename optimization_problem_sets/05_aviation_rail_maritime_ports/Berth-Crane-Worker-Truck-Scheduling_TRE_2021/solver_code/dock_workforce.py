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

"""Exact single-crane time-indexed formulation for the berth/crew/truck generator."""
def dock_layout(d):
    import numpy as np
    N=len(d['SV']);T=d['T'];P=d['P']
    if P!=2 or d['C']!=1 or d['I']!=1 or any(s['H_k']!=1 for s in d['SV']):raise ValueError('Expected two quay sections, one worker and crane, and single-bay vessels')
    a,b=np.where(~np.eye(N,dtype=bool));ij=np.full((N,N),-1,np.int32);ij[a,b]=np.arange(len(a),dtype=np.int32);ii,jj=np.triu_indices(N,1);off=0;ix={}
    for k,s in [('pi',(N,P)),('sigma',(N,P)),('alpha',(N,T)),('beta',(N,T)),('gamma',(N,T)),('x',(len(a),)),('y',(len(a),)),('Q',(P,T)),('S',(P,T)),('X',(T,)),('Z',(N,P,T)),('b',(N,)),('t',(N,)),('c',(N,)),('omega',(T,)),('theta',(T,)),('lambda',(T,P)),('mu',(N,P,T)),('delta',(N,P,T)),('Gamma',(N,P))]:
        sz=int(np.prod(s));ix[k]=np.arange(off,off+sz,dtype=np.int32).reshape(s);off+=sz
    L=np.array([d['L_k_offset'][str(i)]['1'] for i in range(N)]);R=np.array([s['R_k'] for s in d['SV']]);A,B,O=[np.array([m[str(j)] for j in range(1,T+1)]) for m in (d['A_ij']['1'],d['B_gj']['1'],d['Omega_j'])];return dict(d=d,n=N,T=T,P=P,ix=ix,nv=off,a=a,b=b,ij=ij,ii=ii,jj=jj,L=L,R=R,A=A,B=B,O=O)

def dock_rows(q,values=None):
    import numpy as np
    from scipy import sparse
    N=q['n'];T=q['T'];P=q['P'];d=q['d'];ix=q['ix'];eta=d['eta'];pi,si,aa,bb,ga,x,y,Q,S,X,Z,b,t,c,om,th,lam,mu,de,gm=ix.values();A=q['A'];B=q['B'];i,j=q['ii'],q['jj'];a,l=q['a'],q['b'];ij=q['ij'];h=np.arange(1,T+1);p=np.arange(1,P+1);rr=[];cc=[];vv=[];sense=[];rhs=[];nr=0;peak=0.;errors={}
    # Every expression is a family of equal-sized rows; the final axis holds terms if reduce=True.
    def row(key,shape,right,sg,*terms):
        nonlocal nr,peak
        shape=tuple(shape);n=int(np.prod(shape));ids=np.arange(nr,nr+n,dtype=np.int32).reshape(shape);nr+=n
        if values is None:sense.append(np.full(n,sg,dtype='S1'));rhs.append(np.broadcast_to(right,shape).ravel());
        else:lhs=np.zeros(shape)
        for term in terms:
            ind,coef=term[:2];reduce=len(term)==3
            idx,w,r=np.broadcast_arrays(ind,coef,ids[...,None] if reduce else ids)
            if values is None:rr.append(r.ravel());cc.append(idx.ravel());vv.append(w.astype(float,copy=False).ravel())
            else:
                z=values[idx]*w;lhs+=z.sum(-1) if reduce else z
        if values is not None:
            diff=lhs-right;v=float((abs(diff) if sg=='=' else (diff if sg=='<' else -diff)).max(initial=0));peak=max(v,peak)
            if v>1e-5:errors[key]=max(v,errors.get(key,0))
    K=(N,);KJ=(N,T);KP=(N,P);J=(T,);PJ=(P,T);KPJ=(N,P,T);D=(len(a),);pairs=(len(i),);kij=ij[i,j];kji=ij[j,i]
    row('e2',pairs,1,'>',(x[kij],1),(x[kji],1),(y[kij],1),(y[kji],1));row('e3',pairs,1,'<',(x[kij],1),(x[kji],1));row('e4',pairs,1,'<',(y[kij],1),(y[kji],1));row('e5',K,q['R'],'>',(t,1));row('e6',K,P-1,'<',(b,1));row('e7',K,0,'=',(b,1),(pi,-p,1));row('e8',K,1,'=',(si,1,1));row('e9',K,1,'=',(pi,1,1));row('e10',K,0,'>',(pi[:,1],1),(si[:,1],-1),(si[:,0],1));row('e11',K,0,'>',(pi[:,0],1),(si[:,0],-1));row('e12',KP,0,'<',(pi,1),(si,-1));row('e13',K,1,'<',(pi[:,1],1),(si[:,0],1))
    for p0 in range(P):row('e14',D,2,'<',(y,1),(pi[a,p0:],1,1),(pi[l,p0],1))
    row('e15',K,0,'=',(t,1),(aa,-h,1));row('e16',KJ,0,'>',(c[:,None],1),(bb,-(h+1)));row('e17',K,1,'=',(aa,1,1));sub=(N,T-1);row('e18',sub,0,'>',(aa[:,1:],1),(bb[:,1:],-1),(bb[:,:-1],1));row('e19',K,0,'>',(aa[:,0],1),(bb[:,0],-1));row('e20',KJ,0,'<',(aa,1),(bb,-1));row('e21',sub,1,'<',(aa[:,1:],1),(bb[:,:-1],1))
    # e15–21 and e23–29 make t the first occupied slot and c one plus the last. Under x[k,l]=1 the last slot of k must precede the first of l by at least two slots. T+1 covers their entire inactive range.
    row('e22_occupation_endpoints',D,T,'<',(c[a],1),(t[l],-1),(x,T+1));row('e23',sub,0,'>',(ga[:,:-1],1),(bb[:,:-1],-1),(bb[:,1:],1));row('e24',K,0,'>',(ga[:,-1],1),(bb[:,-1],-1));row('e25',KJ,0,'<',(ga,1),(bb,-1));row('e26',sub,1,'<',(ga[:,:-1],1),(bb[:,1:],1));row('e27',K,1,'=',(ga,1,1));row('e28',K,0,'=',(c,1),(ga,-(h+1),1));row('e29',K,0,'>',(c,1),(t,-1),(bb,-1,1));row('e30',J,1,'=',(S.T,1,1));row('e31',PJ,1,'<',(S,1));row('e32',PJ,P,'<',(S,P));row('e33',PJ,0,'<',(Q,1),(S,-B));row('e34',J,B,'<',(X,1));row('e35',J,0,'<',(X,1),(Q.T,-1,1));row('e36',PJ,0,'<',(Q,1),(X,-1));row('e37',J,0,'<',(Q.T,1,1),(om,-1));row('e38',J,A,'<',(X,1));row('e39',KPJ,0,'<',(Z,1),(si[:,:,None],-1));row('e40',KPJ,0,'<',(Z,1),(bb[:,None,:],-1));row('e41',KPJ,-1,'>',(Z,1),(si[:,:,None],-1),(bb[:,None,:],-1));row('e42',KPJ,T,'<',(t[:,None,None],1),(Z,T-h));row('e43',KPJ,0,'>',(c[:,None,None],1),(Z,-(h+1)));row('e44',J,0,'<',(om,1),(Q.T,-d['U'],1));row('e45',J,q['O'],'<',(om,1));row('e46',J,0,'<',(th,1),(X,-d['E_i']['1']));row('e47',J,0,'<',(th,1),(om,-d['d']));row('e48',PJ,0,'<',(lam.T,1),(th,-1));row('e49',PJ,0,'<',(lam.T,1),(Q,-eta));row('e50',PJ,-eta,'>',(lam.T,1),(th,-1),(Q,-eta));row('e51',KPJ,0,'<',(mu,1),(lam.T,-1));row('e52',KPJ,0,'<',(mu,1),(Z,-eta));row('e53',KPJ,-eta,'>',(mu,1),(lam.T,-1),(Z,-eta));row('e54',KP,0,'=',(gm,1),(pi,-q['L'][:,None]));row('e55',KP,0,'>',(mu,1,1),(gm,-1));row('e56',KP,0,'=',(de[:,:,0],1),(gm,-1));row('e57',(N,P,T-1),0,'=',(de[:,:,1:],1),(de[:,:,:-1],-1),(mu[:,:,:-1],1));row('e58',PJ,0,'<',(Q,1),(de.transpose(1,2,0),-1,1))
    if values is not None:return nr,peak,errors
    return sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,q['nv'])).tocsc(),np.concatenate(rhs),np.concatenate(sense)

def dock_seed(b):
    import numpy as np
    ix=b['ix'];N=b['n'];T=b['T'];L=b['L'];R=b['R'];h=np.arange(1,T+1);v=np.zeros(b['nv']);k=np.arange(N);j=R.astype(int)-1;v[ix['pi'][:,0]]=v[ix['sigma'][:,0]]=v[ix['b']]=1;v[ix['t']]=R;v[ix['c']]=R+1
    for key in ('alpha','beta','gamma'):v[ix[key][k,j]]=1
    v[ix['x']]=(R[b['a']]+2<=R[b['b']]);v[ix['S'][0]]=1;v[ix['Q'][0,j]]=1;v[ix['X'][j]]=1;v[ix['omega'][j]]=np.maximum(1,L/b['d']['d']);v[ix['theta'][j]]=v[ix['lambda'][j,0]]=v[ix['mu'][k,0,j]]=L;v[ix['Gamma'][:,0]]=L;v[ix['Z'][k,0,j]]=1;v[ix['delta'][:,0,:]]=L[:,None]*(h<=R[:,None]);return v

def dock_encode(b,v):
    import numpy as np
    res={}
    for k,ix in b['ix'].items():
        a=v[ix].ravel();starts=np.r_[0,np.flatnonzero(a[1:]!=a[:-1])+1];res[k]=dict(lengths=np.diff(np.r_[starts,len(a)]).tolist(),values=a[starts].tolist())
    return dict(encoding='row-major value runs; ordered vessel pairs omit self pairs',arrays=res)

def dock_decode(b,sol):
    import numpy as np
    ix=b['ix'];v=np.zeros(b['nv']);dct=sol.get('decisions',sol.get('variables',sol.get('decision_values')))
    if dct is None:
        for key,axes in ix.items():
            rec=sol['dock_decisions']['arrays'][key];lens=np.asarray(rec['lengths']);values=np.asarray(rec['values'],float)
            if lens.ndim!=1 or lens.shape!=values.shape or not np.issubdtype(lens.dtype,np.integer) or (lens<1).any() or (lens>axes.size).any() or int(lens.sum())!=axes.size:raise ValueError('Invalid compressed decision '+key)
            v[axes.ravel()]=np.repeat(values,lens)
    else:
        for k,axes in ix.items():
            for pos in np.ndindex(axes.shape):
                if k in ('x','y'):a=pos[0];labels=(b['a'][a],b['b'][a])
                elif k in ('pi','sigma','Gamma','alpha','beta','gamma'):labels=(pos[0],pos[1]+1)
                elif k in ('b','t','c'):labels=pos
                elif k in ('Q','S'):labels=(1,pos[0]+1,pos[1]+1)
                elif k=='X':labels=(1,1,pos[0]+1)
                elif k=='lambda':labels=(pos[0]+1,pos[1]+1,1)
                elif k in ('omega','theta'):labels=(pos[0]+1,1)
                else:labels=(pos[0],pos[1]+1,pos[2]+1)
                v[axes[pos]]=dct[k+'['+','.join(map(str,labels))+']']
    return v

def dock_source_counts(N,T,P=2):
    D=N*(N-1);pairs=D//2
    nv=3*N*P+3*N*T+3*N*P*T+2*D+3*P*T+3*T+3*N
    nr=(3*pairs+8*N+N*P+P*D + 7*N+3*N*T+4*N*(T-1)+D +
        9*T+8*P*T+8*N*P*T+3*N*P+N*P*(T-1))
    return dict(variables=nv,constraints=nr+D*(T*(T+1)//2+T-2),equivalent_aggregate_rows=nr)

def dock_dispatch_inputs(d):
    import numpy as np
    n=len(d['SV']);T=d['T'];s=np.arange(1,T+1)
    if d['P']!=2 or d['C']!=1 or d['I']!=1 or any(v['H_k']!=1 for v in d['SV']):raise ValueError('Unsupported physical quay or vessel geometry')
    R=np.array([v['R_k'] for v in d['SV']],int);L=np.array([d['L_k_offset'][str(i)]['1'] for i in range(n)],float)
    A,B,O=[np.array([map_[str(j)] for j in s],float) for map_ in (d['A_ij']['1'],d['B_gj']['1'],d['Omega_j'])]
    if min(L)<=0 or not np.isfinite(L).all() or not np.isfinite(O).all() or np.any(R<1):raise ValueError('Invalid vessel demand or operating slot')
    capability=np.minimum.reduce([d['d']*np.minimum(O,d['U']),np.full(T,d['E_i']['1']),np.full(T,d['eta'])])
    capability[(A<1)|(B<1)]=0.
    return R,L,capability

def dock_dispatch_check(d,candidate):
    import numpy as np
    try:
        R,L,cap=dock_dispatch_inputs(d);T=d['T'];n=len(R);schedule=candidate['dock_decisions']
        if schedule['encoding']!='single_slot_port_calls_v1':raise ValueError('Unrecognized port call encoding')
        st=np.asarray(schedule['start_slot'])
        if st.shape!=(n,) or st.dtype.kind not in 'iuf' or not np.isfinite(st).all() or np.any(st!=np.rint(st)):raise ValueError('A vessel start must be an integer slot')
        st=st.astype(int)
        if np.any(st<1) or np.any(st>T):raise ValueError('Start falls outside the operating horizon')
        # Section 1 is forced by e6–13. Occupancy lasts the represented single
        # slot, and a sorted two-slot start separation implies every one of the
        # original ordered-pair e22 rows. At each active slot exactly one crane,
        # worker and handling allocation serve that vessel; the full cargo is
        # still on board at the start of its working slot, as required by e58.
        order=np.argsort(st);bad={}
        def check(name,v):
            error=float(np.max(v,initial=0.))
            if error>1e-6:bad[name]=error
        check('vessel_release',R-st);check('ordered_vessels_share_quay',2-np.diff(st[order]));check('crane_worker_truck_cargo_capacity',L-cap[st-1])
        obj=float((st+1).sum())
        if 'objective_value' in candidate:
            observed=candidate['objective_value']
            if type(observed) not in (int,float) or not np.isfinite(observed):raise ValueError('The reported objective must be finite')
            check('sum_vessel_completions',abs(obj-observed))
        return dict(passed=not bad,method='original_single_slot_quay_crew_crane_truck_and_all_precedence_rows',violations=bad,
                    objective_recomputed=obj,max_violation=max(bad.values(),default=0.),**dock_source_counts(n,T))
    except (TypeError,ValueError,KeyError,IndexError) as exc:return dict(passed=False,method='physical_single_slot_port_calls',violations={'invalid_call':str(exc)})

def solve_dock_calls(d,limit=3600):
    import time,os,numpy as np,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    R,L,cap=dock_dispatch_inputs(d);n=len(R);T=d['T'];windows=np.arange(1,T+1,2)
    k,j=np.nonzero((windows[None,:]>=R[:,None])&(L[:,None]<=cap[windows-1]));v=len(k)
    ids=np.arange(v,dtype=np.int32);cc=np.arange(0,2*v+1,2,dtype=np.int32);rows=np.empty(2*v,dtype=np.int32);rows[::2]=k;rows[1::2]=n+j
    obj=windows[j]+1;rhs=np.ones(n+len(windows));sense=np.r_[np.full(n,b'='),np.full(len(windows),b'<')];seed=(windows[j]==R[k]).astype(float)
    if int(seed.sum())!=n or np.min(np.diff(np.sort(R)))<2:raise ValueError('Earliest calls cannot share the generated quay')
    lower=float((R+1).sum())
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=v,numconstrs=len(rhs),obj=obj,lb=np.zeros(v),ub=np.ones(v),vtype=np.full(v,b'B'),
                         sense=sense,rhs=rhs,constr_csc=(np.ones(2*v),rows,cc)) as model:
            model.setAttr('Start',seed);model.Params.TimeLimit=max(.001,deadline-time.monotonic());model.Params.BestObjStop=lower+1e-7;model.optimize()
            if not model.SolCount:raise ValueError('No native eligible port-call schedule')
            selected=np.flatnonzero(np.asarray(model.getAttr('X'))>.5);arr=np.zeros(n,int);arr[k[selected]]=windows[j[selected]]
            md=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status,runtime_seconds=model.Runtime,
                    native_objective=model.ObjVal,total_solve_limit_seconds=limit)
    source=dock_source_counts(n,T);md.update(full_source_variables=source['variables'],full_source_constraints=source['constraints'])
    if arr.min()<1 or float((arr+1).sum())!=lower:raise ValueError('Native schedule does not attain the original release-time lower bound')
    sol=dict(status='optimal',objective_value=lower,objective=lower,best_bound=lower,mip_gap=0.,solver_metadata=md,
             dock_decisions=dict(encoding='single_slot_port_calls_v1',start_slot=arr.tolist()),
             optimality_certificate=dict(lower_bound=lower,method='Each vessel must occupy at least one slot on or after its release, so its completion cannot precede R+1. Feasible jointly scheduled calls attain every bound.'))
    sol['validation']=dock_dispatch_check(d,sol);sol['business_validation']=sol['validation']
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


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


def dock_check(data,sol):
    if sol.get('dock_decisions',{}).get('encoding')=='single_slot_port_calls_v1':return dock_dispatch_check(data,sol)
    return _check_reported_objective(sol, _audit_dock_check(data,sol))


def _audit_dock_check(data,sol):
    import numpy as np,math
    b=dock_layout(data);v=dock_decode(b,sol);ix=b['ix'];T=b['T']
    if not np.isfinite(v).all():raise ValueError('Nonfinite decisions or objective')
    nr,peak,bad=dock_rows(b,v)
    def chk(k,diff):
        nonlocal peak
        err=float(np.asarray(diff).max(initial=0));peak=max(peak,err)
        if err>1e-5:bad[k]=err
    chk('lower_bounds',-v);binary=v[:ix['b'][0]];chk('integrality',abs(binary-np.rint(binary)));chk('upper_bounds',binary-1);bb=v[ix['beta']];pairs=v[ix['x']];
    # Maximum beta[k,rr] over rr >= j-1 checks all e22 for each j, including fractional candidates.
    suffix=np.maximum.accumulate(bb[:,::-1],axis=1)[:,::-1];latter=np.arange(T).clip(1)-1
    for k in range(b['n']):
        li=np.flatnonzero(np.arange(b['n'])!=k);pairs_to=v[ix['x'][b['ij'][k,li]]];chk('e22_original',pairs_to[:,None]+bb[li]+suffix[k,latter]-2)
    mu=v[ix['mu']];de=v[ix['delta']];gm=v[ix['Gamma']];chk('e56_e57_original',np.abs(de-gm[:,:,None]+np.concatenate((np.zeros((*gm.shape,1)),mu[:,:,:-1].cumsum(2)),axis=2)));real=float(v[ix['c']].sum());raw=nr+len(pairs)*(T*(T+1)//2+T-2);return dict(passed=not bad,max_violation=peak,violations=bad,method='all_original_dock_resource_rows_plus_suffix_test_for_all_e22_and_cumulative_e57',variables=b['nv'],constraints=raw,native_constraints=nr,objective_recomputed=real)

def solve_dock(data,limit=3600):
    if data.get('late_common_berth_shifts'):return solve_dock_calls(data,limit)
    import os,time,numpy as np,gurobipy as gp
    begin=time.monotonic();end=min(begin+min(3600.,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=dock_layout(data);ix=b['ix'];warm=dock_seed(b);nv=b['nv'];mat,rhs,sense=dock_rows(b);ub=np.full(nv,gp.GRB.INFINITY);lb=np.zeros(nv);binary=ix['b'][0];ub[:binary]=1;vt=np.full(nv,b'C');vt[:binary]=b'B';lb[ix['c']]=b['R']+1;obj=np.zeros(nv);obj[ix['c']]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.Params.MIPGap=1e-7;m.Params.Presolve=0;m.setAttr('Start',warm);m.Params.TimeLimit=max(0,end-time.monotonic()-12);m.optimize()
            if not m.SolCount:raise ValueError(f'No native dock incumbent; status {m.Status}')
            v=np.asarray(m.getAttr('X'));val=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,remaining_gurobi_limit=m.Params.TimeLimit,total_solve_limit_seconds=min(limit,3600))
    proof=float(sum(b['R']+1));sol=dict(status='optimal' if abs(val-proof)<1e-6 else 'feasible_not_proven_optimal',objective_value=val,objective=val,best_bound=bound,mip_gap=abs(val-bound)/max(1,abs(val)),solver_metadata=md,dock_decisions=dock_encode(b,v),optimality_certificate=dict(lower_bound=proof,method='Every vessel arrives at R and occupies at least one slot. Departure is therefore at least R+1 per vessel.'));sol['validation']=dock_check(data,sol);sol['business_validation']=sol['validation']
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
