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

"""Two-ship berth, crane, and yard model with a shared first-stage schedule."""
def port_slots(b,arr,base=False):
    import numpy as np
    out=[];H=b['H'];ships=b['ships']
    for i,ship in enumerate(ships):
        slots=[]
        for p,profile in enumerate(ship['profiles']):
            for berth in range(b['B']):
                for t in range(max(1,ship['af'],arr[i]),H-profile['h']+2):
                    end=t+profile['h']-1
                    if base and end>ship['bf']:continue
                    occ=np.zeros((b['B'],H),np.int8);occ[berth,t-1:end]=1;floor=np.zeros((2,H));floor[:,t-1:end]=[profile['q1'],profile['q2']];slots.append((p,berth,t,end,occ,floor))
        if not slots:raise ValueError('Ship has no admissible berth interval')
        out.append(slots)
    return out

def port_data(raw):
    import numpy as np
    d=raw['model_data'];ships=d['ships'];sc=d['scenarios'];N=len(sc)
    if len(ships)!=2 or len(raw['berths'])!=2 or not N:raise ValueError('Expected two ships, two berths and a nonempty scenario family')
    b=dict(d=d,ships=ships,H=int(d['H']),B=2,z=d['blocksize'],M=raw['parameters']['M'],N=N,P=np.array([s['prob'] for s in sc]),L=np.array([s['loaded'] for s in sc]),U=np.array([s['unloaded'] for s in sc]),cap=np.minimum(d['qc_total'],d['power_capacity']),floor=d['floor_gap']);assert abs(sum(b['P'])-1)<1e-7 and min(b['P'])>0
    groups={};b['base']=port_slots(b,[s['af'] for s in ships],True)
    for i,s in enumerate(sc):groups.setdefault(tuple(s['arrival']),[]).append(i)
    b['groups']=[(np.asarray(ids,np.int32),port_slots(b,k)) for k,ids in groups.items()];return b

def port_options(slots,b):
    import numpy as np,itertools
    indices=[];ends=[];berths=[];begins=[]
    for a,c in itertools.product(range(len(slots[0])),range(len(slots[1]))):
        f,g=slots[0][a],slots[1][c];levels=f[5]+g[5]
        if (f[4]+g[4]).max()>1 or (levels.sum(0)>b['cap']).any() or abs(levels[0]-levels[1]).max()>b['floor']:continue
        indices.append([a,c]);ends.append([f[3],g[3]]);berths.append([f[1],g[1]]);begins.append([f[2],g[2]])
    return tuple(np.asarray(v,dtype=int).reshape(-1,2) for v in (indices,ends,berths,begins))

def port_optimum(b):
    import itertools,numpy as np,math
    d=b['d'];sp=b['ships'];p=b['P'];L=b['L'];U=b['U'];M=b['M'];z=b['z'];yard=d['yard_blocks'];upper=np.floor(L.min(0)/z+1+1e-10).astype(int);best=float('inf');ys=None
    for ss in itertools.product(*(range(max(0,int(math.ceil(i['yard_min']))),int(k)+1) for i,k in zip(sp,upper))):
        sigma=np.asarray(ss);l=L-z*sigma;pi=(l>0).astype(int);share=np.maximum(0,l/z);tau=pi*sigma
        if (sigma.sum()+share.sum(1)>yard+1e-9).any() or (l>M*pi+1e-9).any() or (l<M*(pi-1)-1e-9).any() or (tau>M*pi+1e-9).any() or (tau<sigma+M*(pi-1)-1e-9).any():continue
        obj=d['cE']*sigma.sum()+p@((d['dLE']-d['dLS'])*z*tau+(d['dLS']-d['dLE'])*L*pi+d['dLE']*L+d['dU']*U+d['cS']*share).sum(1)
        if obj<best:best=obj;ys=(sigma,share,tau,pi)
    if ys is None:raise ValueError('Yard infeasible')
    base,eb,berths,starts=port_options(b['base'],b);groups=[(ids,port_options(slots,b)) for ids,slots in b['groups']];P=np.array([s['cP'] for s in sp]);D=np.array([s['cD'] for s in sp]);ae=np.array([s['ae'] for s in sp]);be=np.array([s['be'] for s in sp]);limit=float('inf');cache={};sbest=None
    for k,choice in enumerate(base):
        psi=np.maximum(ae-starts[k],0);chi=np.maximum(eb[k]-be,0);key=tuple(berths[k])+tuple(eb[k]);obj=P@(psi+chi)
        if key not in cache:
            rec=[];cost=0
            for ids,(choices,ends,bth,_) in groups:
                opts=np.flatnonzero((berths[k]==bth).all(1));
                if not len(opts):cost=float('inf');break
                delay=np.maximum(0,ends[opts]-eb[k]);vals=delay@D;i=int(np.argmin(vals));rec.append((choices[opts[i]],delay[i]));cost+=p[ids].sum()*vals[i]
            cache[key]=(cost,rec)
        cost,rec=cache[key]
        if obj+cost<limit:limit=obj+cost;sbest=(choice.copy(),psi,chi,berths[k],rec)
    if sbest is None:raise ValueError('Coupled berth schedule infeasible')
    sigma,share,tau,pi=ys;base,psi,chi,berths,rec=sbest;sel=np.empty((b['N'],2),int);delay=np.empty_like(sel);alpha=np.eye(2)[berths]
    for (ids,_),(acts,delays) in zip(b['groups'],rec):sel[ids]=acts;delay[ids]=delays
    return dict(alpha=alpha,sigma=sigma,psi=psi,chi=chi,baseline=base,selections=sel,recovery_delay=delay,shared_blocks=share,pi=pi,tau=tau),float(limit+best)

def port_layout(b):
    import numpy as np
    off=0
    def take(shape):
        nonlocal off
        n=int(np.prod(shape));a=np.arange(off,off+n,dtype=np.int32).reshape(shape);off+=n;return a
    ix={key:take(shape) for key,shape in [('alpha',(2,2)),('sigma',(2,)),('psi',(2,)),('chi',(2,))]};ix['base']=[take((1,len(opts))) for opts in b['base']];groups=[]
    for ids,slots in b['groups']:
        count=len(ids);eta=[take((count,len(opts))) for opts in slots];extra={k:take((count,2)) for k in ('recovery_delay','shared_blocks','pi','tau')};groups.append((ids,slots,eta,extra))
    return ix,groups,off

def port_primal(plan,ix,groups,nv):
    import numpy as np
    x=np.zeros(nv)
    for k in ('alpha','sigma','psi','chi'):x[ix[k]]=plan[k]
    for i,g in enumerate(ix['base']):x[g[0,plan['baseline'][i]]]=1
    for ids,slots,eta,extra in groups:
        for i,j in enumerate(eta):x[j[np.arange(len(ids)),plan['selections'][ids,i]]]=1
        for k,j in extra.items():x[j]=plan[k][ids]
    return x

def port_matrix(b,ix,groups,nv):
    import numpy as np
    from scipy import sparse
    d=b['d'];H=b['H'];z=b['z'];M=b['M'];sp=b['ships'];rr=[];cc=[];vv=[];right=[];senses=[];nrows=0;obj=np.zeros(nv);const=float(b['P']@(d['dLE']*b['L']+d['dU']*b['U']).sum(1))
    def rows(n,rhs,s):
        nonlocal nrows
        a=np.arange(nrows,nrows+n,dtype=np.int32);nrows+=n;right.append(np.broadcast_to(rhs,(n,)));senses.append(np.full(n,s,dtype='S1'));return a
    def term(row,col,val=1):
        r,c,v=np.broadcast_arrays(row,col,val);rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(v.astype(float,copy=False).ravel())
    term(rows(2,1,'=')[:,None],ix['alpha']);term(rows(2,[s['yard_min'] for s in sp],'>'),ix['sigma']);term(rows(1,d['yard_blocks'],'<'),ix['sigma']);obj[ix['psi']]=obj[ix['chi']]=[s['cP'] for s in sp];obj[ix['sigma']]=d['cE']
    for ids,slots,index,extra in [(np.array([-1]),b['base'],ix['base'],{}),*groups]:
        n=len(ids);base=not extra
        for i,ops in enumerate(slots):
            xi=index[i];term(rows(n,1,'=')[:,None],xi)
            for berth in range(2):
                a=rows(n,0,'=');term(a[:,None],xi[:,[j for j,x in enumerate(ops) if x[1]==berth]]);term(a,ix['alpha'][i,berth],-1)
            if base:
                a=rows(1,sp[i]['ae'],'>');term(a,ix['psi'][i]);term(a[:,None],xi,[o[2] for o in ops]);a=rows(1,-sp[i]['be'],'>');term(a,ix['chi'][i]);term(a[:,None],xi,[-o[3] for o in ops])
        for t in range(H):
            for kind,rhs in [('b0',1),('b1',1),('total',b['cap'][t]),('gap+',b['floor']),('gap-',b['floor'])]:
                a=rows(n,rhs,'<')
                for i,ops in enumerate(slots):
                    coeff=np.array([op[4][int(kind[1]),t] if kind in ('b0','b1') else (sum(op[5][:,t]) if kind=='total' else (op[5][0,t]-op[5][1,t])*(1 if kind=='gap+' else -1)) for op in ops]);nz=np.flatnonzero(coeff)
                    if len(nz):term(a[:,None],index[i][:,nz],coeff[nz])
        if base:continue
        for i,ops in enumerate(slots):
            re,sh,pi,tau=[extra[k][:,i] for k in ('recovery_delay','shared_blocks','pi','tau')];S=ix['sigma'][i];L=b['L'][ids,i];a=rows(n,0,'>');term(a,re);term(a[:,None],index[i],[-o[3] for o in ops]);term(a[:,None],ix['base'][i],[o[3] for o in b['base'][i]]);a=rows(n,L,'>');term(a,S,z);term(a,pi,M);a=rows(n,L+M,'<');term(a,S,z);term(a,pi,M);a=rows(n,0,'<');term(a,tau);term(a,pi,-M);a=rows(n,0,'<');term(a,tau);term(a,S,-1);a=rows(n,-M,'>');term(a,tau);term(a,S,-1);term(a,pi,-M);a=rows(n,L/z+1,'<');term(a,sh);term(a,S);a=rows(n,L/z,'>');term(a,sh);term(a,S);p=b['P'][ids];obj[re]=p*sp[i]['cD'];obj[sh]=p*d['cS'];obj[tau]=p*(d['dLE']-d['dLS'])*z;obj[pi]=p*(d['dLS']-d['dLE'])*L
        a=rows(n,d['yard_blocks'],'<');term(a[:,None],extra['shared_blocks']);term(a[:,None],ix['sigma'])
    a=rows(1,-const,'=');j=np.flatnonzero(obj);term(a,j,obj[j]);term(a,nv,-1);mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nrows,nv+1)).tocsc();return mat,np.concatenate(right),np.concatenate(senses)

def port_export(v,ix,groups,N):
    import numpy as np
    out={k:v[ix[k]].tolist() for k in ('alpha','sigma','psi','chi')};out['baseline']=[int(v[j].argmax()) for j in ix['base']];sel=np.empty((N,2),int);extra={k:np.zeros((N,2)) for k in ('recovery_delay','shared_blocks','pi','tau')}
    for ids,slots,x,ev in groups:
        for i,j in enumerate(x):sel[ids,i]=v[j].argmax(1)
        for k,j in ev.items():extra[k][ids]=v[j]
    return dict(out,selections=sel.tolist(),**{k:v.tolist() for k,v in extra.items()})

def port_decode(b,raw):
    import numpy as np
    p={k:np.array([raw[f'{k}[{i}]'] for i in range(2)]) for k in ('sigma','psi','chi')};p['alpha']=np.array([[raw[f'alpha[{i},{j}]'] for j in range(2)] for i in range(2)]);p['baseline']=np.empty(2,int);p['selections']=np.empty((b['N'],2),int)
    for k in ('recovery_delay','shared_blocks','pi','tau'):p[k]=np.array([[raw[f'{k}[{i},{j}]'] for i in range(2)] for j in range(b['N'])])
    for ids,slots in [(np.array([-1]),b['base']),*b['groups']]:
        for i,ops in enumerate(slots):
            for j in ids:
                a=np.array([raw[f'etaBerth[{i},{o[0]},{o[1]},{o[2]},{j}]'] for o in ops],float)
                if not np.isfinite(a).all() or max(abs(a-np.rint(a)))>1e-5 or min(a)<-1e-5 or max(a)>1+1e-5 or abs(a.sum()-1)>1e-5:raise ValueError('Invalid berth selection')
                if j==-1:p['baseline'][i]=a.argmax()
                else:p['selections'][j,i]=a.argmax()
    return p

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


def port_check(raw,candidate):
    return _check_reported_objective(candidate, _audit_port_check(raw,candidate))


def _audit_port_check(raw,candidate):
    import numpy as np,math
    b=port_data(raw);d=b['d'];N=b['N'];base=b['base'];sp=b['ships'];H=b['H'];v=candidate.get('variables',candidate.get('decision_values'));p=port_decode(b,v) if v is not None else {k:np.array(y) for k,y in candidate['berth_yard_plan'].items()};keys={'alpha':(2,2),'sigma':(2,),'psi':(2,),'chi':(2,),'baseline':(2,),**{k:(N,2) for k in ('selections','recovery_delay','shared_blocks','pi','tau')}}
    if any(p[k].shape!=s or not np.isfinite(p[k]).all() for k,s in keys.items()):raise ValueError('Invalid berth/yard decision arrays')
    peak=0.;errors={};envelope=np.zeros(H);gap=0.;alpha=p['alpha'];sigma=p['sigma'];L=b['L'];M=b['M'];z=b['z'];rec,share,pi,tau=[p[k] for k in ('recovery_delay','shared_blocks','pi','tau')];Nvar=10+sum(map(len,base))+sum(len(ids)*(sum(map(len,ops))+8) for ids,ops in b['groups']);Nrow=5+(6+5*H)*(N+1)+4+17*N
    def check(k,val,eq=False):
        nonlocal peak
        a=np.asarray(val);mx=float(np.abs(a).max(initial=0) if eq else a.max(initial=0));peak=max(mx,peak)
        if mx>1e-5:errors[k]=mx
    for k in ('alpha','sigma','psi','chi','recovery_delay','shared_blocks','pi','tau'):check('lower_'+k,-p[k])
    for k in ('alpha','sigma','pi'):check('integer_'+k,p[k]-np.rint(p[k]),True)
    check('alpha_ub',alpha-1);check('pi_ub',pi-1);check('choose_berth',alpha.sum(1)-1,True);check('minimum_yard',[s['yard_min'] for s in sp]-sigma);check('exclusive_yard',sigma.sum()-d['yard_blocks']);be=None
    for ids,slots in [(np.array([-1]),base),*b['groups']]:
        baseline=ids[0]==-1;idx=p['baseline'][None,:] if baseline else p['selections'][ids];oc=np.zeros((len(ids),2,H),np.int8);fl=np.zeros((len(ids),2,H));en=np.empty((len(ids),2));st=np.empty_like(en)
        for i,ops in enumerate(slots):
            s=idx[:,i];
            if (s<0).any() or (s>=len(ops)).any() or not np.array_equal(s,np.rint(s)):raise ValueError('Invalid selected profile, berth and time index')
            s=s.astype(int);ber=np.array([op[1] for op in ops])[s];check('shared_berth',np.eye(2)[ber]-alpha[i],True);st[:,i]=np.array([op[2] for op in ops])[s];en[:,i]=np.array([op[3] for op in ops])[s];oc+=np.array([op[4] for op in ops])[s];fl+=np.array([op[5] for op in ops])[s]
        demand=fl.sum(1);diff=np.abs(fl[:,0]-fl[:,1]);envelope=np.maximum(envelope,demand.max(0));gap=max(gap,float(diff.max()));check('occupancy',oc-1);check('power_and_cranes',demand-b['cap']);check('floor_difference',diff-b['floor'])
        if baseline:be=en;check('baseline_early',np.array([s['ae'] for s in sp])-st-p['psi']);check('baseline_late',en-np.array([s['be'] for s in sp])-p['chi'])
        else:check('recovery_delay',en-be-rec[ids]);
    residual=L-z*sigma;check('pi_upper',residual-M*pi);check('pi_lower',M*(pi-1)-residual);check('tau_pi',tau-M*pi);check('tau_sigma',tau-sigma);check('tau_lower',sigma+M*(pi-1)-tau);check('share_upper',share-1-residual/z);check('share_lower',residual/z-share);check('yard_capacity',sigma.sum()+share.sum(1)-d['yard_blocks']);obj=float(np.array([s['cP'] for s in sp])@(p['psi']+p['chi'])+d['cE']*sigma.sum()+b['P']@((np.array([s['cD'] for s in sp])*rec)+(d['dLE']-d['dLS'])*z*tau+(d['dLS']-d['dLE'])*L*pi+d['dLE']*L+d['dU']*b['U']+d['cS']*share).sum(1));return dict(passed=not errors,method='berth_profile_occupancy_cranes_yard_indicator_recovery_and_cost',variables=Nvar,constraints=Nrow,max_violation=peak,violations=errors,objective_recomputed=obj,power_envelope=envelope.tolist(),floor_difference=gap,yard_peak=float(sigma.sum()+share.sum(1).max()))

def solve_port(raw,limit=3600,reference=None):
    import numpy as np,os,time,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(3600.,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=port_data(raw);ix,groups,nv=port_layout(b)
    if reference is None:plan,lower=port_optimum(b)
    else:
        # Calibration only tightens original capacities. A formerly optimal, still-feasible point certifies both bounds.
        report=port_check(raw,reference)
        if not report['passed']:raise ValueError(report)
        plan={k:np.asarray(v) for k,v in reference['berth_yard_plan'].items()};lower=reference['optimality_certificate']['optimum']
    warm=port_primal(plan,ix,groups,nv);mat,rhs,sense=port_matrix(b,ix,groups,nv);lb=np.zeros(nv+1);lb[-1]=lower-1e-8;ub=np.full(nv+1,gp.GRB.INFINITY);vt=np.full(nv+1,b'C');vt[ix['sigma']]=b'I'
    def binary(ind):ub[ind]=1;vt[ind]=b'B'
    binary(ix['alpha']);
    for ind in ix['base']:binary(ind)
    for _,_,xs,ex in groups:
        for idx in xs:binary(idx)
        binary(ex['pi'])
    c=np.zeros(nv+1);c[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.Params.Presolve=0;m.Params.MIPGap=1e-7;m.setAttr('Start',np.r_[warm,lower]);m.Params.TimeLimit=max(0,deadline-time.monotonic()-12);m.optimize()
            if not m.SolCount:raise ValueError(f'No native berth incumbent under case deadline, status {m.Status}')
            vals=np.asarray(m.getAttr('X'));obj=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,remaining_gurobi_limit=m.Params.TimeLimit,total_solve_limit_seconds=min(limit,3600))
    sol=dict(status='optimal' if abs(obj-lower)<1e-6 else 'feasible_not_proven_optimal',objective_value=obj,best_bound=bound,mip_gap=abs(obj-bound)/max(1,abs(obj)),optimality_certificate=dict(optimum=lower,method='Enumerate all feasible first-stage berth schedules, minimum-delay recourse for each distinct arrival pair, and integer yard reservations. Each scenario retains its own random loads and individual source rows.'),solver_metadata=md,berth_yard_plan=port_export(vals,ix,groups,b['N']));sol['validation']=port_check(raw,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
