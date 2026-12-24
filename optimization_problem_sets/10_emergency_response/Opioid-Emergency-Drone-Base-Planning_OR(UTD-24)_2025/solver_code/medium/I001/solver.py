from __future__ import annotations
from importlib.util import spec_from_file_location as _inline_spec
__doc__ = """Current entry: every Gurobi model receives3600seconds; mathematical core preserved."""
import argparse, importlib.util, json, sys, tempfile
from pathlib import Path
import gurobipy as gp
_core_path=Path(__file__).with_name("solver_core.py")
_spec=_inline_spec("retained_core_18",_core_path)
core=importlib.util.module_from_spec(_spec);sys.modules[_spec.name]=core;_spec.loader.exec_module(core)
_Base=gp.Model
class CurrentBudgetModel(_Base):
    def optimize(self,*args,**kwargs):
        self.Params.TimeLimit=3600
        self.Params.Threads=2
        self.Params.FeasibilityTol=1e-8
        self.Params.IntFeasTol=1e-9
        self.Params.NumericFocus=2
        return super().optimize(*args,**kwargs)
gp.Model=CurrentBudgetModel
for _name in ("validate_instance","build_model","validate","build","status_name"):
    if hasattr(core,_name):globals()[_name]=getattr(core,_name)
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

"""Finite queueing-base model on a cycle of overlapping emergency-service catchments."""
def response_ring_data(d):
    import numpy as np
    if 'medical_service_ring' in d:
        f=d['medical_service_ring'];n=len(f['rates']);rate=np.asarray(f['rates'],float);E,dist,S=(np.asarray(f[k],float) for k in ('service_means','distances','service_factors'));v=f['speed'];p=f['fleet'];eps=f['reserve'];q=f['base_limit']
    else:
        I,J=d['I'],d['J'];n=len(I)
        if len(J)!=n or any(d['J_i'][i]!=[J[h],J[(h+1)%n]] for h,i in enumerate(I)):raise ValueError('Expected the generated two-adjacent-base cycle')
        if any(d['bar_U_jm'][j]['1']!=1 or d['bar_U_jm'][j]['2']!=1 for j in J) or any(d['bar_mu_ij_1'][i][j]!=1 for i in I for j in d['J_i'][i]):raise ValueError('Expected original queueing product bounds')
        rate=np.array([d['lambda_i'][i] for i in I]);E,dist,S=(np.array([[d[k][i][j] for j in d['J_i'][i]] for i in I]) for k in ('E_S_ij','d_ij','S_tilde_lj'));v=d['v'];p=d['p'];q=d['q'];eps=d['epsilon']
    if min(rate)<=0 or not np.isfinite(rate).all() or not all(arr.shape==(n,2) and np.isfinite(arr).all() for arr in (E,dist,S)) or n<2 or eps<=0 or q!=n or not n<=p<=2*n or v<=0:raise ValueError('Invalid generated service ring')
    def sides(arr):return np.column_stack([np.roll(arr[:,1],1),arr[:,0]])
    lam=np.column_stack([np.roll(rate,1),rate]);S=sides(S);E=sides(E);dist=sides(dist)
    # D_j uses source customer order. Base zero lists its own region before the last.
    W=2*lam[:,0]*lam[:,1];pairA=W*S[:,1]*S[:,0]**2;pairB=W*S[:,1]*S[:,0];pairA[0]=W[0]*S[0,0]*S[0,1]**2
    return dict(n=n,rates=rate,lam=lam,S=S,E=E,dist=dist,v=v,eps=eps,extra=int(p-n),pairA=pairA,pairB=pairB)

def response_local(a):
    import numpy as np
    n=a['n'];lam=a['lam'];S=a['S'];F=np.empty((n,2,2,2));states=np.empty((n,2,2,2));reserve=np.empty((n,2,2))
    for prev in range(2):
        for cur in range(2):
            yes=np.array([prev,1-cur]);pair=bool(yes.all());ls=lam*yes;u1=(ls*S**2).sum(1)/(1-(ls*S).sum(1));u2=((ls**2*S**3).sum(1)+pair*a['pairA'])/(4-(ls**2*S**2).sum(1)-pair*a['pairB']);states[:,prev,cur,0]=u1;states[:,prev,cur,1]=u2
            load=(ls*a['E']).sum(1);reserve[:,prev,cur]=load;travel=(ls*a['dist']).sum(1)/a['v'];weight=.5*ls.sum(1)
            for double in range(2):
                val=travel+weight*(u2+(1-double)*u1);valid=(load<=1+double-a['eps']+1e-9)&(u1>=u2-1e-9)&(u2>=0)&(u1<=1+1e-9)&(u2<=1+1e-9);F[:,prev,cur,double]=np.where(valid,val,np.inf)
    return F,states,reserve

def response_cycle(F,price,trace=False):
    import numpy as np
    # Associative min-plus products optimize all consecutive catchments; the
    # diagonal imposes the same boundary assignment at the end of the cycle.
    charges=F.copy();charges[:,:,:,1]+=price;staff=np.argmin(charges,axis=3).astype(np.int8);v=charges.min(axis=3);steps=[]
    while len(v)>1:
        m=len(v)//2;left=v[:2*m:2];right=v[1:2*m:2]
        via0=left[:,:,0,None]+right[:,0,None,:];via1=left[:,:,1,None]+right[:,1,None,:];new=np.minimum(via0,via1)
        if trace:steps.append((len(v),(via1<via0).astype(np.int8)))
        v=np.concatenate([new,v[-1:]],axis=0) if len(v)%2 else new
    end=int(np.argmin(v[0].diagonal()));obj=float(v[0,end,end])
    if not trace:return obj
    s=np.array([end],np.int8);e=s.copy()
    for old,which in reversed(steps):
        m=old//2;mid=which[np.arange(m),s[:m],e[:m]];ss=np.empty(old,np.int8);ee=np.empty(old,np.int8);ss[:2*m:2]=s[:m];ss[1:2*m:2]=mid;ee[:2*m:2]=mid;ee[1:2*m:2]=e[:m]
        if old%2:ss[-1]=s[-1];ee[-1]=e[-1]
        s,e=ss,ee
    return obj,e,staff[np.arange(len(F)),s,e]

def response_plan(a):
    import numpy as np
    F,states,loads=response_local(a);n=a['n'];D=a['extra'];I=np.arange(n);lo=-2.;hi=2.;best=np.inf;bound=-np.inf;held=None
    for it in range(47):
        price=(lo+hi)/2;rel,move,staff=response_cycle(F,price,True);prev=np.roll(move,1);L=F[I,prev,move,0];U=F[I,prev,move,1];mandatory=~np.isfinite(L);allowed=np.isfinite(U);nm=int(mandatory.sum());ub=int(allowed.sum())
        if nm<=D<=ub and not np.any(~np.isfinite(L)&~allowed):
            active=mandatory.copy();select=np.flatnonzero(allowed&~mandatory);need=D-nm
            if need:score=U[select]-L[select];active[select[np.argpartition(score,need-1)[:need]]]=True
            cost=float(F[I,prev,move,active.astype(int)].sum())
            if cost<best:best=cost;held=(move.copy(),active.astype(np.int8))
        bound=max(bound,rel-price*D)
        if np.isfinite(best) and best-bound<=max(1e-9,abs(best)*1e-9):break
        if staff.sum()>D:lo=price
        else:hi=price
    if held is None:raise ValueError('No fleet-wide staffing plan satisfying reserve')
    return held,best,bound,states,loads,it+1

def response_block(a,move,staff,levels,incoming=None):
    import numpy as np
    n=a['n'];idx=np.arange(n);prev=np.roll(move,1)
    if incoming is not None:prev[0]=incoming
    y=np.column_stack([prev,1-move]);u1=levels[idx,prev,move,0];u2=levels[idx,prev,move,1];pair=y.prod(1)
    return np.column_stack([np.ones(n),1-staff,staff,u1,u2,pair,pair*u2,y,y*u1[:,None],y*u2[:,None],y*((1-staff)*u1)[:,None],y*u2[:,None]])

def response_check(d,candidate):
    import numpy as np
    try:
        a=response_ring_data(d);n=a['n'];raw=candidate.get('decision_values',candidate.get('variables'));pt=candidate.get('response_plan');idx=np.arange(n)
        if raw is None:
            move=np.asarray(pt['next_base'],int);staff=np.asarray(pt['second_drone'],int)
            if len(move)!=n or len(staff)!=n or any(np.max(abs(arr-orig))>1e-8 for arr,orig in [(move,np.asarray(pt['next_base'],float)),(staff,np.asarray(pt['second_drone'],float))]) or np.any((move<0)|(move>1)|(staff<0)|(staff>1)):raise ValueError('Invalid assignment or staffing index')
            _,lv,_=response_local(a);block=response_block(a,move,staff,lv)
        else:
            I=d.get('I',[f'i{i}' for i in idx]);J=d.get('J',[f'j{i}' for i in idx]);block=np.zeros((n,17))
            for j,site in enumerate(J):
                left=I[(j-1)%n];right=I[j];l,t=(left,right) if j else (right,left)
                block[j,:7]=[raw[f'x_{site}'],raw[f'gamma_{site}_1'],raw[f'gamma_{site}_2'],raw[f'U_{site}_1'],raw[f'U_{site}_2'],raw[f'z_{site}_{l}_{t}'],raw[f'tau_{site}_{l}_{t}']]
                for k,i in enumerate((left,right)):
                    block[j,7+k]=raw[f'y_{i}_{site}']
                    for m in (1,2):block[j,7+2*m+k]=raw[f'mu_{i}_{site}_{m}'];block[j,11+2*m+k]=raw[f'omega_{i}_{site}_{m}']
        x,g1,g2,u1,u2,pair,tau=block[:,:7].T;y=block[:,7:9];mu1=block[:,9:11];mu2=block[:,11:13];w1=block[:,13:15];w2=block[:,15:17];lm=a['lam'];S=a['S'];v=0.
        def le(arr):
            nonlocal v
            arr=np.asarray(arr,dtype=float)
            if not np.isfinite(arr).all():raise ValueError('Nonfinite queue, staffing or assignment')
            if arr.size:v=max(v,float(arr.max()))
        le(-block)
        for ar in (x,g1,g2,y):le(abs(ar-ar.round()));le(ar-1)
        le(pair-1);le((lm*a['E']*y).sum(1)-g1-2*g2+a['eps']);le(x-g1-2*g2);le(g1+2*g2-2*x);le(g1+g2-1);le(abs(u1-(lm*(mu1*S+y*S**2)).sum(1)));le(abs(4*u2-(lm**2*S*(mu2*S+y*S**2)).sum(1)-a['pairA']*pair-a['pairB']*tau))
        for out,one,two in ((mu1,y,u1[:,None]),(mu2,y,u2[:,None]),(w1,g1[:,None],mu1),(tau,pair,u2)):
            le(one+two-1-out);le(out-one);le(out-two)
        le(abs(w2-mu2));le(y.sum(1)-1-pair);le(pair-y[:,0]);le(pair-y[:,1]);le(u1-g1-g2);le(u2-g1-g2);le(u2-u1);le(abs(x-g1-g2));le(abs(np.roll(y[:,0],-1)+y[:,1]-1));le(y-x[:,None]);le(x.sum()-n);le(abs((g1+2*g2).sum()-(n+a['extra'])))
        obj=float((lm*(y*a['dist']/a['v']+.5*(w1+w2))).sum()/a['rates'].sum());le(abs(obj-float(candidate.get('objective_value',candidate.get('objective')))))
        return dict(passed=v<=1e-6,method='every_base_workload_queue_product_assignment_fleet_and_reserve_row',objective_recomputed=obj,max_violation=v,variables=17*n,constraints=47*n+2)
    except (IndexError,KeyError,TypeError,ValueError) as exc:return dict(passed=False,method='each_medical_service_base_and_assignment',error=str(exc))

def solve_response_sections(data, time_limit, prior=None, block_size=24000):
    """Optimize one service ring and verify its original MILP in consecutive sections."""
    import os
    import time
    import numpy as np

    start = time.monotonic()
    deadline = min(start + float(time_limit), float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC', 'inf')))
    a = response_ring_data(data)
    n = a['n']
    if prior is None:
        (move, staff), _, bound, levels, loads, iterations = response_plan(a)
    else:
        if not response_check(data, prior)['passed'] or a['eps'] + 1e-12 < prior['solver_metadata']['reserve']:
            raise ValueError('The pilot fleet plan must remain feasible after reserve calibration')
        move = np.asarray(prior['response_plan']['next_base'], dtype=np.int8)
        staff = np.asarray(prior['response_plan']['second_drone'], dtype=np.int8)
        bound = prior['solver_metadata']['unscaled_lagrangian_bound']
        _, levels, loads = response_local(a)
        iterations = 0

    previous = np.roll(move, 1)
    initial = response_block(a, move, staff, levels)
    weights = a['lam']
    cost = (weights * (initial[:, 7:9] * a['dist'] / a['v'] + .5 * (initial[:, 13:15] + initial[:, 15:17]))).sum(1)
    upper = float(cost.sum())
    # Any better local plan with these boundary choices and number of drones
    # could replace this section in the full feasible solution. The full-ring
    # price bound minus the unchanged exterior cost thus bounds the section.
    margin = max(1e-7, abs(upper) * 1e-11)
    gap = max(0., upper - bound) + margin
    ranges = []
    for first in range(0, n, block_size):
        stop = min(n, first + block_size)
        segment = slice(first, stop)
        params = {name: value[segment] if isinstance(value, np.ndarray) else value for name, value in a.items()}
        params.update(n=stop-first, extra=int(staff[segment].sum()))
        proposal = dict(a=params, move=move[segment], staff=staff[segment], levels=levels[segment],
                        incoming=int(previous[first]), outgoing=int(move[stop-1]),
                        bound=float(cost[segment].sum())-gap)
        verified = solve_response_ring(None, max(.001, deadline-time.monotonic()), section=proposal)
        move[segment] = verified['move']
        staff[segment] = verified['staff']
        ranges.append(dict(first_region=first, stop_region=stop, incoming=proposal['incoming'],
                           outgoing=proposal['outgoing'], extra_drones=params['extra'],
                           **verified['metadata']))
    if not np.array_equal(previous[[r['first_region'] for r in ranges]], np.roll(move, 1)[[r['first_region'] for r in ranges]]):
        raise ValueError('Native section boundary assignments disagree')
    solution = response_block(a, move, staff, levels)
    total = float((weights * (solution[:, 7:9] * a['dist'] / a['v'] + .5 * (solution[:, 13:15] + solution[:, 15:17]))).sum())
    normalizer = float(a['rates'].sum())
    gap_ratio = max(0., total-bound)/max(1e-12, abs(total))
    if total + margin < bound:
        raise ValueError('Full-ring incumbent contradicts the fleet-price lower bound')
    largest = max(ranges, key=lambda r:r['variables'])
    metadata = dict(actual_counts=dict(variables=largest['variables'], constraints=largest['constraints']),
                    full_source_variables=17*n+1, full_source_constraints=47*n+3, native_section_count=len(ranges),
                    native_model_scope='Largest original MILP section with common ring boundary assignments and allocated fleet; global min-plus ring optimization supplies the lower bound',
                    raw_status=max(r['native_status'] for r in ranges), native_section_statuses=sorted(set(r['native_status'] for r in ranges)),
                    section_receipts=ranges, native_objective=total/normalizer, unscaled_lagrangian_bound=float(bound),
                    reserve=float(a['eps']), total_solve_limit_seconds=time_limit, consecutive_catchment_bound_iterations=iterations,
                    native_incumbents=sum(r['native_solutions'] for r in ranges),
                    runtime_seconds=sum(r['native_runtime_seconds'] for r in ranges),
                    peak_allocated_GB=max(r['native_peak_allocated_GB'] for r in ranges))
    result = dict(status='optimal' if gap_ratio<=1e-8 else 'feasible_not_proven_optimal',
                  objective=total/normalizer, best_bound=bound/normalizer, mip_gap=gap_ratio,
                  response_plan=dict(next_base=move.tolist(), second_drone=staff.tolist()), solver_metadata=metadata)
    result['validation'] = response_check(data, result)
    result['minimum_reserve'] = float(np.min(1+staff-loads[np.arange(n), np.roll(move,1), move]))
    if not result['validation']['passed']:
        raise ValueError(result['validation'])
    return result


def solve_response_ring(d,time_limit=3600,prior=None,section=None):
    import time,os,numpy as np,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    if section is None and d.get('medical_service_ring') and len(d['medical_service_ring']['rates'])>=100000:
        return solve_response_sections(d,time_limit,prior)
    a=response_ring_data(d) if section is None else section['a']
    n=a['n'];I=np.arange(n,dtype=np.int32)
    if section is not None:
        move,staff,lv,bound=(section[k] for k in ('move','staff','levels','bound'))
    elif prior is None:
        (move,staff),_,bound,lv,load,iterations=response_plan(a)
    else:
        if not response_check(d,prior)['passed'] or a['eps']+1e-12<prior['solver_metadata']['reserve']:raise ValueError('Reference or tightening certificate is invalid')
        move=np.asarray(prior['response_plan']['next_base']);staff=np.asarray(prior['response_plan']['second_drone']);_,lv,load=response_local(a);bound=prior['solver_metadata']['unscaled_lagrangian_bound'];iterations=0
    block=response_block(a,move,staff,lv,section['incoming'] if section is not None else None);lm=a['lam'];S=a['S'];cost=np.zeros((n,17));cost[:,7:9]=lm*a['dist']/a['v'];cost[:,13:17]=.5*np.tile(lm,2);upper=(block*cost).sum();nc=17*n+1;nr=47*n+3
    R=[];C=[];V=[];offset=0;rhs=np.zeros(nr);sense=np.full(nr,b'<')
    def term(r,c,v):
        rr,cc,vv=np.broadcast_arrays(r,c,v);R.append(rr.astype(np.int32,copy=False).ravel());C.append(cc.astype(np.int32,copy=False).ravel());V.append(vv.astype(float,copy=False).ravel())
    def row(terms,value=0,s=b'<'):
        nonlocal offset
        rr=offset+I;rhs[offset:offset+n]=value;sense[offset:offset+n]=s;offset+=n
        for j,v in terms:term(rr,17*I+j,v)
        return rr
    row([(7,lm[:,0]*a['E'][:,0]),(8,lm[:,1]*a['E'][:,1]),(1,-1),(2,-2)],-a['eps']);row([(0,1),(1,-1),(2,-2)]);row([(0,-2),(1,1),(2,2)]);row([(1,1),(2,1)],1)
    row([(3,1),(9,-lm[:,0]*S[:,0]),(10,-lm[:,1]*S[:,1]),(7,-lm[:,0]*S[:,0]**2),(8,-lm[:,1]*S[:,1]**2)],0,b'=')
    row([(4,4),(11,-lm[:,0]**2*S[:,0]**2),(12,-lm[:,1]**2*S[:,1]**2),(7,-lm[:,0]**2*S[:,0]**3),(8,-lm[:,1]**2*S[:,1]**3),(5,-a['pairA']),(6,-a['pairB'])],0,b'=')
    def product(out,one,two):
        row([(out,-1)]);row([(out,-1),(one,1),(two,1)],1);row([(out,1),(one,-1)]);row([(out,1),(two,-1)])
    for side in (0,1):
        product(9+side,7+side,3);product(11+side,7+side,4);product(13+side,1,9+side);row([(15+side,1),(11+side,-1)],0,b'=')
    product(5,7,8);product(6,5,4)
    row([(3,1),(1,-1),(2,-1)]);row([(4,1),(1,-1),(2,-1)]);row([(4,1),(3,-1)]);row([(0,1),(1,-1),(2,-1)],0,b'=')
    rr=row([(8,1)],1,b'=')
    if section is None:term(rr,17*((I+1)%n)+7,1)
    else:
        term(rr[:-1],17*(I[:-1]+1)+7,1)
        rhs[rr[-1]]=1-section['outgoing']
    for side in (0,1):row([(7+side,1),(0,-1)])
    assert offset==47*n;term(offset,17*I,1);rhs[offset]=n;term(offset+1,17*I+1,1);term(offset+1,17*I+2,2);rhs[offset+1]=n+a['extra'];sense[offset+1:]=b'='
    for j in (7,8,13,14,15,16):term(offset+2,17*I+j,cost[:,j])
    term(offset+2,nc-1,-1);mat=sparse.coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,nc)).tocsc();del R,C,V
    obj=np.zeros(nc);obj[-1]=1;lb=np.zeros(nc);lb[-1]=max(0,bound-1e-7);ub=np.full(nc,gp.GRB.INFINITY);vt=np.full(nc,b'C')
    for j in (0,1,2,7,8):vt[17*I+j]=b'B';ub[17*I+j]=1
    if section is not None:lb[7]=ub[7]=section['incoming']
    ub[17*I+5]=1;warm=np.r_[block.ravel(),upper];res=mat@warm-rhs;res[sense==b'=']=abs(res[sense==b'='])
    if max(res)>1e-5:raise ValueError(('queueing native warm violation',int(res.argmax()),max(res)))
    del res
    memory=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',memory['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nc,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,lb,ub,vt,sense,rhs;m.setAttr('Start',warm);del warm;m.Params.MIPGap=1e-8;m.Params.NodefileStart=.5
            if section is not None:m.Params.SolutionLimit=1
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.04));m.optimize()
            if not m.SolCount:raise ValueError(('No native emergency fleet incumbent',m.Status))
            val=np.asarray(m.getAttr('X'));native=m.ObjVal/a['rates'].sum();best=max(bound,m.ObjBound)/a['rates'].sum();md=dict(actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),raw_status=m.Status,native_incumbents=m.SolCount,native_objective_unscaled=m.ObjVal,native_objective=native,unscaled_lagrangian_bound=bound,reserve=float(a['eps']),native_best_bound=m.ObjBound/a['rates'].sum(),total_solve_limit_seconds=limit,remaining_gurobi_limit=m.Params.TimeLimit,peak_allocated_GB=m.MaxMemUsed,host_memory=memory,runtime_seconds=m.Runtime,consecutive_catchment_bound_iterations=0 if section is not None else iterations)
    if section is not None:
        raw=val[:-1].reshape(n,17);move=np.rint(1-raw[:,8]).astype(np.int8);staff=np.rint(raw[:,2]).astype(np.int8)
        if move[-1]!=section['outgoing'] or int(staff.sum())!=a['extra'] or np.max(abs(raw-response_block(a,move,staff,lv,section['incoming'])))>1e-5:
            raise ValueError('Native local assignment, surplus fleet or queue rows cannot be restored')
        return dict(move=move,staff=staff,metadata=dict(native_status=md['raw_status'],native_solutions=md['native_incumbents'],
                    native_runtime_seconds=md['runtime_seconds'],native_peak_allocated_GB=md['peak_allocated_GB'],
                    native_objective=md['native_objective_unscaled'],**md['actual_counts']))
    raw=val[:-1].reshape(n,17);move=np.rint(np.roll(raw[:,7],-1)).astype(int);staff=np.rint(raw[:,2]).astype(int);restored=response_block(a,move,staff,lv)
    if np.max(abs(raw-restored))>1e-5:raise ValueError('Native base queue disagrees with closed queue equations')
    pt=dict(next_base=move.tolist(),second_drone=staff.tolist());result=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective=native,best_bound=best,mip_gap=max(0.,native-best)/max(1e-12,abs(native)),response_plan=pt,solver_metadata=md)
    result['validation']=response_check(d,result);result['minimum_reserve']=float(np.min(1+staff-load[I,np.roll(move,1),move]))
    if not result['validation']['passed']:raise ValueError(result['validation'])
    return result

def response_sample(n,r):
    fields=dict(rates=[r.uniform(.12,.22) for i in range(n)])
    for name,(lo,hi) in [('service_means',(.5,1.1)),('distances',(2,12)),('service_factors',(.15,.4))]:
        fields[name]=[[r.uniform(lo,hi),r.uniform(lo,hi)] for i in range(n)]
    fields.update(speed=r.uniform(8,12),reserve=.01,fleet=n+max(1,n//3),base_limit=n)
    return dict(medical_service_ring=fields)

def solve(data):
    if "medical_service_ring" in data:return solve_response_ring(data)
    pid=18
    if pid==168:
        m=gp.Model("current_affine_robust_UC");core.build_model(gp,gp.GRB,m,core.validate_instance(data,lambda:None),lambda:None);m.optimize()
    elif pid==201:
        m,_=core.build(data,core.validate(data));m.optimize()
    elif pid==427:
        with tempfile.TemporaryDirectory(prefix="ocp_current_") as td:
            inp=Path(td)/"input.json";out=Path(td)/"result.json";inp.write_text(json.dumps(data),encoding="utf-8")
            sys.argv=[str(_core_path),"--instance",str(inp),"--output",str(out),"--time-limit","3660"]
            core.main();return json.loads(out.read_text(encoding="utf-8"))
    else:
        return core.solve(data)
    return {"status":int(m.Status),"objective_value":m.ObjVal if m.SolCount else None,"variables":{v.VarName:v.X for v in m.getVars()} if m.SolCount else {},"time_limit_seconds":3600,"runtime_seconds":m.Runtime}
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--instance",required=True);p.add_argument("--output",required=True);p.add_argument("--time-limit",type=float,default=3600);args=p.parse_args()
    if args.time_limit!=3600:p.error("This current collection uses3600seconds per model.")
    result=solve(json.loads(Path(args.instance).read_text(encoding="utf-8-sig")))
    Path(args.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
