from __future__ import annotations
from importlib.util import spec_from_file_location as _inline_spec
import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_inline_spec(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)

def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)

def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")

def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current

def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj

def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj

def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))

def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model

def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}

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

"""Common energy and reserve commitments for all units in the four-period source formulation."""
def unit_expand(template,n,rng,spread):
    import copy
    if n<1:raise ValueError('At least one physical generating unit is required')
    units=list(template['N']);names=[f'unit_{i+1}' for i in range(n)];source=[units[i%len(units)] for i in range(n)];d=copy.deepcopy(template);d['N']=names;d['shared_generating_units']=True
    for k in ('c_f^i','c_g^i','K_k^i','L^i','ell^i','RU^i','SU^i','RD^i','SD^i','m^i','M^i','x_0^i','p_0^i'):
        v=template[k]
        if isinstance(v,dict):d[k]={name:v[old] for name,old in zip(names,source)}
    for k in ('D_j','R_j'):d[k]={t:v*n/len(units) for t,v in template[k].items()}
    # Source inverse generator first perturbs every energy bid, then enlarges every native capacity.
    d['c_g^i']={name:v*rng.uniform(1-spread,1+spread) for name,v in d['c_g^i'].items()};d['M^i']={name:v*rng.uniform(1.04,1.2) for name,v in d['M^i'].items()};return d

def unit_data(d):
    import numpy as np
    units=d['N'];T=d['T'];N=len(units);K=len(T)
    def get(k):
        v=d[k]
        return np.array([v.get(i,v.get(str(i))) if isinstance(v,dict) else v for i in units],float)
    b={k:get(t) for k,t in [('cf','c_f^i'),('cg','c_g^i'),('lo','m^i'),('hi','M^i'),('up','L^i'),('down','ell^i'),('RU','RU^i'),('SU','SU^i'),('RD','RD^i'),('SD','SD^i'),('initial','x_0^i'),('p0','p_0^i')]};b.update(d=d,N=N,K=K,D=np.array([d['D_j'][t] for t in T]),R=np.array([d['R_j'][t] for t in T]),startup=np.array([[d['K_k^i'][i][str(j+1)] for j in range(K-1)] for i in units],float));return b

def unit_layout(b):
    import numpy as np
    n=b['N']*b['K'];return {k:np.arange(j*n,(j+1)*n,dtype=np.int32).reshape(b['N'],b['K']) for j,k in enumerate(('x','y','ybar','q','p','pbar'))},6*n

def unit_check(d,sol):
    import numpy as np,math
    b=unit_data(d);ix,nv=unit_layout(b);dv=sol.get('decision_values',sol.get('variables'))
    if dv is None and 'variable_names' in sol and 'values' in sol:dv=dict(zip(sol['variable_names'],sol['values']))
    if dv is not None:
        a={k:np.array([[dv[f'{k}_{i}_{t}'] for t in d['T']] for i in d['N']],float) for k in ix}
    else:
        a={}
        for k,index in ix.items():
            v=sol['unit_commitment'][k]
            if isinstance(v,dict):
                if set(v)!={'constant','size'} or v['size']!=index.size:raise ValueError('Invalid constant array for '+k)
                v=np.full(index.shape,v['constant'])
            a[k]=np.asarray(v,float)
    if any(v.shape!=ix[k].shape or not np.isfinite(v).all() for k,v in a.items()):raise ValueError('Invalid generating-unit array')
    x,y,yb,q,p,pb=(a[k] for k in ix);bad={};peak=0.;nr=0
    def ck(k,vals,count=True):
        nonlocal peak,nr
        zz=np.asarray(vals);v=float(zz.max(initial=0));peak=max(peak,v)
        if count:nr+=zz.size
        if v>1e-5:bad[k]=v
    for k,v in a.items():ck(k+'_lower',-v,False)
    for k in ('x','y','ybar'):ck(k+'_integer',abs(a[k]-np.rint(a[k])),False);ck(k+'_upper',a[k]-1,False)
    lastx=np.column_stack([b['initial'],x[:,:-1]]);lastp=np.column_stack([b['p0'],p[:,:-1]]);ck('commitment_transition',abs(y-yb-x+lastx))
    for it in range(b['K']):
        for j in range(1,it+1):ck('startup_lag',b['startup'][:,j-1]*(x[:,it]-x[:,it-j:it].sum(1))-q[:,it])
    for name,v,periods in [('up',y,b['up']),('down',yb,b['down'])]:
        for L in np.unique(periods):
            li=int(L);mask=periods==L
            if li<1 or li!=L:raise ValueError('Invalid minimum on/off times')
            for it in range(li-1,b['K']):ck(name+'_duration',v[mask,it-li+1:it+1].sum(1)-(x[mask,it] if name=='up' else 1-x[mask,it]))
    ck('ramp_up',p-lastp-b['RU'][:,None]*lastx-b['SU'][:,None]*y);ck('ramp_down',lastp-p-b['RD'][:,None]*x-b['SD'][:,None]*yb);ck('minimum_generation',b['lo'][:,None]*x-p);ck('reserve_dispatch',p-pb);ck('capacity',pb-b['hi'][:,None]*x);ck('energy_balance',b['D']-p.sum(0));ck('system_reserve',b['D']+b['R']-pb.sum(0));val=float((x*b['cf'][:,None]+p*b['cg'][:,None]+q).sum());reported=float(sol.get('objective_value',sol.get('objective')))
    if not math.isfinite(reported):raise ValueError('Nonfinite commitment objective')
    ck('objective',abs(val-reported),False);return dict(passed=not bad,max_violation=peak,violations=bad,objective_recomputed=val,variables=nv,constraints=nr,method='All source startup lags, thermal transitions, minimum durations, two-sided ramps, unit production and reserve capacity, and system energy/reserve balances.')

def unit_matrix(b,bound=None,challenger=None,fix=None):
    import numpy as np
    from scipy import sparse
    ix,nv=unit_layout(b);x,y,yb,q,p,pb=ix.values();n=b['N'];K=b['K'];shape=(n,K);rr=[];cc=[];vv=[];senses=[];rhs=[];off=0
    def row(sh,r,si,*terms):
        nonlocal off
        count=int(np.prod(sh));ids=np.arange(off,off+count,dtype=np.int32).reshape(sh);off+=count;rhs.append(np.broadcast_to(r,sh).ravel());senses.append(np.full(count,si,'S1'))
        for i,v,*many in terms:
            a,j,c=np.broadcast_arrays(ids[...,None] if many else ids,i,v);rr.append(a.ravel());cc.append(j.ravel());vv.append(c.astype(float,copy=False).ravel())
    for t in range(K):
        for j in range(1,t+1):
            k=b['startup'][:,j-1];terms=[(x[:,t],-k),(x[:,t-j:t],k[:,None],1)] if np.any(k) else [];row((n,),0,'>',(q[:,t],1),*terms)
        terms=[(x[:,t-1],1)] if t else [];row((n,),-b['initial'] if t==0 else 0,'=',(y[:,t],1),(yb[:,t],-1),(x[:,t],-1),*terms)
    for name,v,periods in [('up',y,b['up']),('down',yb,b['down'])]:
        for L in np.unique(periods):
            li=int(L);mask=periods==L
            for t in range(li-1,K):row((sum(mask),),0 if name=='up' else 1,'<',(v[mask,t-li+1:t+1],1,1),(x[mask,t],-1 if name=='up' else 1))
    for t in range(K):
        terms=[(p[:,t-1],-1),(x[:,t-1],-b['RU'])] if t else [];row((n,),b['p0']+b['RU']*b['initial'] if t==0 else 0,'<',(p[:,t],1),(y[:,t],-b['SU']),*terms);terms=[(p[:,t-1],1)] if t else [];row((n,),-b['p0'] if t==0 else 0,'<',(p[:,t],-1),(x[:,t],-b['RD']),(yb[:,t],-b['SD']),*terms)
    row(shape,0,'<',(x,b['lo'][:,None]),(p,-1));row(shape,0,'<',(p,1),(pb,-1));row(shape,0,'<',(pb,1),(x,-b['hi'][:,None]));row((K,),b['D'],'>',(p.T,1,1));row((K,),b['D']+b['R'],'>',(pb.T,1,1))
    c=np.zeros(nv+1);lb=np.zeros(nv+1);ub=np.full(nv+1,np.inf);vt=np.full(nv+1,b'C');ub[x]=ub[y]=ub[yb]=1;vt[x]=vt[y]=vt[yb]=b'B';lb[-1]=-np.inf
    if challenger is not None:
        i,t,M=challenger;row((1,),0,'=',(nv,1),(pb[i,t],1),(x[i,t],-M))
    else:
        # Per-unit operating cost subtotals keep the cost equality well scaled for tens of thousands of units.
        part=np.arange(nv,nv+n,dtype=np.int32);total=nv+n;lb=np.r_[lb[:-1],np.zeros(n),-np.inf];ub=np.r_[ub[:-1],np.full(n+1,np.inf)];vt=np.r_[vt[:-1],np.full(n+1,b'C')];c=np.zeros(total+1);row((n,),0,'=',(part,1),(x,-b['cf'][:,None],1),(p,-b['cg'][:,None],1),(q,-1,1));row((1,),0,'=',(total,1),(part,-1,1))
    if bound is not None:lb[-1]=bound-1e-7
    if fix is not None:
        for k,j in ix.items():lb[j]=ub[j]=fix[k]
    c[-1]=1;A=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,len(c))).tocsc();return ix,A,np.concatenate(rhs),np.concatenate(senses),c,lb,ub,vt

def unit_economic(b,env,deadline):
    import numpy as np,gurobipy as gp,time
    from scipy import sparse
    n=b['N'];K=b['K'];lo=b['lo'];hi=b['hi'];cf=b['cf'];cg=b['cg'];ident=sparse.eye(n,format='csc');A=sparse.vstack([sparse.hstack([ident,ident]),sparse.csc_matrix(np.vstack([np.r_[lo,hi],np.r_[hi,hi]]))],format='csc');cost=np.r_[cf+cg*lo,cf+cg*hi];cap=np.r_[hi,hi];a={k:np.zeros((n,K)) for k in ('x','y','ybar','q','p','pbar')};lb_sum=0.;notes=[];order=np.argsort(cg);allowed=(np.all(b['up']==1) and np.all(b['down']==1) and not np.any(b['startup']) and np.all(np.minimum.reduce([b['RU'],b['SU'],b['RD'],b['SD']])>=np.maximum(hi,b['p0'])) and np.all(cf>=0) and np.all(cg>=0))
    if not allowed:raise ValueError('Economic certificate requires zero startup fees, single-period dwell obligations and nonbinding ramps')
    for t in range(K):
        D=b['D'][t];R=b['R'][t];rhs=np.r_[np.ones(n),D,D+R]
        with gp.loadModel(env=env,numvars=2*n,numconstrs=n+2,obj=cost,rhs=rhs,sense=np.concatenate([np.full(n,b'<'),np.full(2,b'>')]),constr_csc=(A.data,A.indices,A.indptr)) as m:
            m.Params.TimeLimit=max(0,deadline-time.monotonic()-10);m.Params.Method=1;m.optimize()
            if m.Status!=2:raise ValueError('No economic dispatch dual')
            v=np.asarray(m.getAttr('X'));price,reserve=np.maximum(0,np.asarray(m.getAttr('Pi')[-2:]));fr=v[:n]+v[n:];p0=lo*v[:n]+hi*v[n:];scores=np.column_stack([np.zeros(n),price*lo+reserve*hi-cf-cg*lo,price*hi+reserve*hi-cf-cg*hi]);lower=float(price*D+reserve*(D+R)-np.max(scores,axis=1).sum());lb_sum+=lower;sorted_s=np.sort(scores,axis=1);margin=sorted_s[:,-1]-sorted_s[:,-2];j=np.unique(np.r_[np.argsort(margin)[:36],np.flatnonzero((fr>1e-8)&(fr<1-1e-8))]);mask=np.ones(n,bool);mask[j]=False;X=np.rint(fr).astype(float)
        with gp.Model('integer marginal commitment',env=env) as mod:
            mod.Params.FeasibilityTol=1e-9;mod.Params.IntFeasTol=1e-9
            uu=mod.addVars(len(j),vtype='B');pp=mod.addVars(len(j));mod.addConstr(gp.quicksum(pp.values())>=D-p0[mask].sum());mod.addConstr(gp.quicksum(uu[k]*hi[i] for k,i in enumerate(j))>=D+R-np.dot(hi[mask],X[mask]))
            for k,i in enumerate(j):mod.addConstr(pp[k]>=lo[i]*uu[k]);mod.addConstr(pp[k]<=hi[i]*uu[k])
            mod.setObjective(gp.quicksum(cf[i]*uu[k]+cg[i]*pp[k] for k,i in enumerate(j)));mod.Params.MIPGap=1e-6;mod.Params.TimeLimit=max(0,min(1.5,deadline-time.monotonic()-10));mod.optimize()
            if mod.SolCount:X[j]=[round(uu[k].X) for k in range(len(j))]
            else:X=np.ceil(fr-1e-9)
        if np.dot(hi,X)<D+R-1e-8:
            # An integer solver may accept a nearly active capacity row at tolerance. Admit one more operating unit when the rounded profile is deficient.
            available=np.flatnonzero(X==0);j0=available[np.argmin(cf[available]+cg[available]*lo[available])];X[j0]=1.
        spare=(hi-lo)*X;need=max(0.,D-np.dot(lo,X));increment=np.clip(need-(np.cumsum(spare[order])-spare[order]),0,spare[order]);p=lo*X;p[order]+=increment;gap=D+R-p.sum();slack=hi*X-p;ratio=min(1,max(0.,gap/slack.sum())) if slack.sum()>1e-12 else 0.;pb=p+ratio*slack;a['x'][:,t]=X;a['p'][:,t]=p;a['pbar'][:,t]=pb;notes.append(dict(energy_dual=float(price),reserve_dual=float(reserve),lower_bound=lower,integer_objective=float(cf@X+cg@p)))
    prev=np.column_stack([b['initial'],a['x'][:,:-1]]);a['y']=np.maximum(a['x']-prev,0);a['ybar']=np.maximum(prev-a['x'],0);return a,lb_sum,notes

def unit_native(b,env,deadline,warm,low,challenger=None,fix=False,strict=False):
    import numpy as np,gurobipy as gp,time
    ix,A,rhs,sense,c,lb,ub,vt=unit_matrix(b,bound=low,challenger=challenger,fix=warm if fix else None)
    with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as m:
        del A,rhs,sense,lb,ub,vt
        if warm is not None:
            v=np.zeros(len(c));nv=6*b['N']*b['K']
            for k,j in ix.items():v[j]=warm[k]
            if challenger is None:
                costs=(warm['x']*b['cf'][:,None]+warm['p']*b['cg'][:,None]+warm['q']).sum(1);v[nv:-1]=costs;v[-1]=costs.sum()
            else:
                i,t,M=challenger;v[-1]=-warm['pbar'][i,t]+M*warm['x'][i,t]
            m.setAttr('Start',v)
            if (not strict and abs(v[-1]-low)<=max(1,abs(v[-1]))*1e-4) or fix:m.Params.Presolve=0
        m.Params.MIPGap=0. if strict else 1e-4
        if strict:
            m.Params.MIPGapAbs=0.
            m.Params.NodefileStart=.25
        m.Params.FeasibilityTol=1e-8
        m.Params.IntFeasTol=1e-9
        native_started=time.monotonic()
        m.Params.TimeLimit=max(0.,deadline-native_started-(0. if strict else 15.))
        m.optimize()
        native_returned=time.monotonic()
        if not m.SolCount:raise ValueError(f'No native generating-unit policy; status {m.Status}')
        v=np.asarray(m.getAttr('X'));md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,remaining_gurobi_limit=m.Params.TimeLimit,returned_native_incumbent=True,mip_gap_tolerance=m.Params.MIPGap);md.update(native_started_monotonic=native_started,native_returned_monotonic=native_returned) if strict else None;return {k:v[j] for k,j in ix.items()},float(m.ObjVal),float(m.ObjBound),md

def unit_policy(a):
    import numpy as np
    return {k:({'constant':float(v.flat[0]),'size':v.size} if np.all(v==v.flat[0]) else v.tolist()) for k,v in a.items()}

def unit_solve(d,limit=3600,calibrate=False,strict=False):
    import gurobipy as gp,numpy as np,os,time
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=unit_data(d);mem=memory_settings();audit={};old=d
    def energy_cost(b,a):return float((b['cf'][:,None]*a['x']+b['cg'][:,None]*a['p']+a['q']).sum())
    def audit_primal(d,b,a):
        r=unit_check(d,dict(unit_commitment=a,objective=energy_cost(b,a)))
        if not r['passed']:raise ValueError(r)
        return r
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start();warm,low,notes=unit_economic(b,env,deadline);audit_primal(d,b,warm)
        if calibrate:
            witness,reference_value,_,reference=unit_native(b,env,deadline,warm,low);audit_primal(d,b,witness);ratio=np.divide(witness['pbar'],b['hi'][:,None],out=np.zeros_like(witness['pbar']),where=witness['x']>.5);i,t=np.unravel_index(np.argmax(ratio),ratio.shape);factor=float(ratio[i,t])
            if not .0001<factor<1000:raise ValueError('Degenerate inverse capacity factor')
            scales=lambda s:dict(old,**{'M^i':{i:v*s for i,v in old['M^i'].items()}});d=scales(factor);bc=unit_data(d);audit_primal(d,bc,witness);_,_,_,locked=unit_native(bc,env,deadline,witness,reference_value,fix=True);M=bc['hi'][i];slack=float(M*witness['x'][i,t]-witness['pbar'][i,t]);loose=scales(factor*4);b2=unit_data(loose);trial={k:v.copy() for k,v in witness.items()};trial['pbar'][i,t]=4*M;challenger=(i,t,M);outs,outer,_,challenge=unit_native(b2,env,deadline,trial,-3*M,challenger=challenger);audit_primal(loose,b2,outs);vi=float(outs['pbar'][i,t]-M*outs['x'][i,t])
            if abs(slack)>1e-5 or vi<=1e-5 or abs(-outer-vi)>1e-5:raise ValueError('Inverse capacity challenger did not distinguish the calibrated row')
            # Independent economic support on the final capacities is valid also when the reference bound was only within tolerance.
            b=bc;warm,low,notes=unit_economic(b,env,deadline)
            if energy_cost(b,witness)<energy_cost(b,warm):warm=witness
            audit=dict(physical_parameter='M^i',objective_parameter='c_g^i',final_factor=factor,relaxed_factor=4*factor,selected_unit=d['N'][i],selected_period=d['T'][t],signed_slack_at_witness=slack,violation_of_final_row_by_relaxed_feasible_point=vi,witness_feasible=True,perturbation_rejected=True,reference_objective=reference_value,reference_solver=reference,fixed_witness_solver=locked,relaxed_challenger_solver=challenge)
        a,value,bound,md=unit_native(b,env,deadline,warm,low,strict=strict)
    md.update(total_solve_limit_seconds=min(3600,limit),host_memory=mem)
    if calibrate:md['inverse_calibration']=audit
    import math
    closed=md['raw_status']==2
    if strict:
        closed=closed and abs(value-bound)<=8*max(math.ulp(value),math.ulp(bound))
        md.update(full_model_proof=closed,termination_reason='native_global_bound_closed' if closed else 'native_status_'+str(md['raw_status']))
    sol=dict(status='optimal' if closed else 'feasible_not_proven_optimal',objective=value,objective_value=value,best_bound=bound,mip_gap=abs(value-bound)/max(1,abs(value)),unit_commitment=unit_policy(a),solver_metadata=md,optimality_certificate=dict(lower_bound=low,periods=notes,method='Each unit relaxed to the convex hull of off, minimum and maximum power earns a Lagrangian upper credit at any nonnegative energy/reserve price pair. Summing these credits supplies a lower bound on every integer schedule. Full native commitment, all startup lags, operating durations, ramps and requirements remain enforced.'));sol['validation']=unit_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return d,sol,audit

def solve(data):
    if data.get("shared_generating_units"):return unit_solve(data)[1]
    start_time = time_module.time()

    N = _require_list(data, "N")
    T = _require_list(data, "T")
    c_f_i = _require_dict(data, "c_f^i")
    c_g_i = _require_dict(data, "c_g^i")
    K_k_i = _require_dict(data, "K_k^i")
    L_i = _require_dict(data, "L^i")
    ell_i = _require_dict(data, "ell^i")
    RU_i = _require_dict(data, "RU^i")
    SU_i = _require_dict(data, "SU^i")
    RD_i = _require_dict(data, "RD^i")
    SD_i = _require_dict(data, "SD^i")
    m_i = _require_dict(data, "m^i")
    M_i = _require_dict(data, "M^i")
    D_j = _require_dict(data, "D_j")
    R_j = _require_dict(data, "R_j")

    x_0_i = data["x_0^i"]
    p_0_i = data["p_0^i"]
    t_pos = {t: idx for idx, t in enumerate(T)}

    model = _new_model("UCP")
    model.ModelSense = GRB.MINIMIZE

    x = {(i, t): model.addVar(vtype=GRB.BINARY, name=f"x_{i}_{t}") for i in N for t in T}
    y = {(i, t): model.addVar(vtype=GRB.BINARY, name=f"y_{i}_{t}") for i in N for t in T}
    y_bar = {(i, t): model.addVar(vtype=GRB.BINARY, name=f"ybar_{i}_{t}") for i in N for t in T}
    q = {(i, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"q_{i}_{t}") for i in N for t in T}
    p = {(i, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_{i}_{t}") for i in N for t in T}
    p_bar = {(i, t): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"pbar_{i}_{t}") for i in N for t in T}

    model.setObjective(
        gp.quicksum(
            float(_lookup(c_f_i, i, "c_f^i")) * x[(i, t)]
            + float(_lookup(c_g_i, i, "c_g^i")) * p[(i, t)]
            + q[(i, t)]
            for i in N
            for t in T
        )
    )

    for i in N:
        for t in T:
            idx = t_pos[t]
            for k in range(1, idx + 1):
                model.addConstr(
                    q[(i, t)] >= float(_dig(K_k_i, [i, k], "K_k^i")) * (x[(i, t)] - gp.quicksum(x[(i, T[idx - h])] for h in range(1, k + 1)))
                )

            if idx == 0:
                x_prev = float(_lookup(x_0_i, i, "x_0^i")) if isinstance(x_0_i, dict) else float(x_0_i)
                model.addConstr(y[(i, t)] - y_bar[(i, t)] == x[(i, t)] - x_prev)
            else:
                model.addConstr(y[(i, t)] - y_bar[(i, t)] == x[(i, t)] - x[(i, T[idx - 1])])

        up_value=float(_lookup(L_i,i,"L^i"));down_value=float(_lookup(ell_i,i,"ell^i"))
        if up_value<1 or down_value<1 or not up_value.is_integer() or not down_value.is_integer():raise ValueError('Minimum up/down durations must be positive integer numbers of periods')
        min_up=int(up_value);min_down=int(down_value)
        if min_up > 0:
            for idx in range(min_up - 1, len(T)):
                t = T[idx]
                model.addConstr(gp.quicksum(y[(i, T[j])] for j in range(idx - min_up + 1, idx + 1)) <= x[(i, t)])
        if min_down > 0:
            for idx in range(min_down - 1, len(T)):
                t = T[idx]
                model.addConstr(gp.quicksum(y_bar[(i, T[j])] for j in range(idx - min_down + 1, idx + 1)) <= 1.0 - x[(i, t)])

        for t in T:
            idx = t_pos[t]
            p_prev = float(_lookup(p_0_i, i, "p_0^i")) if isinstance(p_0_i, dict) else float(p_0_i)
            x_prev = float(_lookup(x_0_i, i, "x_0^i")) if isinstance(x_0_i, dict) else float(x_0_i)
            if idx == 0:
                model.addConstr(p[(i, t)] - p_prev <= float(_lookup(RU_i, i, "RU^i")) * x_prev + float(_lookup(SU_i, i, "SU^i")) * y[(i, t)])
                model.addConstr(p_prev - p[(i, t)] <= float(_lookup(RD_i, i, "RD^i")) * x[(i, t)] + float(_lookup(SD_i, i, "SD^i")) * y_bar[(i, t)])
            else:
                t_prev = T[idx - 1]
                model.addConstr(p[(i, t)] - p[(i, t_prev)] <= float(_lookup(RU_i, i, "RU^i")) * x[(i, t_prev)] + float(_lookup(SU_i, i, "SU^i")) * y[(i, t)])
                model.addConstr(p[(i, t_prev)] - p[(i, t)] <= float(_lookup(RD_i, i, "RD^i")) * x[(i, t)] + float(_lookup(SD_i, i, "SD^i")) * y_bar[(i, t)])

            model.addConstr(float(_lookup(m_i, i, "m^i")) * x[(i, t)] <= p[(i, t)])
            model.addConstr(p[(i, t)] <= p_bar[(i, t)])
            model.addConstr(p_bar[(i, t)] <= float(_lookup(M_i, i, "M^i")) * x[(i, t)])

    for t in T:
        model.addConstr(gp.quicksum(p[(i, t)] for i in N) >= float(_lookup(D_j, t, "D_j")))
        model.addConstr(gp.quicksum(p_bar[(i, t)] for i in N) >= float(_lookup(D_j, t, "D_j")) + float(_lookup(R_j, t, "R_j")))

    model.optimize()
    validation=_validation.audit_gurobi_model(model) if model.SolCount else None

    has_solution = model.SolCount > 0
    return {
        "validation": validation,
        "decision_values":{v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": "validation_failed" if validation is not None and not validation["passed"] else _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_j^i": {f"{i},{t}": (x[(i, t)].X if has_solution else None) for i in N for t in T},
        "y_j^i": {f"{i},{t}": (y[(i, t)].X if has_solution else None) for i in N for t in T},
        "bar_y_j^i": {f"{i},{t}": (y_bar[(i, t)].X if has_solution else None) for i in N for t in T},
        "q_j^i": {f"{i},{t}": (q[(i, t)].X if has_solution else None) for i in N for t in T},
        "p_j^i": {f"{i},{t}": (p[(i, t)].X if has_solution else None) for i in N for t in T},
        "bar_p_j^i": {f"{i},{t}": (p_bar[(i, t)].X if has_solution else None) for i in N for t in T},
    }

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
