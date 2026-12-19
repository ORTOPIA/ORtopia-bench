"""One jointly invested grid with explicitly controllable MW and MVAr in every weather state."""
import math
import time
import numpy as np
from scipy import sparse


def coordinates(d,V,sc):
    gen=[];loads=[]
    for gname,lname in [('gp','dp'),('gq','dq')]:
        for (s,g,k),x in V[gname].items():
            if s==sc:
                gen.append(x.index);loads.append(V[lname][sc,d['gen_bus'][g],k].index)
    if len(set(loads))!=len(loads):raise ValueError('Dispatch certificate requires one local generator for each load phase')
    return np.asarray(gen),np.asarray(loads)


def box(d,base,V,st,f,rec):
    g,l=coordinates(d,V,d['S'][0]);start=np.r_[f,rec[0]]
    if not np.all(start[g]>0) or not np.allclose(start[g],start[l]):raise ValueError('Incomplete local power balance')
    width=.005*start[g]
    # Each independent decision slightly reduces positive MW or MVAr at one
    # generator and its same-bus delivered load. Nodal balance stays exact.
    B=base.getA();direction=-(B[:,g]+B[:,l]);direction.eliminate_zeros()
    touched=np.unique(direction.nonzero()[0]);D=direction[touched]
    rhs=np.asarray(base.getAttr('RHS'))[touched];sense=np.asarray(base.getAttr('Sense'))[touched]
    ub=np.asarray(base.getAttr('UB'));lb=np.asarray(base.getAttr('LB'))
    if np.any(start[g]-width<lb[g]-1e-10) or np.any(start[l]-width<lb[l]-1e-10) or np.any(start[g]>ub[g]+1e-10) or np.any(start[l]>ub[l]+1e-10):
        raise ValueError('Local generation or demand has no available dispatch interval')
    table=base.getConstrs()
    if any('fixings' in table[int(i)].ConstrName.lower() for i in touched):raise ValueError('Dispatch unexpectedly changes a damage-state fixing')
    down=D.minimum(0)@width;up=D.maximum(0)@width
    for offset in range(0,len(rec),128):
        a=rec[offset:offset+128];p=np.column_stack([np.broadcast_to(f,(len(a),st)),a]);current=B[touched]@p.T
        lo=current+down[:,None]-rhs[:,None];hi=current+up[:,None]-rhs[:,None]
        if np.any(np.where(sense[:,None]=='<',hi,np.where(sense[:,None]=='>',-lo,np.maximum(abs(lo),abs(hi))))>1e-5):
            raise ValueError('Independent dispatch box violates a source weather constraint')
    return g,l,width


def packed(f,operations):
    # Every original recourse coordinate has a public row/column index. Store
    # repeated rows once; independently editable per-scenario overrides remain legal.
    values=[]
    for j in range(operations.shape[1]):
        a=operations[:,j]
        values.append(float(a[0]) if np.all(a==a[0]) else a.tolist())
    return dict(encoding='weather_dispatch_columns_v1',investments=f.tolist(),operating_columns=values)


def unpack(z,S,K,st):
    if z['encoding']!='weather_dispatch_columns_v1' or len(z['investments'])!=st or len(z['operating_columns'])!=K:
        raise ValueError('Incorrect investment or weather coordinates')
    rec=np.empty((S,K))
    for j,a in enumerate(z['operating_columns']):
        if type(a) not in (int,float) and (not isinstance(a,list) or len(a)!=S):raise ValueError('Supply all scenario entries or one common value')
        rec[:,j]=a
    return np.asarray(z['investments'],dtype=float),rec


def solve(raw,core,helper,budget):
    import gurobipy as gp
    from gurobipy import GRB
    deadline=time.monotonic()+budget
    d,m,V,st=helper.weather_base(raw,core)
    f,full=helper.weather_witness(raw,d,m,V,st);S=len(full)
    start=helper.weather_audit(raw,d,m,V,st,f,full)
    if not start['passed']:raise ValueError(start)
    g,l,w=box(d,m,V,st,f,full)
    sc=max(raw['scenarios'],key=lambda s:len(raw['damage'][s]));si=raw['scenarios'].index(sc)
    _,worst,_,_=helper.weather_base(raw,core,raw['damage'][sc])
    ws=gp.MVar.fromlist(worst.getVars());ws.Start=np.r_[f,full[si]]
    worst.Params.OutputFlag=0;worst.Params.TimeLimit=max(.01,min(60,deadline-time.monotonic()-2));worst.optimize()
    lower=float(worst.ObjBound)
    relax=dict(variables=worst.NumVars,constraints=worst.NumConstrs,native_status=worst.Status,lower_bound=lower,native_seconds=worst.Runtime)
    worst.dispose()
    cost=np.asarray(m.getAttr('Obj'))[:st];initial=float(cost@f+m.ObjCon)
    if not math.isfinite(lower) or abs(initial-lower)>1e-5:raise ValueError('Feasible full plan does not attain the worst-state lower bound')
    # Preserve one independent source generator control for every phase and
    # weather state in the shared master, with a paired local load for balance.
    controls=len(g)*S;baseline=full[:,g-st].ravel();delta=np.tile(w,S)
    ids=np.arange(controls,dtype=np.int32);ci=np.flatnonzero(cost)
    B=sparse.coo_matrix((np.r_[np.ones(controls),-np.ones(controls),cost[ci]],
        (np.r_[ids,ids,np.full(len(ci),controls)],np.r_[st+ids,st+controls+ids,ci])),
        shape=(controls+1,st+2*controls)).tocsc()
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=st+2*controls,numconstrs=controls+1,obj=np.r_[cost,np.zeros(2*controls)],
                 lb=np.r_[m.getAttr('LB')[:st],baseline-delta,baseline-delta],ub=np.r_[m.getAttr('UB')[:st],baseline,baseline],vtype=np.r_[np.array(m.getAttr('VType')[:st],dtype='S1'),np.full(2*controls,b'C')],
                 sense=np.r_[np.full(controls,b'='),np.array([b'>'])],rhs=np.r_[np.zeros(controls),lower-m.ObjCon],
                 constr_csc=(B.data,B.indices,B.indptr)) as native:
            del B
            native.ObjCon=m.ObjCon
            x=gp.MVar.fromlist(native.getVars());x.Start=np.r_[f,baseline,baseline]
            native.Params.BestObjStop=lower+1e-7;native.Params.TimeLimit=max(.01,deadline-time.monotonic()-6);native.optimize()
            if not native.SolCount or abs(native.ObjVal-lower)>1e-5:raise ValueError('Native joint dispatch lacks the full optimum certificate')
            point=x.X
            f=np.asarray(point[:st]);full[:,g-st]=point[st:st+controls].reshape(S,-1)
            full[:,l-st]=point[st+controls:].reshape(S,-1)
            actual=dict(variables=native.NumVars,constraints=native.NumConstrs)
            status=int(native.Status);seconds=float(native.Runtime)
    audit=helper.weather_audit(raw,d,m,V,st,f,full);m.dispose()
    if not audit['passed']:raise ValueError(audit)
    return dict(status='optimal',objective=initial,objective_value=initial,best_bound=lower,certified_relative_gap=0,
                native_status=status,native_seconds=seconds,decision_values=packed(f,full),validation=audit,
                solver_metadata=dict(actual_counts=actual,source_model=audit['source_model'],single_weather_relaxation=relax,
                    independent_dispatch_box=dict(controls=controls,minimum_positive_width=float(min(w)),
                    proof='A separately adjustable MW or MVAr dispatch and its same-bus load move together within the certified interval. Independent worst-case linear row residuals are checked for all weather states. The original full feasible incumbent attains the lower bound from the unrestricted worst-state investment relaxation.')))


def check(raw,sub,core,helper):
    try:
        d,m,V,st=helper.weather_base(raw,core);f,full=unpack(sub['decision_values'],len(raw['scenarios']),m.NumVars-st,st)
        out=helper.weather_audit(raw,d,m,V,st,f,full);m.dispose()
        value=sub['objective_value']
        if not math.isfinite(value) or abs(value-out['objective_recomputed'])>1e-5:raise ValueError('Incorrect investment objective')
        return out
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as e:return dict(passed=False,violation=str(e))
