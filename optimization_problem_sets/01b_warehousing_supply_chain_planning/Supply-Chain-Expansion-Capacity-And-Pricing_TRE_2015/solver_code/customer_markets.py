import copy
import math
import time
import numpy as np
from scipy import sparse


def market_grid(data):
    meta=data['customer_market_assembly'];groups=meta['district_count'];k=meta['stores_per_district'];d=data['fixed_model_data'];dims=d['sizes']
    assert dims['C']==groups*k
    return groups,k,dims['W'],dims['M'],dims['L'],dims['NT'],dims['N']


def split_markets(data,solution,seed,k=None):
    d=data['fixed_model_data'];dd=d['sizes'];C,W,M,L,T,N=(dd[x] for x in ('C','W','M','L','NT','N'))
    block=C*M*T*N*(W+L)
    if k is None:k=max(2,math.ceil((1_000_000-(len(solution['values'])-block))/block))
    rng=np.random.default_rng(seed);weights=rng.uniform(.55,1.55,(C,k,M));weights/=weights.sum(axis=1,keepdims=True)
    # Each district keeps its common tariff zone. The store-specific last-mile
    # fee applies to delivery and to the value lost if a customer is unserved.
    fixed=np.asarray(d['SC']);tc=np.asarray(d['TC_wc']);radius=np.minimum(fixed,tc.min(axis=0))*.12
    delta=rng.uniform(-1,1,(C,k,M))*radius[:,None,:];delta-=(weights*delta).sum(axis=1,keepdims=True)
    dem=np.asarray(d['Dem'],dtype=float)
    if (dem.max(axis=2)*np.asarray(d['c_F'])[None,:,None,None]).sum(axis=1).max()>min(d['UF_w'])+1e-7:
        raise ValueError('A district exceeds its original warehouse/customer arc throughput')
    data['customer_market_assembly']={'encoding':'district_outlets_v1','district_count':C,'stores_per_district':k,
        'demand_share_by_product':weights.tolist(),'districts':{'SC':d['SC'],'TC_wc':d['TC_wc'],'Dem':d['Dem']}}
    d['Dem']=(dem[:,None,:,:,:,:]*weights[:,:,:,None,None,None]).reshape(C*k,M,L,T,N).tolist()
    d['SC']=(fixed[:,None,:]+delta).reshape(C*k,M).tolist()
    d['TC_wc']=(tc[:,:,None,:]+delta[None,:,:,:]).reshape(W,C*k,M).tolist();dd['C']=C*k
    for example in data['test_problems']:
        example['characteristics']['|C|']=C*k;co=example['coordinates'];old=list(co['customers']);stores=[]
        for c in range(C):
            for child in range(k):
                item=dict(old[c]);item.update(id=f'C{c+1}-{child+1}',x=round(item['x']+rng.uniform(-.5,.5),5),y=round(item['y']+rng.uniform(-.5,.5),5));stores.append(item)
        co['customers']=stores
        example['distance_matrix']['warehouses_to_customers']=[[round(math.hypot(w['x']-s['x'],w['y']-s['y']),4) for s in stores] for w in co['warehouses']]
    return k


def district_model(data,core):
    from unittest.mock import patch
    import gurobipy as gp
    C,k,W,M,L,T,N=market_grid(data);d=data['fixed_model_data'];meta=data['customer_market_assembly']
    raw=dict(data);raw.pop('customer_market_assembly');c=dict(d);raw['fixed_model_data']=c;c['sizes']={**d['sizes'],'C':C}
    for key in ('SC','TC_wc','Dem'):c[key]=meta['districts'][key]
    expected=np.asarray(c['Dem'],dtype=float);weights=np.asarray(meta['demand_share_by_product'],dtype=float)
    dem=np.asarray(d['Dem'],dtype=float).reshape(C,k,M,L,T,N)
    delta=np.asarray(d['SC']).reshape(C,k,M)-np.asarray(c['SC'])[:,None,:]
    if not (np.isfinite(dem).all() and np.isfinite(delta).all() and np.all(weights>0) and np.max(abs(weights.sum(axis=1)-1))<1e-10
            and np.max(abs(dem-expected[:,None,:,:,:,:]*weights[:,:,:,None,None,None]))<1e-8
            and np.max(abs(np.asarray(d['TC_wc']).reshape(W,C,k,M)-np.asarray(c['TC_wc'])[:,:,None,:]-delta[None,:,:,:]))<1e-8
            and np.max(abs((delta*weights).sum(axis=1)))<1e-8
            and (expected.max(axis=2)*np.asarray(c['c_F'])[None,:,None,None]).sum(axis=1).max()<=min(c['UF_w'])+1e-8):
        raise ValueError('District demand, costs or throughput do not satisfy the original aggregation identities')
    models=[]
    class Captured(BaseException):pass
    def intercept(m,*a,**kw):
        m.update();models.append(m.copy());raise Captured()
    with patch.object(gp.Model,'optimize',intercept):
        try:core.solve(raw)
        except Captured:pass
    model,=models;model.Params.OutputFlag=0
    names=model.getAttr('VarName');lookup={s:i for i,s in enumerate(names)}
    sx=np.array([lookup[f'S_wc[{w},{c},{p},{t},{n}]'] for w in range(W) for c in range(C) for p in range(M) for t in range(1,T+1) for n in range(1,N+1)]).reshape(W,C,M,T,N)
    ux=np.array([lookup[f'U[{c},{p},{l},{t},{n}]'] for c in range(C) for p in range(M) for l in range(L) for t in range(1,T+1) for n in range(1,N+1)]).reshape(C,M,L,T,N)
    px=np.array([lookup[f'D[{l},{p},{t},{n}]'] for p in range(M) for l in range(L) for t in range(1,T+1) for n in range(1,N+1)]).reshape(M,L,T,N)
    return model,(sx,ux,px),dem,weights


def fine_coordinates(data,base,coordinates):
    C,k,W,M,L,T,N=market_grid(data);sx,ux,_=coordinates;remove=set(sx.ravel())|set(ux.ravel());static=[(n,pos) for pos,n in enumerate(base.getAttr('VarName')) if pos not in remove]
    for name,pos in static:yield name
    for w in range(W):
        for c in range(C*k):
            for p in range(M):
                for t in range(1,T+1):
                    for n in range(1,N+1):yield f'S_wc[{w},{c},{p},{t},{n}]'
    for c in range(C*k):
        for p in range(M):
            for l in range(L):
                for t in range(1,T+1):
                    for n in range(1,N+1):yield f'U[{c},{p},{l},{t},{n}]'


def market_validation(data,base,idx,dem,static,delivery,lost):
    C,k,W,M,L,T,N=market_grid(data);d=data['fixed_model_data'];sx,ux,px=idx;rows=base.getAttr('ConstrName');modelpoint=np.empty(base.NumVars);mask=np.ones(base.NumVars,bool);mask[sx]=False;mask[ux]=False;modelpoint[mask]=static;modelpoint[sx]=delivery.sum(axis=2);modelpoint[ux]=lost.sum(axis=1)
    if not all(np.isfinite(a).all() for a in (modelpoint,delivery,lost)):raise ValueError('Nonfinite supply chain value')
    lhs=base.getA()@modelpoint;rhs=np.asarray(base.getAttr('RHS'));sense=np.asarray(base.getAttr('Sense'));res=lhs-rhs
    coded=float(np.max(np.where(sense=='=',abs(res),np.where(sense=='<',res,-res)),initial=0))
    bounds=max(float(np.max(base.getAttr('LB')-modelpoint)),float(np.max(modelpoint-base.getAttr('UB'))),-float(delivery.min()),-float(lost.min()),0.)
    discrete=modelpoint[np.asarray(base.getAttr('VType'))!='C'];integ=float(np.max(abs(discrete-np.rint(discrete)),initial=0))
    active=dem*modelpoint[px][None,None,:,:,:,:];slacks={'shared_and_aggregated_constraints':coded,'bounds':bounds,'integrality':integ,
        'warehouse_customer_capacity':float(np.maximum(0,np.einsum('wckptn,p->wcktn',delivery,np.asarray(d['c_F']))-np.asarray(d['UF_w'])[:,None,None,None,None]).max()),
        'unmet_demand_limit':float(np.maximum(0,lost-active).max()),'customer_demand_balance':float(abs(delivery.sum(axis=0)+lost.sum(axis=3)-active.sum(axis=3)).max())}
    # Use actual customer tables for objective evaluation, including store-
    # specific transport and shortage fees in addition to all shared terms.
    contract=data['customer_market_assembly']['districts'];ds=np.asarray(d['SC']).reshape(C,k,M)-np.asarray(contract['SC'])[:,None,:]
    dt=np.asarray(d['TC_wc']).reshape(W,C,k,M)-np.asarray(contract['TC_wc'])[:,:,None,:]
    objective=base.ObjCon+np.dot(base.getAttr('Obj'),modelpoint)-np.einsum('wckptn,wckp->',delivery,dt)-np.einsum('ckpltn,ckp->',lost,ds)
    finevars=delivery.size+lost.size;source={'variables':int(mask.sum()+finevars),'constraints':base.NumConstrs+(k-1)*C*T*N*(W+M*L+M)}
    return dict(passed=max(slacks.values())<=1e-5,violations=slacks,objective_recomputed=float(objective),source_model=source)


def check_submission(data,sub,core,ctx=None):
    try:
        C,k,W,M,L,T,N=market_grid(data);base,idx,dem,_=district_model(data,core);sx,ux,px=idx;names=list(fine_coordinates(data,base,idx))
        key=next((key for key in ('decision_values','variables','variable_values') if key in sub),'decision_values')
        if key in sub:vals=sub[key]
        else:
            sn=sub['variable_names'];sv=sub['values'];vals=sv if sn==names else dict(zip(sn,sv,strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(vals,dict) and any(x not in vals for x in names[:5]))):
            from field_alignment import align_variable_values
            vals=align_variable_values(ctx,names,vals,key)
        if len(vals)!=len(names):raise ValueError('Wrong original variable count')
        point=np.fromiter((vals[n] for n in names),dtype=float,count=len(names)) if isinstance(vals,dict) else np.asarray(vals,dtype=float)
        a=base.NumVars-sx.size-ux.size;b=a+sx.size*k
        report=market_validation(data,base,idx,dem,point[:a],point[a:b].reshape(W,C,k,M,T,N),point[b:].reshape(C,k,M,L,T,N))
        for key in ('objective','objective_value'):
            if key in sub and (not math.isfinite(sub[key]) or abs(sub[key]-report['objective_recomputed'])>1e-5+1e-10*abs(sub[key])):raise ValueError('Wrong source profit')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,point.tolist()))
        base.dispose();return report
    except (ValueError,KeyError,TypeError,IndexError,OverflowError) as ex:return dict(passed=False,violation=str(ex))

def solve_markets(data,core,warm=None,budget=3600):
    import gurobipy as gp
    import scipy.sparse as sp
    from gurobipy import GRB
    C,k,W,M,L,T,N=market_grid(data);d=data['fixed_model_data'];deadline=time.monotonic()+budget
    m,idx,dem,weights=district_model(data,core);sx,ux,px=idx;old=m.NumVars
    source_names=list(fine_coordinates(data,m,idx));oldnames=m.getAttr('VarName');mask=np.ones(old,bool);mask[sx]=False;mask[ux]=False
    if warm is None:
        m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);m.optimize()
        if not m.SolCount:raise ValueError('No district reference incumbent')
        point=np.asarray(m.getAttr('X'));bound=m.ObjBound;objective=m.ObjVal
    else:
        if oldnames!=warm['variable_names']:raise ValueError('Calibration and expanded market do not use the same root model')
        point=np.asarray(warm['values']);bound=warm['bound'];objective=warm['objective']
    reference=point[sx][:,:,None,:,:,:]*weights[None,:,:,:,None,None];unmet=point[ux][:,None,:,:,:,:]*weights[:,:,:,None,None,None]
    witness=market_validation(data,m,idx,dem,point[mask],reference,unmet)
    if not witness['passed'] or abs(witness['objective_recomputed']-objective)>1e-4:raise ValueError(witness)
    # The formulation uses the native district columns only as exact sums of
    # the expanded source delivery and shortage scalars. Original plant,
    # depot, inventory, pricing, investment, and treasury columns are shared.
    base=m.copy();z=m.getVars()
    for v,val in zip(z,point):v.Start=val
    Z=gp.MVar.fromlist(z)
    delivery=m.addMVar(reference.size,name='store_delivery');delivery.Start=reference.ravel()
    lost=m.addMVar(unmet.size,name='store_shortage');lost.Start=unmet.ravel()
    def sum_map(dest,total):
        dest=np.asarray(dest,dtype=np.int32).ravel()
        return sp.csr_matrix((np.ones(dest.size),(dest,np.arange(dest.size,dtype=np.int32))),shape=(total,dest.size))
    dims=(W,C,k,M,T,N);ls=(C,k,M,L,T,N)
    aggregate_s=sum_map(np.broadcast_to(np.arange(sx.size).reshape(W,C,1,M,T,N),dims),sx.size)
    aggregate_u=sum_map(np.broadcast_to(np.arange(ux.size).reshape(C,1,M,L,T,N),ls),ux.size)
    m.addConstr(aggregate_s@delivery==Z[sx.ravel()]);m.addConstr(aggregate_u@lost==Z[ux.ravel()])
    # A c7 row bounds the weighted outgoing loads for each store and time.
    nr=W*C*k*T*N;map7=np.broadcast_to(np.arange(nr).reshape(W,C,k,1,T,N),dims)
    coeff=np.broadcast_to(np.asarray(d['c_F'])[None,None,None,:,None,None],dims).ravel()
    A7=sp.csr_matrix((coeff,(map7.ravel(),np.arange(delivery.shape[0]))),shape=(nr,delivery.shape[0]))
    m.addMConstr(A7,delivery,'<',np.broadcast_to(np.asarray(d['UF_w'])[:,None,None,None,None],(W,C,k,T,N)).ravel())
    # c9 and c10 share the original price choice across every store.
    price=np.broadcast_to(px[None,None,:,:,:,:],ls)
    Ai=sp.csr_matrix((dem.ravel(),(np.arange(dem.size),price.ravel())),shape=(dem.size,old))
    m.addConstr(lost<=Ai@Z)
    count=C*k*M*T*N
    srows=np.broadcast_to(np.arange(count).reshape(1,C,k,M,T,N),dims)
    urows=np.broadcast_to(np.arange(count).reshape(C,k,M,1,T,N),ls)
    S=sum_map(srows,count);U=sum_map(urows,count)
    m.addConstr(S@delivery+U@lost==(U@Ai)@Z)
    del Ai,A7,S,U,aggregate_s,aggregate_u,reference,unmet
    m.update();m.Params.BestObjStop=objective-max(1e-7,1e-12*abs(objective));m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);m.optimize()
    if not m.SolCount:raise ValueError('The fully expanded original customer network has no incumbent')
    point=np.array(m.getAttr('X',z));s=delivery.X.reshape(dims);u=lost.X.reshape(ls)
    answer=market_validation(data,base,idx,dem,point[mask],s,u)
    if not answer['passed'] or abs(answer['objective_recomputed']-m.ObjVal)>1e-5+1e-10*abs(m.ObjVal):raise ValueError(answer)
    best=min(bound,m.ObjBound);gap=max(0.,best-m.ObjVal)/max(1.,abs(m.ObjVal))
    result=dict(status='optimal' if gap<=1e-10 else 'feasible_not_proven_optimal',objective=m.ObjVal,objective_value=m.ObjVal,best_bound=best,certified_relative_gap=gap,
                native_status=m.Status,native_seconds=m.Runtime,solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':answer['source_model']},
                variable_names=source_names,values=np.concatenate((point[mask],s.ravel(),u.ravel())).tolist(),validation=answer,inverse_witness_validation=witness)
    m.dispose();base.dispose();return result
