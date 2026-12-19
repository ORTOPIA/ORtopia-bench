import math
import time
import numpy as np
from scipy import sparse


def unit_portfolio(data,k,seed):
    G=data['sets']['generators'];N=data['sets']['buses'];L=data['sets']['lines']
    k=k or math.ceil((1_000_000-2*len(N)-3*len(L))/len(G))
    if k<1:raise ValueError('Positive number of metered units required')
    data['unit_metering']={'encoding':'ordered_dispatch_thresholds_v1','units_per_contract':k,'seed':seed,
                'unit_id_pattern':'{contract}_u{zero_based_index}', 'cost_rule':'Each metered unit uses the marginal generation tariff of its existing bus supply contract.'}
    data['metadata']['scale']=2*len(N)+3*len(L)+k*len(G)
    prior=data['metadata'].get('generation_validation',{})
    data['unit_metering']['contract_generation_validation']=prior
    data['metadata']['generation_validation']={'dimensions':{'buses':len(N),'lines':len(L),'generator_contracts':len(G),'generators':len(G)*k,'objective_generators':len(data['sets']['objective_generators'])*k},
                'decision_variable_count':data['metadata']['scale']}
    return k


def device_limits(data):
    # Allocate the nonnegative gaps between consecutive MW thresholds, using
    # separate draws for each gap. A device's initial output, available range
    # and upward/downward headroom can therefore vary independently of its
    # neighbor's. The order and aggregate of every physical threshold survive.
    a=data['generator'];cfg=data['unit_metering'];k=cfg['units_per_contract'];G=len(data['sets']['generators']);rng=np.random.default_rng(cfg['seed'])
    if type(k)!=int or k<1:raise ValueError('Positive integer unit count required')
    lb=np.array(a['lower']);ub=np.array(a['upper']);p=np.array(a['parent_generation']);up=np.array(a['ramp_up']);down=np.array(a['ramp_down'])
    coarse=np.stack((np.zeros(G),lb,ub,p,p+up,p-down),axis=1);order=np.argsort(coarse,axis=1,kind='stable');cuts=np.take_along_axis(coarse,order,axis=1)
    vals=np.zeros((G,k,6))
    for j in range(5):
        fractions=rng.uniform(.4,1.6,(G,k));fractions/=fractions.sum(axis=1,keepdims=True)
        vals[:,:,j+1]=vals[:,:,j]+(cuts[:,j+1]-cuts[:,j])[:,None]*fractions
    level=np.take_along_axis(vals,np.broadcast_to(np.argsort(order,axis=1)[:,None,:],vals.shape),axis=2)
    level-=level[:,:,0,None].copy()
    lo=np.maximum.reduce((level[:,:,0],level[:,:,1],level[:,:,5]));hi=np.minimum(level[:,:,2],level[:,:,4])
    if np.any(lo>hi+1e-10) or np.max(abs(level.sum(axis=1)-coarse))>2e-8:raise ValueError('Invalid aggregate generator operating envelope')
    return level,lo,hi


def supply_core(data,core):
    base,vs=core.build(data,core.validate(data));base.Params.OutputFlag=0;names=base.getAttr('VarName');look={k:i for i,k in enumerate(names)}
    ids=np.array([look['p['+g+']'] for g in data['sets']['generators']]);mask=np.ones(len(names),bool);mask[ids]=False
    return base,ids,mask


def unit_names(data,base,mask):
    k=data['unit_metering']['units_per_contract'];src=base.getAttr('VarName')
    for name,included in zip(src,mask):
        if included:yield name
    for g in data['sets']['generators']:
        for j in range(k):yield f'p[{g}_u{j}]'


def dispatch_audit(data,base,ids,mask,level,static,output):
    if not np.isfinite(output).all() or not np.isfinite(static).all():raise ValueError('Nonnumeric metering values')
    point=np.empty(mask.size);point[mask]=static;point[ids]=output.sum(axis=1)
    r=base.getA()@point-base.getAttr('RHS');sense=np.array(base.getAttr('Sense'))
    rows=float(np.max(np.where(sense=='=',abs(r),np.where(sense=='<',r,-r)),initial=0))
    integer=point[np.array(base.getAttr('VType'))!='C']
    checks={'network_rows_and_aggregate_unit_rows':rows,'bounds':float(max(0,np.max(base.getAttr('LB')-point),np.max(point-base.getAttr('UB')),-output.min())),
        'switch_integrality':float(np.max(abs(integer-np.rint(integer)),initial=0)),
        'unit_generation_lower':float(np.max(level[:,:,1]-output,initial=0)),'unit_generation_upper':float(np.max(output-level[:,:,2],initial=0)),
        'unit_upward_ramp':float(np.max(output-level[:,:,4],initial=0)),'unit_downward_ramp':float(np.max(level[:,:,5]-output,initial=0))}
    counts={'variables':int(mask.sum()+output.size),'constraints':int(base.NumConstrs+4*(output.size-ids.size))}
    return dict(passed=max(checks.values())<=1e-5,violations=checks,source_model=counts,objective_recomputed=float(base.ObjCon+np.dot(base.getAttr('Obj'),point)))


def solve_devices(data,core,warm=None,budget=3600):
    import gurobipy as gp
    deadline=time.monotonic()+budget;m,ids,mask=supply_core(data,core);level,lo,hi=device_limits(data);G,k=lo.shape;all_names=m.getAttr('VarName');names=list(unit_names(data,m,mask));base=m.copy()
    if warm is None:
        m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);m.optimize()
        if not m.SolCount:raise ValueError('No supply-network incumbent')
        old=np.array(m.getAttr('X'));lower=m.ObjBound;obj=m.ObjVal
    else:
        if warm['variable_names']!=all_names:raise ValueError('Inverse calibration changed the contract coordinates')
        old=np.asarray(warm['values']);lower=warm['bound'];obj=warm['objective']
    # Any total feasible MW dispatch in the source envelope has a metered
    # allocation, since the sum of independent closed intervals is an interval.
    cap=(hi-lo).sum(axis=1);frac=np.divide(old[ids]-lo.sum(axis=1),cap,out=np.zeros(G),where=cap>1e-12)
    seed=lo+np.clip(frac,0,1)[:,None]*(hi-lo)
    witness=dispatch_audit(data,base,ids,mask,level,old[mask],seed)
    if not witness['passed'] or abs(witness['objective_recomputed']-obj)>1e-4:raise ValueError(witness)
    root=m.getVars()
    for v,x in zip(root,old):v.Start=x
    units=m.addMVar(G*k,lb=lo.ravel(),ub=hi.ravel(),name='metered_dispatch');units.Start=seed.ravel()
    A=sparse.csr_matrix((np.ones(G*k),np.arange(G*k,dtype='int32'),np.arange(0,(G+1)*k,k,dtype='int32')),shape=(G,G*k))
    m.addConstr(A@units==gp.MVar.fromlist([root[i] for i in ids]))
    m.update();m.Params.BestObjStop=obj+1e-7+1e-10*abs(obj);m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2)
    # The source entry subclasses gp.Model and resets the time parameter inside
    # optimize. Its original native base honors the remaining whole-case limit.
    native=gp.Model
    if 'CurrentBudgetModel' in native.__name__:native=native.__bases__[0]
    native.optimize(m)
    if not m.SolCount:raise ValueError('No dispatch for the expanded bus network')
    st=np.array(m.getAttr('X',root))[mask];out=units.X.reshape(G,k);a=dispatch_audit(data,base,ids,mask,level,st,out)
    if not a['passed'] or abs(a['objective_recomputed']-m.ObjVal)>1e-4:raise ValueError(a)
    lower=max(lower,m.ObjBound);gap=max(0,m.ObjVal-lower)/max(1,abs(m.ObjVal))
    ans=dict(status='optimal' if gap<=1e-10 else 'feasible_not_proven_optimal',objective=m.ObjVal,objective_value=m.ObjVal,best_bound=lower,certified_relative_gap=gap,native_status=m.Status,native_seconds=m.Runtime,
             solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':a['source_model']},variable_names=names,values=np.concatenate((st,out.ravel())).tolist(),validation=a,inverse_witness_validation=witness)
    m.dispose();base.dispose();return ans


def check_submission(data,sub,core,ctx=None):
    try:
        base,ids,mask=supply_core(data,core);levels,lo,hi=device_limits(data);names=list(unit_names(data,base,mask))
        key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values')
        if key in sub:raw=sub[key]
        else:raw=sub['values'] if sub['variable_names']==names else dict(zip(sub['variable_names'],sub['values'],strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(raw,dict) and any(k not in raw for k in names[:5]))):
            from field_alignment import align_variable_values
            raw=align_variable_values(ctx,names,raw,key)
        if len(raw)!=len(names):raise ValueError('Wrong operating-point variable count')
        vec=np.fromiter((raw[k] for k in names),dtype=float,count=len(names)) if isinstance(raw,dict) else np.asarray(raw,dtype=float)
        ns=int(mask.sum());report=dispatch_audit(data,base,ids,mask,levels,vec[:ns],vec[ns:].reshape(lo.shape))
        for key in ('objective','objective_value'):
            if key in sub and (not math.isfinite(sub[key]) or abs(sub[key]-report['objective_recomputed'])>1e-5+1e-10*abs(sub[key])):raise ValueError('Wrong generation and unserved demand cost')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,vec.tolist()))
        base.dispose();return report
    except (KeyError,ValueError,TypeError,IndexError,OverflowError) as ex:return {'passed':False,'violation':str(ex)}
