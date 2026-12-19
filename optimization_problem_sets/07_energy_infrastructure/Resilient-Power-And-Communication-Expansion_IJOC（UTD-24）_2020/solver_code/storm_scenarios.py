import math
import time
import numpy as np
from scipy import sparse


def weather_states(data,n,seed):
    edges=data['distribution']['edges'];sc=data['scenarios'];support=1<<len(edges)
    if not 2<=n<=support:raise ValueError('Requested distinct weather states exceed this topology')
    rng=np.random.default_rng(seed);extra=rng.choice(np.arange(1,support-1),size=n-2,replace=False)
    masks=[0,support-1,*extra.tolist()]
    data['damage']={s:[e for j,e in enumerate(edges) if bits&(1<<j)] for s,bits in zip(sc,masks,strict=True)}
    data['weather_contingencies']={'encoding':'distinct_distribution_weather_v1','distinct_weather_states':n,'scenario_scope':'Distribution-line weather availability, shared investments and local emergency generation at the same buses.'}


def weather_base(raw,core,damage=None):
    one=dict(raw);one['scenarios']=[raw['scenarios'][0]];one['damage']={one['scenarios'][0]:list(damage or [])}
    d=core.validate_instance(one);m,V=core.build_model(d);m.Params.OutputFlag=0;m.update()
    if m.NumQConstrs:raise ValueError('This matrix replay requires a network without transformer phase-sharing quadratics')
    st=sum(len(V[k]) for k in ('w_x','w_t','w_h','w_u'));return d,m,V,st


def weather_names(raw,m,st):
    names=m.getAttr('VarName');S=len(raw['scenarios'])
    for x in names[:st]:yield x
    families={}
    for x in names[st:]:
        tag,id=x.rsplit('_',1);families[tag]=families.get(tag,0)+1
    for tag,width in families.items():
        for j in range(S*width):yield tag+'_'+str(j+1)


def weather_layout(m,st):
    groups=[];names=m.getAttr('VarName');start=st
    while start<len(names):
        family=names[start].rsplit('_',1)[0];end=start+1
        while end<len(names) and names[end].rsplit('_',1)[0]==family:end+=1
        groups.append(slice(start-st,end-st));start=end
    return groups


def weather_witness(raw,d,m,V,st):
    count=len(raw['scenarios']);sc=d['S'][0];point=np.zeros((count,m.NumVars));assets=raw['assets'];known=set(assets['existing_edges']);we=set(d['E'])
    for l,var in V['w_u'].items():point[:,var.index]=1
    for family in ('u','gamma','v','f'):
        for key,var in V[family].items():point[:,var.index]=1
    for family,quantity in [('gp','demand_p'),('gq','demand_q'),('dp','demand_p'),('dq','demand_q')]:
        for (s,i,k),var in V[family].items():
            b=d['gen_bus'][i] if family in ('gp','gq') else i
            point[:,var.index]=d[quantity][b,k]
    for e in d['all_edges']:
        live=np.fromiter((int(e in known and e not in raw['damage'][s]) for s in raw['scenarios']),dtype=int,count=count)
        point[:,V['x'][sc,e].index]=live
        if e in we:
            point[:,V['z'][sc,e].index]=live
            point[:,V['y'][sc,e].index]=live
    return point[0,:st].copy(),point[:,st:].copy()


def weather_audit(raw,d,m,V,st,first,oper):
    scenarios=raw['scenarios'];S=len(scenarios);names=m.getAttr('ConstrName');steady=[i for i,n in enumerate(names) if not n.startswith('Existing_undamaged_edge_fixings[')]
    E=d['all_edges'];sc=d['S'][0];existing=set(raw['assets']['existing_edges']);exists=np.array([e in existing for e in E])
    x=np.array([V['x'][sc,e].index-st for e in E]);h=np.array([V['h'][sc,e].index-st for e in E])
    rel=m.getA()[steady];sense=np.array(m.getAttr('Sense'))[steady];rhs=np.array(m.getAttr('RHS'))[steady]
    lb=np.array(m.getAttr('LB'));ub=np.array(m.getAttr('UB'));integer=np.array(m.getAttr('VType'))!='C';err={'all_static_rows':0.,'bounds':0.,'integrality':0.,'undamaged_availability':0.,'weather_hardening':0.};total=0
    for j in range(0,S,48):
        sl=slice(j,min(j+48,S));a=oper[sl];p=np.column_stack((np.broadcast_to(first,(a.shape[0],st)),a))
        if not np.isfinite(p).all():raise ValueError('Nonfinite scenario decision')
        res=rel@p.T-rhs[:,None]
        err['all_static_rows']=max(err['all_static_rows'],float(np.max(np.where(sense[:,None]=='=',abs(res),np.where(sense[:,None]=='<',res,-res)),initial=0)))
        err['bounds']=max(err['bounds'],float(np.max(lb-p,initial=0)),float(np.max(p-ub,initial=0)))
        z=p[:,integer];err['integrality']=max(err['integrality'],float(np.max(abs(z-np.rint(z)),initial=0)))
        dmg=np.array([[e in raw['damage'][s] for e in E] for s in scenarios[sl]])
        una=exists[None,:]&~dmg;err['undamaged_availability']=max(err['undamaged_availability'],float(np.max(abs(a[:,x]-1)*una,initial=0)))
        err['weather_hardening']=max(err['weather_hardening'],float(np.max(abs(a[:,x]-a[:,h])*dmg,initial=0)))
        total+=len(steady)*a.shape[0]+int(una.sum()+dmg.sum())
    counts={'variables':int(first.size+oper.size),'constraints':total}
    return {'passed':max(err.values())<=1e-5,'violations':err,'source_model':counts,'objective_recomputed':float(np.dot(m.getAttr('Obj')[:st],first)+m.ObjCon)}


def weather_native(raw,core,budget=3600):
    if raw.get('weather_dispatch_encoding')=='independent_phase_box_v1':
        import storm_scenarios,weather_dispatch
        return weather_dispatch.solve(raw,core,storm_scenarios,budget)

    import gurobipy as gp
    deadline=time.monotonic()+budget;d,base,V,st=weather_base(raw,core);S=len(raw['scenarios'])
    f,rec=weather_witness(raw,d,base,V,st);audit=weather_audit(raw,d,base,V,st,f,rec)
    if not audit['passed']:raise ValueError(audit)
    # Solving one full original weather state relaxes the joint problem:
    # investing sufficiently for all states must also suffice in this state.
    worst=max(raw['scenarios'],key=lambda s:len(raw['damage'][s]));_,lower,V0,_=weather_base(raw,core,raw['damage'][worst])
    ix=raw['scenarios'].index(worst)
    for v,z in zip(lower.getVars(),np.concatenate((f,rec[ix]))):v.Start=z
    lower.Params.TimeLimit=max(.01,min(60.,deadline-time.monotonic()-2));lower.Params.MIPGap=1e-9;lower.optimize()
    bound=float(lower.ObjBound);relax={'variables':lower.NumVars,'constraints':lower.NumConstrs,'native_status':lower.Status,'lower_bound':bound,'native_seconds':lower.Runtime};lower.dispose()
    # Optimize the shared-investment master with all original recourse
    # variables. The original network rows deferred here are verified below
    # on every scenario and every primal coordinate. A feasible incumbent
    # matching this relaxation's bound proves global optimality.
    m=gp.Model('integrated_weather_recourse_master');m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9
    lb,ub,types,obj=(np.array(base.getAttr(attr)) for attr in ('LB','UB','VType','Obj'))
    cols=st+rec.size
    full=m.addMVar(cols,lb=np.concatenate((lb[:st],np.tile(lb[st:],S))),ub=np.concatenate((ub[:st],np.tile(ub[st:],S))),vtype=np.concatenate((types[:st],np.tile(types[st:],S))),name='operation')
    full.Start=np.concatenate((f,rec.ravel()));m.setObjective(obj[:st]@full[:st],gp.GRB.MINIMIZE)
    if math.isfinite(bound) and abs(bound)<1e90:m.addConstr(obj[:st]@full[:st]>=bound-1e-8)
    row_names=base.getAttr('ConstrName');chosen=[i for i,n in enumerate(row_names) if n.startswith(('Investment_links_','Real_power_balance[','Reactive_power_balance[','Critical_real_load_service[','Critical_reactive_load_service[','Real_generation_bounds[','Reactive_generation_upper_bound[','Real_delivered_load_bounds[','Reactive_delivered_load_bounds['))]
    A=base.getA()[chosen];sense=np.array(base.getAttr('Sense'))[chosen];rhs=np.array(base.getAttr('RHS'))[chosen]
    common=sparse.vstack([A[:,:st]]*S,format='csr');block=sparse.kron(sparse.eye(S,format='csr'),A[:,st:],format='csr');matrix=sparse.hstack((common,block),format='csr')
    m.addMConstr(matrix,full,np.tile(sense,S),np.tile(rhs,S));del common,block,matrix
    m.update();m.Params.TimeLimit=max(.01,deadline-time.monotonic()-3);m.Params.BestObjStop=audit['objective_recomputed']+1e-8;m.optimize()
    if not m.SolCount:raise ValueError('No feasible native investment/dispatch master')
    candidate=full.X;tested=weather_audit(raw,d,base,V,st,candidate[:st],candidate[st:].reshape(rec.shape))
    if tested['passed'] and tested['objective_recomputed']<=audit['objective_recomputed']+1e-8:
        f=candidate[:st];rec=candidate[st:].reshape(rec.shape);audit=tested
    bound=max(bound,m.ObjBound);objective=audit['objective_recomputed'];gap=max(0.,objective-bound)/max(1,abs(objective))
    groups=weather_layout(base,st);output=np.concatenate([f]+[rec[:,sl].ravel() for sl in groups]).tolist();names=list(weather_names(raw,base,st))
    ans=dict(status='optimal' if gap<1e-8 else 'feasible_not_proven_optimal',objective=objective,objective_value=objective,best_bound=bound,certified_relative_gap=gap,native_status=m.Status,native_seconds=m.Runtime,
            solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':audit['source_model'],'single_weather_relaxation':relax,'deferred_rows_checked_on_full_primal':True},
            variable_names=names,values=output,validation=audit)
    m.dispose();base.dispose();return ans


def check_submission(raw,sub,core,ctx=None):
    if raw.get('weather_dispatch_encoding')=='independent_phase_box_v1' and isinstance(sub.get('decision_values'),dict) and sub['decision_values'].get('encoding')=='weather_dispatch_columns_v1':
        import storm_scenarios,weather_dispatch
        return weather_dispatch.check(raw,sub,core,storm_scenarios)

    try:
        d,m,V,st=weather_base(raw,core);S=len(raw['scenarios']);names=list(weather_names(raw,m,st));key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values')
        if key in sub:vals=sub[key]
        else:vals=sub['values'] if sub['variable_names']==names else dict(zip(sub['variable_names'],sub['values'],strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(vals,dict) and any(k not in vals for k in names[:5]))):
            from field_alignment import align_variable_values
            vals=align_variable_values(ctx,names,vals,key)
        if len(vals)!=len(names):raise ValueError('Wrong number of shared and scenario variables')
        point=np.fromiter((vals[n] for n in names),dtype=float,count=len(names)) if isinstance(vals,dict) else np.asarray(vals,dtype=float)
        rec=np.empty((S,m.NumVars-st));j=st
        for sl in weather_layout(m,st):
            n=S*(sl.stop-sl.start);rec[:,sl]=point[j:j+n].reshape(S,-1);j+=n
        audit=weather_audit(raw,d,m,V,st,point[:st],rec)
        for key in ('objective','objective_value'):
            if key in sub and (not math.isfinite(sub[key]) or abs(sub[key]-audit['objective_recomputed'])>1e-5):raise ValueError('Wrong original investment cost')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,point.tolist()))
        m.dispose();return audit
    except (KeyError,IndexError,ValueError,TypeError,OverflowError) as ex:return {'passed':False,'violation':str(ex)}
