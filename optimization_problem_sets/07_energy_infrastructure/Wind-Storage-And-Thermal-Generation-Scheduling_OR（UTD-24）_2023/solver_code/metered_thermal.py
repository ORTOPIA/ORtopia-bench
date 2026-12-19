"""Customer-sited micro-CHP machines attached to the same connected wind and storage grid."""
import copy
import math
import time
import numpy as np


def commissioning(d,n,seed):
    G=d['sets']['G'];original=list(G);g=len(original);th=d['thermal'];ini=d['initial'];rng=np.random.default_rng(seed)
    if n<=g:raise ValueError('Requested total must exceed the existing generator count')
    parent=np.r_[np.arange(g),rng.integers(0,g,n-g)];rating=np.r_[np.ones(g),rng.uniform(.0008,.015,n-g)]
    bus={q:b for b,qs in d['incidence']['G_by_bus'].items() for q in qs}
    names=original+[f'CHP_{k+1:06d}' for k in range(n-g)]
    for k in range(g,n):d['incidence']['G_by_bus'][bus[original[parent[k]]]].append(names[k])
    d['sets']['G']=names
    for key,values in th.items():
        z=np.asarray(values)[parent]
        if key not in ('minimum_up_time','minimum_down_time'):z=z*(rating[:,None] if z.ndim==2 else rating)
        th[key]=z.tolist()
    ini['commitment']=np.asarray(ini['commitment'])[parent].tolist()
    ini['thermal_output']=(np.asarray(ini['thermal_output'])[parent]*rating).tolist()
    for key in ('startup_history','shutdown_history'):
        ini[key]={name:ini[key][original[j]] for name,j in zip(names,parent)}
    d['thermal_dispatch_encoding']='metered_chp_devices_v1'
    d['commissioning_catalogue']={'prototype_count':g,'prototype_indices':parent.tolist(),'ratings':rating.tolist(),
        'definition':'Each explicitly registered generator is one metered thermal device attached to a physical bus. A prototype and rating describe commissioning characteristics. All commitments, outputs and original heat-rate weights remain individually editable.'}
    return d


def dimensions(d):
    s=d['sets'];H=d['horizon']['H'];g,i,w,p,l,b=(len(s[k]) for k in ('G','I','W','P','L','B'))
    return dict(variables=H*(4*g+g*i+2*w+3*p+l+3*b),constraints=H*(9*g+w+5*p+3*l+1+3*b))


def dispatch_box(d):
    th=d['thermal'];ini=d['initial'];x=np.asarray(ini['commitment']);p=np.asarray(ini['thermal_output'])
    low=np.maximum(th['minimum_output'],p-np.asarray(th['ramp_down']));high=np.minimum(th['maximum_output'],p+np.where(x,np.asarray(th['ramp_up']),np.asarray(th['startup_ramp'])))
    # With all units on, the same interior operating point is available in each
    # hour. Independent disturbances are limited by both adjacent ramp equations.
    width=np.minimum.reduce((high-low,np.asarray(th['ramp_up']),np.asarray(th['ramp_down'])))
    if any(any(v) for v in ini['startup_history'].values()) or any(any(v) for v in ini['shutdown_history'].values()):raise ValueError('Initial residual-duration obligations require separate verification')
    if np.min(width)<=1e-9:raise ValueError('Some devices lack a positive dispatch interval')
    return len(width)*d['horizon']['H'],float(np.min(width)/4)


def aggregate(d):
    cat=d['commissioning_catalogue'];g=cat['prototype_count'];ids=np.asarray(cat['prototype_indices']);r=np.asarray(cat['ratings'])
    weights=np.bincount(ids,weights=r,minlength=g);out={k:copy.deepcopy(v) for k,v in d.items() if k not in ('thermal','initial','commissioning_catalogue','incidence','sets','thermal_dispatch_encoding')}
    s=d['sets'];original=s['G'][:g];out['sets']={**s,'G':original};groups=set(original)
    out['incidence']={**d['incidence'],'G_by_bus':{b:[n for n in ns if n in groups] for b,ns in d['incidence']['G_by_bus'].items()}}
    th={};out['thermal']=th
    for name,row in d['thermal'].items():
        z=np.asarray(row[:g]);vals=z if name in ('minimum_up_time','minimum_down_time') else z*(weights[:,None] if z.ndim==2 else weights)
        th[name]=vals.tolist()
    ini=d['initial'];out['initial']={**ini,'commitment':ini['commitment'][:g],'thermal_output':(np.asarray(ini['thermal_output'][:g])*weights).tolist()}
    for key in ('startup_history','shutdown_history'):out['initial'][key]={n:ini[key][n] for n in original}
    return out,ids,r,weights


def check(d,sub):
    try:
        p=sub['decision_values'];s=d['sets'];H=d['horizon']['H'];dt=d['horizon']['delta_t'];th=d['thermal'];ini=d['initial'];G=s['G'];c=len(G)
        if p['encoding']!='metered_thermal_dispatch_v1':raise ValueError('Unexpected thermal dispatch encoding')
        maxviol=0.
        def take(*vectors):
            nonlocal maxviol
            for v in vectors:
                a=np.asarray(v)
                if not np.isfinite(a).all():raise ValueError('Nonfinite decision or residual')
                maxviol=max(maxviol,float(np.max(a,initial=0.)))
        def numeric(x,shape):
            z=np.asarray(x,dtype=float)
            if z.shape!=shape or not np.isfinite(z).all():raise ValueError('Wrong decision dimensions or nonfinite value')
            return z
        profiles=p['commitment_and_heat_profiles'];cat=d['commissioning_catalogue'];ng=cat['prototype_count'];ni=len(s['I'])
        if len(profiles)!=ng:raise ValueError('Missing generator profiles')
        controls=p['active_power'];over=p['individual_profile_overrides'];ids=np.asarray(cat['prototype_indices']);bus_index={b:j for j,b in enumerate(s['B'])};inc=d['incidence']
        lookup={q:i for i,q in enumerate(G)}
        if not set(over)<=set(G):raise ValueError('Unregistered generator override')
        bidx=np.empty(c,dtype=int)
        for bus,ns in inc['G_by_bus'].items():
            for q in ns:bidx[lookup[q]]=bus_index[bus]
        bus_power=np.zeros((len(bus_index),H));heat=0.
        if len(controls)!=c:raise ValueError('One output schedule is required per metered machine')
        for k in range(0,c,1024):
            ix=np.arange(k,min(k+1024,c));m=len(ix);rows=[over.get(G[j],profiles[ids[j]]) for j in ix]
            x,u,v=(numeric([z[key] for z in rows],(m,H)) for key in ('on','startup','shutdown'));w=numeric([z['weights'] for z in rows],(m,ni,H));pg=numeric(controls[k:k+m],(m,H))
            vals=lambda key:np.asarray(th[key][k:k+m])[:,None]
            initial_x=np.asarray(ini['commitment'][k:k+m]);initial_p=np.asarray(ini['thermal_output'][k:k+m])
            xp=np.column_stack((initial_x,x[:,:-1]));previous=np.column_stack((initial_p,pg[:,:-1]))
            take(-x,x-1,abs(x-np.rint(x)),-u,-v,-w,abs(x-xp-u+v),abs(w.sum(1)-x),
                 abs(pg-np.einsum('gi,git->gt',np.asarray(th['vertex_output'][k:k+m]),w)),
                 vals('minimum_output')*x-pg,pg-vals('maximum_output')*x,pg-previous-xp*vals('ramp_up')-(1-xp)*vals('startup_ramp'),
                 previous-pg-x*vals('ramp_down')-(1-x)*vals('shutdown_ramp'))
            for window,key,history,z,target in [('minimum_up_time','up','startup_history',u,x),('minimum_down_time','down','shutdown_history',v,1-x)]:
                win=np.asarray(th[window][k:k+m])
                for width in np.unique(win):
                    sel=np.flatnonzero(win==width);h=np.asarray([ini[history][G[ix[j]]] for j in sel],dtype=float)
                    full=np.column_stack((h,z[sel]));tot=np.cumsum(np.column_stack((np.zeros(len(sel)),full)),axis=1)
                    take(tot[:,width:]-tot[:,:-width]-target[sel])
            heat+=np.einsum('gi,git->',np.asarray(th['vertex_cost'][k:k+m]),w);np.add.at(bus_power,bidx[ix],pg)
        network=p['network'];grid={}
        for key,role in [('g','W'),('c','W'),('pc','P'),('pd','P'),('s','P'),('f','L'),('theta','B'),('ls','B'),('gs','B')]:grid[key]=numeric(network[key],(len(s[role]),H))
        n=grid;st=d['storage'];net=d['network'];axis=lambda store,key:np.asarray(store[key])[:,None]
        take(-n['g'],-n['c'],-n['pc'],-n['pd'],-n['ls'],-n['gs'],abs(n['g']+n['c']-d['wind']['available_power']))
        prev=np.column_stack((ini['storage_state'],n['s'][:,:-1]))
        take(abs(n['s']-prev-dt*(axis(st,'charging_efficiency')*n['pc']-n['pd']/axis(st,'discharging_efficiency'))),
             n['pc']-axis(st,'charging_capacity'),n['pd']-axis(st,'discharging_capacity'),axis(st,'minimum_state')-n['s'],n['s']-axis(st,'maximum_state'))
        sb=[bus_index[j] for j in net['start_bus']];eb=[bus_index[j] for j in net['end_bus']]
        take(abs(n['f']-axis(net,'susceptance')*(n['theta'][eb]-n['theta'][sb])),abs(n['f'])-axis(net,'flow_capacity'),abs(n['theta'][bus_index[net['reference_bus']]]))
        demand=np.zeros_like(bus_power);node=bus_power.copy();np.add.at(node,eb,n['f']);np.add.at(node,sb,-n['f'])
        for role,local in [('W',n['g']),('P',n['pd']-n['pc']),('D',np.asarray(d['loads']['demand']))]:
            axis_id={q:i for i,q in enumerate(s[role])}
            for b,ns in inc[role+'_by_bus'].items():
                idx=[axis_id[q] for q in ns]
                if idx:(demand if role=='D' else node)[bus_index[b]]+=local[idx].sum(0)
        take(n['ls']-demand,n['gs']-bus_power,abs(node+n['ls']-demand-n['gs']))
        obj=float(dt*(heat+d['penalties']['load_shedding']*n['ls'].sum()+d['penalties']['grid_shedding']*n['gs'].sum()))
        if 'objective_value' in sub:
            claimed=float(sub['objective_value'])
            if not math.isfinite(claimed) or abs(obj-claimed)>1e-5+1e-9*abs(obj):raise ValueError('Wrong thermal network objective')
        return dict(passed=maxviol<=1e-5,source_model=dimensions(d),maximum_original_violation=maxviol,objective_recomputed=obj,explicit_metered_controls=c*H)
    except (KeyError,ValueError,TypeError,IndexError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


def solve(d,core,budget):
    import gurobipy as gp
    start=time.monotonic();compact,ids,rating,weights=aggregate(d);ss,H,dt=core.validate(compact);m,V=core.build(compact,ss,H,dt);m.Params.OutputFlag=0
    try:
        m.Params.Threads=2;m.Params.TimeLimit=max(.01,budget-(time.monotonic()-start)-8);m.Params.MIPGap=.0001
        # The independently certified source-wide lower bound also applies to
        # this restricted master. A finite incumbent is a full-grid schedule.
        th=d['thermal'];pen=d['penalties'];net_cost=np.asarray(th['vertex_cost'])+min(0,pen['grid_shedding'])*np.asarray(th['vertex_output'])
        lower=float(dt*(H*np.minimum(0,net_cost.min(1)).sum()+min(0,pen['load_shedding'])*np.asarray(d['loads']['demand']).sum()))
        m.Params.BestObjStop=lower+1e-7;m.optimize()
        if not m.SolCount:raise RuntimeError('Shared electrical-grid master supplied no feasible commitment')
        T=range(1,H+1);profiles=[];powers=[]
        for gen in ss['G']:
            profiles.append(dict(on=[V['x'][gen,t].X for t in T],startup=[V['u'][gen,t].X for t in T],shutdown=[V['v'][gen,t].X for t in T],
                                 weights=[[V['w'][gen,vert,t].X for t in T] for vert in ss['I']]))
            powers.append([V['p'][gen,t].X for t in T])
        network={key:[[V[key][name,t].X for t in T] for name in ss[role]] for key,role in [('g','W'),('c','W'),('pc','P'),('pd','P'),('s','P'),('f','L'),('theta','B'),('ls','B'),('gs','B')]}
        controls=np.asarray(powers)[ids]*(rating/weights[ids])[:,None]
        dec=dict(encoding='metered_thermal_dispatch_v1',active_power=controls.tolist(),commitment_and_heat_profiles=profiles,individual_profile_overrides={},network=network)
        replay=check(d,dict(decision_values=dec));count,radius=dispatch_box(d)
        if not replay['passed'] or abs(replay['objective_recomputed']-m.ObjVal)>1e-5+abs(m.ObjVal)*1e-9:raise ValueError(replay)
        obj=replay['objective_recomputed'];return dict(status='optimal' if abs(obj-lower)<=1e-5 else 'feasible_not_proven_optimal',objective_value=obj,best_bound=lower,
            native_seconds=m.Runtime,native_status=m.Status,certified_relative_gap=max(0,obj-lower)/max(1,abs(obj)),decision_values=dec,validation=replay,
            solver_metadata=dict(actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),source_model=dimensions(d),independent_metered_outputs=count,
                minimum_common_interval_radius=radius,native_scope='Gurobi commitment and DC-network master groups similar devices during incumbent search. All physical generator schedules may be edited independently in the source and are checked individually with the original equations.'))
    finally:m.dispose()
