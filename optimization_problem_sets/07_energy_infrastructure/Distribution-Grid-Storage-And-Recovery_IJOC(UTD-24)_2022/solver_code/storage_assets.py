"""Metered storage converters on one stochastic distribution grid."""
import base64
import copy
import json
import math
import zlib
import numpy as np


def compact(value):
    return json.dumps(value,ensure_ascii=True,separators=(',',':'),allow_nan=False)


def catalogue(grid, units):
    if type(units)!=int or not 2<=units<=512:
        raise ValueError('Choose two through 512 installed modules per storage location')
    rng=np.random.default_rng(grid['metadata']['seed']);sites=grid['index_sets']['B']
    membership={b:i for i,group in grid['index_sets']['B_i'].items() for b in group}
    field={}
    for b in sites:
        weights=rng.uniform(.76,1.24,units);weights/=weights.sum()
        field[b]=[dict(id=f'{b}/module-{i+1}',bus=membership[b],share=float(x)) for i,x in enumerate(weights)]
    return dict(storage_grid_encoding='metered_storage_sites_v1',metadata=dict(grid['metadata']),grid=grid,installed_modules=field,
                ordering='Original history_tree order, then increasing in-history time, original storage-site order, and installed module list order')


def layout(d):
    grid=d['grid'];groups=d['installed_modules'];s=grid['index_sets'];B=s['B'];membership={b:i for i,bs in s['B_i'].items() for b in bs}
    if set(groups)!=set(B):raise ValueError('Installed storage catalogue omits a site')
    width=len(groups[B[0]]);assets=[a for b in B for a in groups[b]]
    if width<2 or len({a['id'] for a in assets})!=len(assets) or any(len(groups[b])!=width or any(a['bus']!=membership[b] for a in groups[b]) for b in B):
        raise ValueError('Storage sources require unique metered device IDs and their actual station')
    share=np.asarray([[a['share'] for a in groups[b]] for b in B],dtype=float)
    if not np.isfinite(share).all() or np.min(share)<=0 or max(abs(share.sum(1)-1))>1e-12:raise ValueError('Invalid installed module ratings')
    nodes=grid['history_tree'];H=len(nodes);end=grid['T'];periods=[(j,n['id'],t) for j,n in enumerate(nodes) for t in range(n['start'],end+1)]
    return grid, B, share, nodes, periods


def dimensions(d):
    g,B,w,nodes,periods=layout(d);s=g['index_sets'];H,K=len(nodes),len(periods);b=w.size
    G,N,E=len(s['G']),len(s['N']),len(s['E'])
    return dict(variables=2*H*b+(H-1)*G+K*(2*G+4*b+2*E+5*N),
                constraints_lower_bound=K*(5*b+2*N+3*G+2*E))


def real_controls(d):
    g,B,w,nodes,periods=layout(d);s=g['index_sets']
    positive=[i for j,i in enumerate(s['N']) if min(g['demand']['dq'][j])>0 and s['B_i'][i]]
    if max(g['voltage_bounds']['lower'].values())>1 or min(g['voltage_bounds']['upper'].values())<1:
        raise ValueError('Shared flat-voltage certificate unavailable')
    for f in ('sp','sq'):
        if max(g['generation_bounds'][f+'_lower'].values())>0 or min(g['generation_bounds'][f+'_upper'].values())<0:raise ValueError('Zero generation must be available')
    if max(g['ramp_bounds']['down'].values())>0 or min(g['ramp_bounds']['up'].values())<0:raise ValueError('Zero ramp must be permitted')
    if min(g['probabilities']['waiting'])<=0 or min(g['probabilities']['scenario'].values())<=0:raise ValueError('A listed contingency has zero probability')
    if any(min(p['beta'] for p in g['efficiency_pieces'][b])<0 or g['battery']['apparent_power'][b]<=0 for b in B):raise ValueError('Storage certificate requires positive rating and zero active flow')
    good=sum(len(s['B_i'][i]) for i in positive);pairs=w.shape[1]//2
    # Set positive installed capacities, zero active discharge, initial energy
    # and flat bus voltages. At each loaded site the two converters supply a
    # small positive portion of actual VAR demand, covered otherwise by native
    # load adjustment. Move an independent +/- delta across every disjoint pair
    # without changing injections, inventory, cost or any other scenario.
    return dict(direct_variables_lower_bound=good*pairs*len(periods),loaded_sites=good,positive_history_periods=len(periods),
                independent_pairs_per_loaded_site=pairs)


def original_input(d):
    g,B,weights,nodes,periods=layout(d);o=copy.deepcopy(g);s=o['index_sets'];bs={};eff={};investment={};pieces={}
    battery={k:{} for k in g['battery']};s['B']=[]
    for j,b in enumerate(B):
        bs[b]=[a['id'] for a in d['installed_modules'][b]]
        s['B'].extend(bs[b])
        for i,id in enumerate(bs[b]):
            weight=float(weights[j,i]);investment[id]=g['costs']['investment'][b];pieces[id]=g['index_sets']['L_b'][b]
            for f in battery:battery[f][id]=g['battery'][f][b]*weight
            eff[id]=[dict(row,beta=weight*row['beta']) for row in g['efficiency_pieces'][b]]
    s['L_b']=pieces;s['B_i']={i:[id for b in grp for id in bs[b]] for i,grp in s['B_i'].items()}
    o['efficiency_pieces']=eff;o['battery']=battery;o['costs']['investment']=investment
    return o


def encoded(matrix):
    a=np.ascontiguousarray(matrix,dtype='<f8')
    return dict(encoding='f64le_zlib_base64',shape=list(a.shape),data=base64.b64encode(zlib.compress(a.tobytes(),6)).decode('ascii'))


def expand_bytes(text,maximum):
    obj=zlib.decompressobj();result=obj.decompress(base64.b64decode(text,validate=True),maximum+1)
    if not obj.eof or obj.unused_data or len(result)>maximum:raise ValueError('Compressed control field exceeds its declared size or has trailing data')
    return result


def matrix(obj,shape):
    if isinstance(obj,dict):
        if obj.get('shape')!=list(shape) or obj.get('encoding')!='f64le_zlib_base64':raise ValueError('Wrong storage array dimensions or encoding')
        raw=expand_bytes(obj['data'],8*math.prod(shape));a=np.frombuffer(raw,'<f8').reshape(shape)
    else:a=np.asarray(obj,dtype=float)
    if a.shape!=shape or not np.isfinite(a).all():raise ValueError('Incomplete or nonfinite physical control matrix')
    return a


def keys_for(B,nodes,periods):
    hdr=[(n['id'],n['start']-1) for n in nodes]
    def key(h,b,t=None):return f'[{h},{compact(b)}'+(']' if t is None else f',{t}]')
    at=[[key(h,b,t) for b in B] for j,h,t in periods]
    entry=[[key(h,b,t) for b in B] for h,t in hdr]
    inv=[[key(h,b) for b in B] for h,t in hdr]
    return dict(u=inv,entering_inventory=entry,w=at,y=at,zp=at,zq=at)


def select(values,keys):
    return np.asarray([[values[k] for k in row] for row in keys],dtype=float)


def solution(d,native):
    g,B,weights,nodes,periods=layout(d);v=native['variables'];keys=keys_for(B,nodes,periods)
    q=select(v['zq'],keys['zq'])[:,:,None]*weights
    schedule=dict(encoding='zlib_json_base64',data=base64.b64encode(zlib.compress(compact(v).encode(),6)).decode('ascii'))
    md=native['solver_metadata'];m=md['actual_counts'];aux=md['incumbent_verification']['counts_checked'];raw=md.get('objective_bound_original_units');obj=native['objective_value']
    numcols=m['variables']+aux['auxiliary_variables'];numq=m['quadratic_constraints']+aux['auxiliary_quadratic_rows']
    status=native['status']
    # Some numerical SOCP modes report a dual objective just above the primal;
    # that value is not used as a rigorous global lower bound.
    bound=raw if type(raw) in (int,float) and math.isfinite(raw) and raw<=obj else None
    return dict(instance_id=d['metadata']['instance_id'],status=status,native_status=md.get('raw_status'),objective_value=obj,best_bound=bound,
                certified_relative_gap=None if bound is None else (obj-bound)/max(1e-10,abs(obj)),native_seconds=native.get('runtime_seconds'),
                decision_values=dict(encoding='metered_storage_dispatch_v1',site_schedule=schedule,inverter_reactive=encoded(q),other_device_fields={}),
                solver_metadata=dict(actual_counts=dict(variables=numcols,constraints=m['linear_constraints']+numq,
                         linear_constraints=m['linear_constraints'],quadratic_constraints=numq),
                    station_projection_before_cost_epigraphs=m,checked_native_cost_epigraphs=aux,
                    source_model=dimensions(d),raw_status=md.get('raw_status'),selected_mode=md.get('selected_mode'),
                    source_to_native='Exact proportional-site projection of the original full-history SOCP using positive device scales, the triangle inequality and a feasible proportional lift.',
                    original_cone_solver_bound=raw,physical_switch_certificate=real_controls(d)))


def check(d,sol,reference_check,expanded=False):
    try:
        g,B,weight,nodes,periods=layout(d);z=sol['decision_values']
        if z['encoding']!='metered_storage_dispatch_v1':raise ValueError('Unknown dispatch submission')
        schedule=z['site_schedule'];keys=keys_for(B,nodes,periods)
        if schedule.get('encoding')=='zlib_json_base64':
            s=g['index_sets'];limit=256*(len(periods)*(2*len(s['G'])+4*len(B)+2*len(s['E'])+5*len(s['N']))+len(nodes)*(len(s['G'])+2*len(B)))
            v=json.loads(expand_bytes(schedule['data'],limit))
        else:v=copy.deepcopy(schedule)
        fields=z.get('other_device_fields',{})
        if not isinstance(fields,dict) or set(fields)-{'u','w','entering_inventory','y','zp'}:raise ValueError('Unexpected individual storage field')
        n=len(B);units=weight.shape[1];arrays={};raw=({field:dict(vals) for field,vals in v.items() if field not in {'u','w','y','zp','zq'}} if expanded else None)
        for field,group in keys.items():
            fam='w' if field=='entering_inventory' else field
            lookup=z['inverter_reactive'] if field=='zq' else fields.get(field)
            a=matrix(lookup,(len(group),n,units)) if lookup is not None else select(v[fam],group)[:,:,None]*weight
            arrays[field]=a
            if lookup is not None:
                for rownames,sums in zip(group,a.sum(2)):
                    for key,value in zip(rownames,sums):v[fam][key]=float(value)
            if expanded:
                names=[[a['id'] for a in d['installed_modules'][b]] for b in B]
                out=raw.setdefault(fam,{})
                for rownames,vec in zip(group,a):
                    for j,key in enumerate(rownames):
                        idx=json.loads(key)
                        for id,value in zip(names[j],vec[j]):
                            idx[1]=id;out[compact(idx)]=float(value)
        energy,cap,initial=(np.asarray([g['battery'][f][b] for b in B])[:,None]*weight for f in ('energy','apparent_power','initial_inventory'))
        u,w,y,p,q=(arrays[k] for k in ('u','w','y','zp','zq'));entry=arrays['entering_inventory'];worst=0.
        def record(value):
            nonlocal worst
            worst=max(worst,float(np.max(value,initial=0.)))
        record(-u);record(u-cap);record(abs(u-u[0]));record(abs(initial-entry[0]));record(-w);record(w-energy)
        lookup={(h,t):i for i,(_,h,t) in enumerate(periods)}
        parent=[lookup[n['parent_id'],n['start']-1] for n in nodes[1:]]
        record(abs(entry[1:]-w[parent]))
        for begin in range(0,len(periods),256):
            end=min(len(periods),begin+256);ev=periods[begin:end];ts=np.asarray([t-1 for _,_,t in ev]);parents=np.asarray([j for j,_,_ in ev])
            previous=np.stack([entry[j] if t==nodes[j]['start'] else w[lookup[h,t-1]] for j,h,t in ev])
            sl=slice(begin,end);dt=np.asarray(g['period_duration'])[ts,None,None]
            record(abs(w[sl]-previous+y[sl]*dt));record(np.hypot(p[sl],q[sl])-u[0])
            for j,b in enumerate(B):
                for piece in g['efficiency_pieces'][b]:
                    record(p[sl,j]-piece['alpha']*y[sl,j]-piece['beta']*weight[j])
        if expanded:return raw
        if worst>1e-6:return dict(passed=False,maximum_device_violation=worst)
        obj=sol.get('objective_value')
        if obj is not None and (type(obj) not in (int,float) or not math.isfinite(obj)):raise ValueError('Invalid objective')
        network=reference_check(g,values=v,objective=obj,tolerance=1e-6)
        return dict(passed=bool(network['passed']),maximum_device_violation=worst,original_station_and_network_replay=network,
                    source_model=dimensions(d),physical_inverter_decisions=len(periods)*n*units)
    except (KeyError,ValueError,TypeError,IndexError,OverflowError,zlib.error) as exc:
        if expanded:raise
        return dict(passed=False,violation=str(exc))
