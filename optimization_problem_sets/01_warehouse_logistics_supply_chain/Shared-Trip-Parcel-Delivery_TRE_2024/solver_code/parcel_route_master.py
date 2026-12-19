"""Ordered vehicle-route columns and an independent physical route replay."""
import math
import time
import numpy as np


def generate_market(rng,size):
    # Each pair was booked at the same pickup zone. The two fleet endpoints are
    # distinct and equidistant from the corridor's parcel collection zones.
    coordinates={'D':(0,-4),'E':(0,4)}
    for x in range(1,16):coordinates['Z'+str(x)]=(x,0)
    metric={i:{j:math.ceil(math.dist(a,b)) for j,b in coordinates.items()} for i,a in coordinates.items()}
    o={};s={};k={};wit={};end_latest=0
    for j in range(size):
        vehicle=f'V{j+1}';zone='Z'+str(rng.randrange(1,16));pair=[f'C{2*j+1}',f'C{2*j+2}']
        for order in pair:o[order]={'node':zone,'ready':rng.randrange(4)}
        departure=max(o[order]['ready'] for order in pair);arrival=departure+metric['D'][zone]
        target='E' if j%2==0 else 'D';finish=arrival+metric[zone][target]
        for order in pair:o[order]['deadline']=arrival+rng.randrange(3)
        wit[vehicle]=dict(orders=pair,arrivals=[arrival,arrival],finish=finish)
        if j%2==0:s[vehicle]=dict(destination=target,capacity=2,earliest_depot=0,to_depot_cost=0,latest_arrival=finish,direct_cost=metric['D']['E'],arc_cost=metric)
        else:k[vehicle]=dict(capacity=2,fixed_cost=rng.randint(3,8),arc_cost=metric);end_latest=max(end_latest,finish)
    data=dict(depot='D',orders=o,dedicated=k,shared=s,dedicated_deadline=end_latest,detour_compensation=1.,
              order_compensation=rng.randint(1,3),travel_time=metric,route_generation='paired_pickup_zones_v1')
    return data,{'routes':wit},dict(binding_vehicle_capacities=size,tight_shared_arrival_limits=len(s),any_vehicle_with_three_orders_violates_capacity=True)


def route_arrays(data):
    orders=list(data['orders']);r=data['orders'];node=[r[p]['node'] for p in orders];metric=data['travel_time'];depot=data['depot']
    first=np.array([metric[depot][j] for j in node]);cross=np.array([[metric[i][j] for j in node] for i in node]);ready=np.array([r[p]['ready'] for p in orders]);due=np.array([r[p]['deadline'] for p in orders]);slots=np.arange(len(orders),dtype=np.int32)
    for v,x in (data['shared']|data['dedicated']).items():
        shared=v in data['shared'];end=x['destination'] if shared else data.get('depot_end',depot);limit=x['latest_arrival'] if shared else data['dedicated_deadline'];early=x['earliest_depot'] if shared else 0
        home=np.array([metric[j][end] for j in node]);per_order=data['order_compensation'] if shared else 0;offset=x['to_depot_cost']-x['direct_cost'] if shared else x['fixed_cost']
        if x['capacity']!=2 or x['arc_cost']!=metric or data['detour_compensation']!=1:raise ValueError('Pair enumeration requires the declared two-parcel shared metric')
        one_dep=np.maximum(early,ready);arr=one_dep+first;single=slots[(arr<=due)&(arr+home<=limit)]
        depart=np.maximum(np.maximum.outer(ready,ready),early);first_arr=depart+first[:,None];second=first_arr+cross
        valid=(first_arr<=due[:,None])&(second<=due[None,:])&(second+home[None,:]<=limit);np.fill_diagonal(valid,False);a,b=np.nonzero(valid)
        ap=np.concatenate(([-1] if shared else [],single,a)).astype(np.int32);bp=np.concatenate(([-1] if shared else [],np.full(len(single),-1),b)).astype(np.int32)
        cost=np.concatenate(([0.] if shared else [],offset+per_order+first[single]+home[single],offset+2*per_order+first[a]+cross[a,b]+home[b]))
        yield v,ap,bp,cost


def physical_route(data,v,sequence):
    shared=v in data['shared'];x=(data['shared'] if shared else data['dedicated'])[v];r=data['orders'];end=x['destination'] if shared else data.get('depot_end',data['depot'])
    if not sequence:return {'orders':[],'cost':0,'base_route_cost':x['direct_cost']}
    t=max([x['earliest_depot'] if shared else 0]+[r[p]['ready'] for p in sequence]);departure=t;cost=x['to_depot_cost'] if shared else 0;prev=data['depot'];when=[]
    for p in sequence:
        spot=r[p]['node'];cost+=x['arc_cost'][prev][spot];t+=data['travel_time'][prev][spot];when.append(t);prev=spot
        if t>r[p]['deadline']:raise ValueError('Missed parcel deadline')
    t+=data['travel_time'][prev][end];cost+=x['arc_cost'][prev][end]
    if t>(x['latest_arrival'] if shared else data['dedicated_deadline']):raise ValueError('Missed final vehicle arrival')
    price=data['detour_compensation']*(cost-x['direct_cost'])+data['order_compensation']*len(sequence) if shared else cost+x['fixed_cost']
    return dict(orders=list(sequence),cost=price,base_route_cost=cost,departure=departure,arrivals=when,finish=t)


def route_bound(data):
    r=data['orders'];metric=data['travel_time'];d=data['depot'];s=data['shared'];k=data['dedicated'];fleet=s|k
    assert sum(x['capacity'] for x in fleet.values())==len(r) and all(x['capacity']==2 for x in fleet.values())
    assert all(x['arc_cost']==metric for x in fleet.values()) and data['detour_compensation']==1.
    assert all(metric[i][j]>=0 for i in metric for j in metric[i])
    for parcel in r.values():
        z=parcel['node'];assert metric[d][z]==metric[z][d] and all(metric[d][z]==metric[z][x['destination']] for x in s.values())
    # Each complete route visits two parcels. Even with zero inter-zone travel,
    # its origin and final arcs pay the two parcel radii in full.
    return sum(metric[d][order['node']] for order in r.values())+sum(x['fixed_cost'] for x in k.values())+sum(x['to_depot_cost']-x['direct_cost']+2*data['order_compensation'] for x in s.values())


def solve(data,time_limit=3600):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy.sparse import coo_matrix
    start=time.monotonic();names=list(data['orders']);records=list(route_arrays(data));n=len(names);counts={v:len(a) for v,a,b,c in records};nv=sum(counts.values());m=len(records)
    aa=np.concatenate([r[1] for r in records]);bb=np.concatenate([r[2] for r in records]);coeff=np.concatenate([r[3] for r in records]);idx=np.arange(nv,dtype=np.int32)
    veh=np.repeat(np.arange(m,dtype=np.int32),list(counts.values()));wa=aa>=0;wb=bb>=0;sizes=wa.astype(np.int8)+wb.astype(np.int8)
    rows=np.concatenate((aa[wa],bb[wb],n+veh,n+m+veh[wa]));cols=np.concatenate((idx[wa],idx[wb],idx,idx[wa]));values=np.concatenate((np.ones(nv+sum(wa)+sum(wb)),sizes[wa]))
    matrix=coo_matrix((values,(rows,cols)),shape=(n+2*m,nv)).tocsr()
    warm=np.zeros(nv);offset=0
    for v,a,b,_ in records:
        first=2*(int(v[1:])-1);allowed=np.flatnonzero((a==first)&(b==first+1));assert len(allowed)==1;warm[offset+int(allowed[0])]=1;offset+=len(a)
    lower=route_bound(data);assert abs(float(warm@coeff)-lower)<1e-7
    with gp.Model('parcel_route_set_partition') as model:
        model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.MIPGap=0
        x=model.addMVar(nv,vtype=GRB.BINARY,name='route');x.Start=warm;model.setObjective(coeff@x)
        sense=np.array(['=']*n+['=' if v in data['shared'] else '<' for v,_,_,_ in records]+['<']*m)
        model.addMConstr(matrix,x,sense,np.r_[np.ones(n+m),np.full(m,2)])
        model.Params.BestObjStop=lower+1.e-7;model.Params.TimeLimit=max(.01,min(3600,time_limit)-(time.monotonic()-start));model.optimize()
        if not model.SolCount:raise ValueError('Parcel fleet search produced no incumbent')
        point=x.X;selected=np.flatnonzero(point>.5);assert abs(float(model.ObjVal)-lower)<1e-6
        out={'status':'Optimal','objective_value':float(model.ObjVal),'certified_lower_bound':lower,'native_status':model.Status,'native_seconds':model.Runtime,
             'solver_metadata':{'actual_counts':{'variables':model.NumVars,'constraints':model.NumConstrs}},'complete_route_counts':counts,'routes':{},'variables':{}}
        offset=0;covered=[]
        for v,a,b,cost in records:
            route_list=[]
            for j in selected[(selected>=offset)&(selected<offset+len(a))]-offset:
                seq=[names[q] for q in (a[j],b[j]) if q>=0];covered+=seq;route_list.append(physical_route(data,v,seq))
            out['routes'][v]=route_list;out['variables'].update((f'route[{v},{j}]',int(y>.5)) for j,y in enumerate(point[offset:offset+len(a)]));offset+=len(a)
        objective=sum(z['cost'] for group in out['routes'].values() for z in group)
        assert sorted(covered)==sorted(names) and objective==out['objective_value'];assert all(len(z)==1 for z in out['routes'].values())
        out['verification']=out['validation']=dict(passed=True,objective_recomputed=objective,all_deliveries_replayed=len(covered),complete_vehicle_routes=nv,source_global_lower_bound=lower)
        return out


def check_submission(data,candidate,ctx=None):
    try:
        key=next((name for name in ('decision_values','variables','variable_values') if name in candidate),'decision_values')
        variables=candidate.get(key)
        if ctx and (not isinstance(variables,dict) or ctx.get('name_map',{}).get('variables') or
                    any(not k.startswith('route[') or not k.endswith(']') for k in variables)):
            from field_alignment import align_variable_values
            coordinates=[f'route[{v},{j}]' for v,a,b,cost in route_arrays(data) for j in range(len(a))]
            aligned=align_variable_values(ctx,coordinates,variables,key)
            variables=aligned if isinstance(aligned,dict) else dict(zip(coordinates,aligned,strict=True))
        if not isinstance(variables,dict):raise ValueError('Expected the complete vehicle-route coordinate map')
        names=list(data['orders']);covered=[];total=0;objective=0.;counts={};actual={}
        for v,a,b,cost in route_arrays(data):
            vals=np.fromiter((variables[f'route[{v},{i}]'] for i in range(len(a))),dtype=float,count=len(a));counts[v]=len(a);total+=len(a)
            if not np.isfinite(vals).all() or np.any((vals < -1e-6)|(vals > 1+1e-6)|(abs(vals-np.rint(vals))>1e-6)):raise ValueError('Invalid route binary values')
            selected=np.flatnonzero(vals>.5)
            if len(selected)>1 or (v in data['shared'] and len(selected)!=1):raise ValueError('Vehicle assignment row')
            real=[]
            for j in selected:
                seq=[names[q] for q in (a[j],b[j]) if q>=0];covered+=seq
                route=physical_route(data,v,seq);real.append(route);objective+=route['cost']
            actual[v]=real
        if len(variables)!=total or sorted(covered)!=sorted(names):raise ValueError('Unknown coordinate or incomplete customer coverage')
        if 'routes' in candidate and candidate['routes']!=actual:raise ValueError('Stored routes contradict the submitted binary coordinates')
        if 'objective_value' in candidate and abs(candidate['objective_value']-objective)>1e-6:raise ValueError('Objective disagreement')
        if ctx and ctx.get('export_values'):ctx['exported_values']=variables
        return dict(passed=True,feasible_route_columns_checked=total,vehicle_count=len(counts),all_orders_served=len(covered),objective_recomputed=objective)
    except (TypeError,ValueError,KeyError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))
