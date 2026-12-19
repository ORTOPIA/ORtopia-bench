from feeder_station import feeder_arrays,feeder_make_point,feeder_check

"""Exact shared-depot, seat-saturated special case of the original feeder routing MILP."""
def feeder_pair_data(k,seed):
    import math
    import random
    rng=random.Random(seed);coords={"S":(0,0)};vehicles={};requests={};routes=[]
    depot=(rng.randint(0,3),rng.randint(0,3))
    for v in range(k):
        label=f"V{v}";origin=f"B{v}";coords[origin]=depot
        vehicles[label]=dict(origin=origin,ready_time=0,capacity=3)
        pair=[]
        for j in range(2):
            name=f"R{v}_{j}";pair.append(name)
            requests[name]=dict(riders=1+j,service_time=rng.randint(1,3),earliest_pickup=0,
                                acceptable_coriders=rng.randint(0,2),group='G' if j else 'D')
            coords[name]=(rng.uniform(1,15),rng.uniform(1,15))
        routes.append(pair)
    distance={i:{j:math.ceil(math.dist(p,q)) for j,q in coords.items()} for i,p in coords.items()}
    maxleg=max(max(z.values()) for z in distance.values())
    def times(x,y):
        t1=distance['B0'][x];t2=t1+requests[x]['service_time']+distance[x][y]
        return t1,t2,t2+requests[y]['service_time']+distance[y]['S']
    envelope=0
    for x in list(requests)[::2]:
        for y in list(requests)[1::2]:
            envelope=max(envelope,times(x,y)[2],times(y,x)[2])
    for v,(x,y) in enumerate(routes):
        t1,t2,end=times(x,y);vehicles[f'V{v}']['latest_station']=envelope
        for key,t in ((x,t1),(y,t2)):
            requests[key].update(latest_station=envelope+maxleg+3,acceptable_ride=end-t)
    return dict(paired_routes=routes,shared_pairing_layout='co-depot-three-seat-feeder-v1',vehicles=vehicles,requests=requests,
                station='S',speed=1,distance_cost=1,fixed_cost=rng.randint(5,12),penalties={'G':{'ride':1,'coriders':1},'D':{'ride':3,'coriders':2}},distance=distance)

def feeder_pair_solve(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy.optimize import linear_sum_assignment
    start=time.monotonic();deadline=min(start+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    a=feeder_arrays(data);k=a['k'];n=a['n'];light=np.flatnonzero(a['p']==1);heavy=np.flatnonzero(a['p']==2)
    if n!=2*k or len(light)!=k or len(heavy)!=k or np.any(a['cap']!=3) or np.any(a['ready']!=0) or np.any(a['earliest']!=0) or np.any(a['org']!=a['org'][0]) or a['speed']!=1:raise ValueError('Incompatible shared-depot feeder instance')
    paircost=np.empty((k,k,2));order=[np.broadcast_arrays(light[:,None],heavy[None,:]),np.broadcast_arrays(heavy[None,:],light[:,None])]
    for h,(first,second) in enumerate(order):
        t1=a['org'][0,first];t2=t1+a['service'][first]+a['raw'][first,second]
        end=t2+a['service'][second]+a['raw'][second,-1];last=a['raw'][second,-1]
        if max(float(end.max()-a['end'].min()),float(np.max(end-np.minimum(a['latest'][first],a['latest'][second]))))>1e-8:raise ValueError('Not every physical pair can meet its window')
        # Unvisited time coordinates may remain zero in the source big-M rows.
        if np.max(t2)+np.max(a['service'])+np.max(a['raw'])>a['T']+1e-8:raise ValueError('Inactive source travel rows may constrain a selected pair')
        cost=a['distance_cost']*(t1+a['raw'][first,second]+last)+a['fixed_cost']
        for req,ride in ((first,end-t1),(second,end-t2)):
            cost+=a['p'][req]*(a['ride'][req]*np.maximum(0,ride-a['accepted'][req])+a['co'][req]*np.maximum(0,3-a['p'][req]-a['acceptable'][req]))
        paircost[:,:,h]=cost
    # A 2-seat family in each of k vehicles is necessary. Each remaining
    # seat must then be used by one of the k single riders. With one shared
    # depot the projected pairing is an exact assignment minimum.
    li,hi=linear_sum_assignment(paircost.min(2));orient=paircost.argmin(2)[li,hi]
    bound=float(paircost[li,hi,orient].sum());nv=k*k*k*2
    h,v,g,e=np.unravel_index(np.arange(nv,dtype=np.int32),(k,k,k,2))
    idx=np.empty((nv,3),dtype=np.int32);idx[:,0]=h;idx[:,1]=k+v;idx[:,2]=2*k+g
    costs=paircost[v,g,e];del h,v,g,e
    warm=np.zeros(nv);samples=np.ravel_multi_index((np.arange(k),li,hi,orient),(k,k,k,2));warm[samples]=1
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=3*k,obj=costs,vtype=np.full(nv,b'B'),sense=np.full(3*k,b'='),rhs=np.ones(3*k),
            constr_csc=(np.ones(3*nv),idx.ravel(),3*np.arange(nv+1,dtype=np.int32))) as model:
            model.setAttr('Start',warm);model.Params.Presolve=0;model.Params.BestObjStop=bound+1e-6;model.Params.TimeLimit=max(.001,deadline-time.monotonic()-1)
            model.optimize()
            if not model.SolCount or abs(model.ObjVal-bound)>1e-5:raise RuntimeError('Assignment bound not attained by the labeled-fleet model')
            selected=np.flatnonzero(np.asarray(model.getAttr('X'))>.5);kidx,li,hi,orient=np.unravel_index(selected,(k,k,k,2))
            assert len(selected)==k and np.array_equal(kidx,np.arange(k))
            routes=[[int(light[l]),int(heavy[h])] if o==0 else [int(heavy[h]),int(light[l])] for l,h,o in zip(li,hi,orient)]
            point,obj=feeder_make_point(a,routes)
            md=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status,native_incumbents=model.SolCount,
                    runtime_seconds=model.Runtime,native_objective=model.ObjVal,total_solve_limit_seconds=3600,peak_allocated_GB=model.MaxMemUsed,
                    independent_assignment_lower_bound=bound,selectable_ordered_vehicle_passenger_pair_arcs=nv)
    if abs(obj-bound)>1e-5:raise ValueError('Expanded timetable misses the assignment bound')
    sol=dict(status='optimal',objective_value=obj,best_bound=bound,mip_gap=0.,feeder_schedule=point,solver_metadata=md)
    sol['validation']=feeder_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def feeder_pair_cli():
    import json,argparse
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('--scale',required=True,choices=['large']);p.add_argument('--size',type=int,default=81);p.add_argument('--seed',required=True,type=int);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args();data=feeder_pair_data(args.size,args.seed);args.out.mkdir(parents=True,exist_ok=True)
    for name,doc in (('instance',data),('solution',feeder_pair_solve(data))):(args.out/(name+'.json')).write_text(json.dumps(doc,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n','utf8')
