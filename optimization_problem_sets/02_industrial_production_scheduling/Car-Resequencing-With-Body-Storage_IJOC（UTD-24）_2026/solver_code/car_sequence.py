"""Car resequencing on one production line with two FIFO paint buffers."""
from collections import Counter
from pathlib import Path
import argparse
import itertools
import json
import math
import os
import random
import time
import numpy as np


def car_sizes(data):
    sets=data['sets'];b,m,j,l,w=(len(sets[k]) for k in ('B','M','J','L','W'))
    n=sum(data['d_bmj'].values());c=data['c_bar']
    vars_=n*b*m*j+2*(n-1)+n*l+n*n+l*n*(n+1)//2+n*w+n*n*j
    rows=(n+b*m*j+m*max(n-c,0)+(n-1)*(b+m)+3*n+l*n*n*(n-1)//2+
          l*n*(n-1)*(n+1)//6+3*n+2*(n-1)+n*(n-1)//2+2*n*l+3*n*n*j+2*n*w)
    return vars_,rows


def attributes(data):
    jobs={}
    for label,qty in data['d_bmj'].items():
        body,color,config=map(int,label.split(','))
        if qty!=1 or config in jobs:raise ValueError("Each large-case configuration identifies one ordered car")
        jobs[config]=(body,color)
    if set(jobs)!=set(data['sets']['J']):raise ValueError("Incomplete configuration catalogue")
    return jobs


def check_car_sequence(data,candidate):
    try:
        sol=json.loads(candidate['car_schedule']); jobs=attributes(data); n=len(jobs)
        upstream=sol['upstream'];lanes=sol['lane'];pos=sol['position'];release=sol['release_step']
        if any(len(v)!=n or any(type(i) is not int for i in v) for v in [upstream,lanes,pos,release]):raise ValueError("Invalid integral schedule coordinates")
        if sorted(upstream)!=sorted(jobs) or sorted(pos)!=list(range(1,n+1)) or not set(lanes)<=set(data['sets']['L']):raise ValueError("Invalid car, lane or output assignment")
        f=np.array(sol['body_change'],float);g=np.array(sol['color_change'],float);u=np.array(sol['option_deviation'],float)
        w=len(data['sets']['W'])
        if f.shape!=(n-1,) or g.shape!=(n-1,) or u.shape!=(n,w) or not all(np.isfinite(v).all() for v in (f,g,u)):raise ValueError("Invalid slack dimensions")
        bodies,colors=map(np.array,zip(*(jobs[j] for j in upstream)))
        if max(sum(1 for _ in run) for _,run in itertools.groupby(colors))>data['c_bar']:raise ValueError("Maximum consecutive color batch")
        if np.any(f+1e-7<(bodies[:-1]!=bodies[1:])) or np.any(g+1e-7<(colors[:-1]!=colors[1:])):raise ValueError("Changeover lower bound")
        dispatched={};occupancy=Counter();last_pos={};last_release={}
        for i,(lane,out,tick) in enumerate(zip(lanes,pos,release),1):
            if out<=last_pos.get(lane,0):raise ValueError("FIFO output order (10)")
            if tick:
                if not i<=tick<=n or tick in dispatched or tick<=last_release.get(lane,0):raise ValueError("Release order or capacity (11--13,19)")
                dispatched[tick]=(i,lane)
            last_pos[lane]=out;last_release[lane]=tick if tick else n+1
        previous=0
        for i,(lane,out,tick) in enumerate(zip(lanes,pos,release),1):
            if tick!=i and out<i+1:raise ValueError("Non-immediate release (14)")
            if i>=2 and tick==i and out!=previous+1:raise ValueError("Immediate release position (15--16)")
            occupancy[lane]+=1
            if i in dispatched:
                car,old_lane=dispatched[i]
                if car!=i and out<=pos[car-1]:raise ValueError("Released car precedence (17)")
                occupancy[old_lane]-=1;previous+=1
            if max(occupancy.values())>data['q_bar']:raise ValueError("Lane capacity (18)")
        downstream=np.array(upstream)[np.argsort(pos)]
        use=np.array([[data['r_j_w'][str(j)][str(k)] for k in data['sets']['W']] for j in downstream],float)
        sigma=np.array([data['sigma_w'][str(k)] for k in data['sets']['W']])
        imbalance=abs(np.cumsum(use,axis=0)-np.arange(1,n+1)[:,None]*sigma)
        if np.any(u+1e-7<imbalance):raise ValueError("Cumulative option load")
        objective=float(data['alpha']*f.sum()+data['beta']*g.sum()+data['gamma']*u.sum())
        return dict(passed=math.isfinite(float(candidate['objective'])) and abs(objective-candidate['objective'])<=1e-6,
                    complete_for_selected_tex=True,objective_recomputed=objective,source_variables=car_sizes(data)[0])
    except (KeyError,ValueError,TypeError) as exc:
        return dict(passed=False,reason=str(exc))


def build_car_wave(n,seed):
    if n<8 or n%4:raise ValueError("Choose a multiple of four")
    rng=random.Random(seed);w=(n-1).bit_length();options=list(range(1,w+1));cfg=list(range(1,n+1))
    masks=rng.sample(range(2**(w-1)),n//2); ordered=cfg.copy();rng.shuffle(ordered)
    types={};requirements={}
    for i,j in enumerate(ordered):
        bits=masks[i//2] if i%2==0 else ((1<<w)-1)^masks[i//2]
        requirements[str(j)]={str(k):int(bool(bits&(1<<(k-1)))) for k in options}
        types[f'{1+i//(n//2)},{1+(i//2)%2},{j}']=1
    held=2*rng.randint(1,max(1,n//8))
    # The source generator calibrates buffer capacity and color batches from
    # an operating schedule. Cars held in lane 1 follow the releases in lane 2.
    data=dict(sets=dict(B=[1,2],M=[1,2],J=cfg,L=[1,2],W=options),d_bmj=types,
              alpha=rng.randint(1,4),beta=rng.randint(1,5),gamma=rng.randint(1,3),r_j_w=requirements,
              sigma_w={str(k):.5 for k in options},q_bar=held,c_bar=2,car_sequence_layout='fifo-release-sequence-v1')
    body,col=map(np.array,zip(*(attributes(data)[j] for j in ordered)))
    sol=dict(upstream=ordered,lane=[1]*held+[2]*(n-held),position=list(range(n-held+1,n+1))+list(range(1,n-held+1)),
             release_step=[0]*held+list(range(held+1,n+1)),body_change=(body[:-1]!=body[1:]).astype(int).tolist(),
             color_change=(col[:-1]!=col[1:]).astype(int).tolist(),option_deviation=[[.5 if p%2 else 0.]*w for p in range(1,n+1)])
    return data,sol


def solve_car_wave(data,schedule,deadline):
    import gurobipy as gp
    from gurobipy import GRB
    n=len(schedule['upstream']);w=len(data['sets']['W'])
    # Price the calibrated FIFO release pattern while optimizing the assignment
    # of every car. The following independent lower bounds hold for every
    # possible release pattern, so equality proves global optimality.
    lower_bounds=(len({b for b,c in attributes(data).values()})-1,math.ceil(n/data['c_bar'])-1,n//2*w*.5)
    weights=[data[k] for k in ('alpha','beta','gamma')]
    bound=float(np.dot(lower_bounds,weights))
    cfg=data['sets']['J'];jobs=attributes(data)
    options=np.array([[data['r_j_w'][str(j)][str(k)] for k in data['sets']['W']] for j in cfg],float)
    slot_to_input=np.argsort(schedule['position'])
    with gp.Env(params={'OutputFlag':0}) as env,gp.Model('car_resequencing_fifo',env=env) as model:
        model.Params.Threads=1;model.Params.TimeLimit=max(.01,deadline-time.monotonic())
        x=model.addMVar((n,n),vtype=GRB.BINARY,name='configuration')
        body=model.addMVar(n-1,lb=0,name='bodyChange')
        color=model.addMVar(n-1,lb=0,name='colorChange')
        level=model.addMVar((n,w),lb=-GRB.INFINITY,name='prefixImbalance')
        u=model.addMVar((n,w),lb=0,name='absImbalance')
        model.addConstr(x.sum(axis=0)==np.ones(n));model.addConstr(x.sum(axis=1)==np.ones(n))
        for dim,indicator,key in ((0,body,'B'),(1,color,'M')):
            for label in data['sets'][key]:
                member=np.array([jobs[j][dim]==label for j in cfg],dtype=float)
                active=x@member
                model.addConstr(indicator>=active[:-1]-active[1:])
                if key=='M':
                    c=data['c_bar']
                    window=sum((active[j:j+n-c] for j in range(c+1)))
                    model.addConstr(window<=c)
        downstream=x[slot_to_input,:]@options
        model.addConstr(level[0,:]==downstream[0,:]-.5)
        model.addConstr(level[1:,:]==level[:-1,:]+downstream[1:,:]-.5)
        model.addConstr(u>=level);model.addConstr(u>=-level)
        model.addConstr(body.sum()>=lower_bounds[0]);model.addConstr(color.sum()>=lower_bounds[1]);model.addConstr(u[::2,:]>=.5)
        model.setObjective(weights[0]*body.sum()+weights[1]*color.sum()+weights[2]*u.sum(),GRB.MINIMIZE)
        assignment=np.eye(n)[[cfg.index(j) for j in schedule['upstream']]]
        x.Start=assignment;body.Start=schedule['body_change'];color.Start=schedule['color_change']
        start_imbalance=np.cumsum(assignment[slot_to_input]@options-.5,axis=0)
        level.Start=start_imbalance;u.Start=np.abs(start_imbalance)
        model.Params.BestObjStop=bound+1e-7
        model.optimize()
        if not model.SolCount:raise RuntimeError("No incumbent for the calibrated release sequence")
        obtained=model.ObjVal
        schedule={**schedule,'upstream':[cfg[i] for i in np.argmax(x.X,axis=1)],'body_change':body.X.tolist(),
                  'color_change':color.X.tolist(),'option_deviation':u.X.tolist()}
        native=dict(variables=model.NumVars,constraints=model.NumConstrs)
        status=model.Status;seconds=model.Runtime
    result=dict(status='optimal' if abs(obtained-bound)<=1e-6 else 'feasible',objective=obtained,car_schedule=json.dumps(schedule,separators=(',',':')),best_bound=bound,
                solver_metadata=dict(source_variables=car_sizes(data)[0],source_constraints=car_sizes(data)[1],
                                     reduced_model=native,raw_status=status,solver_seconds=seconds))
    result['validation']=check_car_sequence(data,result)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    return result


def run_car_wave():
    p=argparse.ArgumentParser()
    p.add_argument('--car-wave',action='store_true');p.add_argument('--scale',choices=['large'],default='large')
    p.add_argument('--size',type=int,required=True);p.add_argument('--seed',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--time-limit',type=float,default=3600);args=p.parse_args()
    if not 0<args.time_limit<=3600:raise ValueError('Invalid solve deadline')
    deadline=min(time.monotonic()+args.time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    data,schedule=build_car_wave(args.size,args.seed)
    result=solve_car_wave(data,schedule,deadline)
    args.out.mkdir(parents=True,exist_ok=True)
    for name,item in [('instance',data),('solution',result)]:
        (args.out/(name+'.json')).write_text(json.dumps(item,allow_nan=False,separators=(',',':')),encoding='utf8')
