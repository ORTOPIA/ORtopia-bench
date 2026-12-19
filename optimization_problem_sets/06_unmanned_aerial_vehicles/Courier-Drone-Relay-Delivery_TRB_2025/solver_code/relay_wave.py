"""A single simultaneous delivery wave using the original courier/drone arc model."""
import argparse
import base64
import json
import math
import os
import random
import time
import zlib
from pathlib import Path
import numpy as np


def construct_relay(n,seed):
    if n<2:raise ValueError("At least two orders are required")
    rng=random.Random(seed)
    orders=[f'O{i}' for i in range(n)]; pick=[f'P{i}' for i in range(n)]; drop=[f'L{i}' for i in range(n)]
    couriers=[f'R{i}' for i in range(n-1)]; drones=[f'D{i}' for i in range(n-1)]
    tasks=pick+drop
    shared={i:{j:0 if (i,j)==('__start','__end') else 1 for j in tasks+['__end'] if i!=j} for i in ['__start']+tasks}
    reposition=dict.fromkeys(pick,1)
    return dict(orders=orders,couriers=couriers,drones=drones,pickup_tasks={o:[a] for o,a in zip(orders,pick)},
                delivery_tasks={o:[a] for o,a in zip(orders,drop)},task_time=dict.fromkeys(tasks,1),
                latest_departure={**dict.fromkeys(pick,1),**dict.fromkeys(drop,3)},
                flight={p:{l:1} for p,l in zip(pick,drop)},value={o:rng.randint(20,65) for o in orders},
                shared_empty_time=shared,relay_wave_layout='shared-courier-wave-le64-v1',
                courier={r:dict(release=0,travel_budget=5,cost=rng.randint(1,4)) for r in couriers},
                drone={d:dict(release=0,travel_budget=2,cost=rng.randint(1,3),reposition=reposition) for d in drones})


def relay_domain(data):
    orders=data['orders'];pick=[data['pickup_tasks'][o][0] for o in orders];drop=[data['delivery_tasks'][o][0] for o in orders]
    n=len(orders); tasks=pick+drop; m=len(tasks); riders=data['couriers'];drones=data['drones']
    if len(set(tasks))!=m or not all(len(data[k][o])==1 for o in orders for k in ('pickup_tasks','delivery_tasks')):raise ValueError("Invalid task sets")
    src,dst=np.nonzero(~np.eye(m+1,dtype=bool))
    # Add the idle arc in addition to all directed non-self arcs. Index m
    # represents the departure depot on the left and the return depot on the right.
    src=np.r_[src,m];dst=np.r_[dst,m]
    left=tasks+['__start'];right=tasks+['__end']
    travel=np.array([data['shared_empty_time'][left[a]][right[b]] for a,b in zip(src,dst)],dtype=float)
    if not (np.all(travel[:-1]==1) and travel[-1]==0 and all(data['task_time'][a]==1 for a in tasks)
        and all(data['latest_departure'][p]==1 and data['latest_departure'][l]==3 and data['flight'][p][l]==1 for p,l in zip(pick,drop))
        and all(data['courier'][r]['release']==0 and data['courier'][r]['travel_budget']==5 and data['courier'][r]['cost']>=0 for r in riders)
        and all(data['drone'][d]['release']==0 and data['drone'][d]['travel_budget']==2 and data['drone'][d]['cost']>=0 and all(data['drone'][d]['reposition'][p]==1 for p in pick) for d in drones)):
        raise ValueError("This wave uses common one-unit travel, loading and repositioning times")
    return n,riders,drones,src,dst,travel


def split_relay(vector,n,r,d,e):
    b,tc,td,end,gd,gc=np.split(vector,np.cumsum([2*n,2*n,2*n,r,d*n]))
    return b,tc,td,end,gd.reshape(d,n),gc.reshape(r,e)


def check_relay(data,submission):
    try:
        n,riders,drones,src,dst,travel=relay_domain(data)
        m=2*n;r=len(riders);d=len(drones);width=3*m+r+d*n+r*len(src)
        decoder=zlib.decompressobj();raw=decoder.decompress(base64.b64decode(submission['relay_primal'],validate=True),8*width+1)
        if len(raw)!=8*width or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:raise ValueError('Invalid relay vector')
        vector=np.frombuffer(raw,dtype='<f8')
        if not np.isfinite(vector).all() or not math.isfinite(float(submission['objective'])):raise ValueError('Nonfinite submission')
        beta,tc,td,end,gd,gc=split_relay(vector,n,r,d,len(src))
        latest=np.r_[np.ones(n),np.full(n,3.)]
        errors=[-vector.min(),td.max()-3]
        def le(value):errors.append(float(np.max(value)))
        def eq(value):le(np.abs(value))
        for binary in (beta,gd,gc):
            le(binary-1);eq(binary-np.rint(binary))
        eq(beta[:n]-beta[n:])
        le(gd.sum(axis=1)-1);le(gd-td[:n]);le(2*gd.sum(axis=1)-2)
        active=gd.sum(axis=0);le(beta[:n]+beta[n:]-1-active)
        le(td[:n]+1-4*(1-active)-td[n:])
        taskout=np.zeros(m)
        expense=0.
        for k,name in enumerate(riders):
            flow=gc[k]
            outgoing=np.bincount(src,weights=flow,minlength=m+1);incoming=np.bincount(dst,weights=flow,minlength=m+1)
            eq(outgoing[m]-1);eq(incoming[m]-1);eq(outgoing[:m]-incoming[:m]);le(outgoing[:m]-1)
            taskout+=outgoing[:m]
            starts=(src==m)&(dst<m);le(flow[starts]-tc[dst[starts]])
            edges=src<m;origin=src[edges];target=dst[edges]
            le(tc[origin]+1+travel[edges]-(latest[origin]+1+travel[edges])*(1-flow[edges])-np.r_[tc,end[k]][target])
            length=float((travel+(src<m)).dot(flow));le(length-5)
            expense+=data['courier'][name]['cost']*length
        eq(beta-taskout);le(tc-latest*beta);le(tc[:n]+beta[:n]-td[:n]);le(td[n:]-tc[n:])
        expense+=sum(2*data['drone'][k]['cost']*gd[i].sum() for i,k in enumerate(drones))
        revenue=sum(data['value'][o]*beta[i] for i,o in enumerate(data['orders']))
        objective=float(revenue-expense)
        violation=max(0.,*errors)
        return dict(passed=bool(violation<=1e-6 and abs(objective-submission['objective'])<=1e-6),complete_for_selected_tex=True,
                    max_violation=violation,recomputed_objective=objective,checked_variables=width)
    except (ValueError,TypeError,KeyError,zlib.error) as exc:
        return dict(passed=False,errors=[str(exc)])


def solve_relay(data,deadline):
    import gurobipy as gp
    from gurobipy import GRB
    n,riders,drones,src,dst,travel=relay_domain(data)
    r=len(riders);d=len(drones);m=2*n
    # Every pickup has to start at 1 and every served delivery starts at 3.
    # With k orders, at least k riders perform each type of task. A rider
    # costs two travel/work units per task plus one unit per nonempty trip.
    # Pairing pickup and delivery on each of the k cheapest riders attains
    # all three lower bounds simultaneously. Each drone makes one flight.
    with gp.Env(params={'OutputFlag':0}) as env,gp.Model('relay_wave',env=env) as model:
        accept=model.addVars(n,vtype=GRB.BINARY)
        ride=model.addVars(r,vtype=GRB.BINARY)
        fly=model.addVars(d,vtype=GRB.BINARY)
        model.addConstr(accept.sum()==ride.sum());model.addConstr(accept.sum()==fly.sum())
        model.setObjective(gp.quicksum(data['value'][o]*accept[i] for i,o in enumerate(data['orders']))
                           -gp.quicksum(5*data['courier'][k]['cost']*ride[i] for i,k in enumerate(riders))
                           -gp.quicksum(2*data['drone'][k]['cost']*fly[i] for i,k in enumerate(drones)),GRB.MAXIMIZE)
        model.Params.TimeLimit=max(.01,deadline-time.monotonic());model.Params.Threads=1;model.optimize()
        if not model.SolCount:raise RuntimeError(f"No incumbent; status {model.Status}")
        chosen=[i for i in range(n) if accept[i].X>.5];rr=[i for i in range(r) if ride[i].X>.5];dd=[i for i in range(d) if fly[i].X>.5]
        vector=np.zeros(3*m+r+d*n+r*len(src),dtype='<f8')
        beta,tc,td,end,gd,gc=split_relay(vector,n,r,d,len(src))
        edge={(a,b):i for i,(a,b) in enumerate(zip(src,dst))}
        gc[:,edge[m,m]]=1
        for i,k,h in zip(chosen,rr,dd,strict=True):
            j=n+i
            beta[i]=beta[j]=1;tc[i]=1;td[i]=2;tc[j]=td[j]=3
            end[k]=5;gd[h,i]=1;gc[k,edge[m,m]]=0
            for a,b in ((m,i),(i,j),(j,m)):gc[k,edge[a,b]]=1
        answer=dict(status='optimal' if model.Status==GRB.OPTIMAL else 'feasible',objective=model.ObjVal,best_bound=model.ObjBound,
                    relay_primal=base64.b64encode(zlib.compress(vector.tobytes())).decode(),
                    solver_metadata=dict(raw_status=model.Status,solver_seconds=model.Runtime,
                        reduced_model=dict(variables=model.NumVars,constraints=model.NumConstrs),
                        source_variables=len(vector),source_constraints=10*n+d*(n+2)+r*(3+3*m+m*m)))
    answer['validation']=check_relay(data,answer)
    if not answer['validation']['passed']:raise ValueError(answer['validation'])
    return answer


def run_relay():
    p=argparse.ArgumentParser()
    p.add_argument('--relay-wave',action='store_true');p.add_argument('--scale',choices=['large'],default='large')
    p.add_argument('--size',type=int,required=True);p.add_argument('--seed',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--time-limit',type=float,default=3600)
    args=p.parse_args()
    if not 0<args.time_limit<=3600:raise ValueError('Invalid solve deadline')
    deadline=min(time.monotonic()+args.time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    data=construct_relay(args.size,args.seed)
    answer=solve_relay(data,deadline)
    args.out.mkdir(parents=True,exist_ok=True)
    for name,item in [('instance',data),('solution',answer)]:
        (args.out/(name+'.json')).write_text(json.dumps(item,allow_nan=False,separators=(',',':')),encoding='utf8')
