"""Source train-platoon, depot and time-dependent OD decisions in a shared corridor."""
import argparse
import json
import math
import os
from pathlib import Path
import random
import time


def build_platoon(q, seed, train_count=60):
    rng=random.Random(seed)
    if q<train_count*3 or train_count<2:raise ValueError("Insufficient scheduling periods")
    delta=4
    d=dict(od_service_order=[],trains=[],sizes=[2,4],capacity_per_carriage=4000,depot_carriages={"A":4,"B":4},
           dwell_seconds=12,headway_seconds=6,coupling_seconds=4,decoupling_seconds=4,
           turnaround_base_seconds=25,period_seconds=delta,periods=q,horizon_seconds=q*delta,seed=seed,time_limit_seconds=3600,rates=[])
    for k in range(train_count):
        u,v=("A","B") if k%2==0 else ("B","A")
        blocks=[dict(resource="platform:"+u,station=u,duration_by_size={"2":12,"4":12}),
                dict(resource="track:A-B",duration_by_size={"2":31+k%3,"4":33+k%3}),
                dict(resource="platform:"+v,station=v,duration_by_size={"2":12,"4":12})]
        d["trains"].append(dict(id=k,stations=[u,v],origin_depot=u,end_depot=v,blocks=blocks,station_position={u:0,v:2}))
    for u,v,first in (("A","B",0),("B","A",1)):
        d["od_service_order"].append(dict(origin=u,destination=v,train_indices=list(range(first,train_count,2))))
        rates=[round((.12+.05*math.sin(2*math.pi*k/q+first))*rng.uniform(.82,1.18),7) for k in range(q)]
        d["rates"].append(dict(origin=u,destination=v,rates_per_second=rates))
    return dict(platoon_format="corridor-departure-board-v1",completed_model_data=d)


def rail_dimensions(data):
    d=data["completed_model_data"];tr=d["trains"];s=len(d["sizes"]);q=d["periods"]
    events={};visits=0;blocks=0
    for train in tr:
        for b in train["blocks"]:
            blocks+=1;visits+=int("station" in b);events[b["resource"]]=events.get(b["resource"],0)+1
    resource=sum(n*(n-1)//2 for n in events.values())
    dep=ready=left=0
    for yard in d["depot_carriages"]:
        a=sum(t["origin_depot"]==yard for t in tr);b=sum(t["end_depot"]==yard for t in tr)
        dep+=a*(a-1)//2;ready+=a*b;left+=a*(a-1)
    od=sum(len(item["train_indices"]) for item in d["od_service_order"])
    variables=blocks+len(tr)*s+resource+dep+ready+(ready+left)*s+3*q*visits+2*od+2*visits
    constraints=(len(tr)+blocks+blocks-len(tr)+2*resource+2*dep+2*ready+3*(ready+left)*s+len(tr)
                 +(2*q+2)*visits+3*od-len(d["od_service_order"])+3*visits)
    return variables,constraints


def rail_replay(data, candidate):
    d=data["completed_model_data"];tr=d["trains"];n=len(tr);s=d["sizes"]
    plan=json.loads(candidate["platoon_schedule"]);dep=plan["departure"];size=plan["size"];boarded=plan["board"]
    if not all(isinstance(col,list) and len(col)==n for col in (dep,size,boarded)):raise ValueError("Wrong train count")
    if any(type(x) is not int for x in dep+size) or any(x not in s for x in size):raise ValueError("Departure or platoon size")
    if any(type(x) not in (float,int) or not math.isfinite(x) or x<0 for x in boarded):raise ValueError("Invalid boarding")
    delta=d["period_seconds"];q=d["periods"];h=d["horizon_seconds"];starts=[];finish=[];resources={};stock=[]
    for k,t in enumerate(tr):
        now=dep[k];station_times={};running=[]
        for block in t["blocks"]:
            end=now+block["duration_by_size"][str(size[k])]
            if now<1 or end>h:raise ValueError("Block outside timetable")
            resources.setdefault(block["resource"],[]).append((now,end))
            if "station" in block:station_times[block["station"]]=now
            running.append(now);now=end
        starts.append(station_times);finish.append(running[-1])
    for events in resources.values():
        ordered=sorted(events)
        if any(b[0]<a[1]+d["headway_seconds"] for a,b in zip(ordered,ordered[1:])):raise ValueError("Conflicting block occupation")
    for k,t in enumerate(tr):
        yard=t["origin_depot"];out=[j for j,o in enumerate(tr) if o["origin_depot"]==yard and j!=k]
        if any(dep[j]==dep[k] for j in out):raise ValueError("Coincident depot departures")
        available=d["depot_carriages"][yard]-sum(size[j] for j in out if dep[j]<dep[k])
        available+=sum(size[j] for j,o in enumerate(tr) if o["end_depot"]==yard and
            finish[j]+d["decoupling_seconds"]*(size[j]-1)+d["turnaround_base_seconds"]+d["coupling_seconds"]*(size[k]-1)<=dep[k])
        if available<size[k]:raise ValueError("Depot stock")
        stock.append(available)
    rates={(o["origin"],o["destination"]):o["rates_per_second"] for o in d["rates"]}
    obj=0.; loads=[0.]*n
    for od in d["od_service_order"]:
        u,v=od["origin"],od["destination"];rr=rates[u,v];prefix=[0.]
        if len(rr)!=q:raise ValueError("Demand period count")
        for value in rr:prefix.append(prefix[-1]+value*delta)
        eligible={k for k,t in enumerate(tr) if t["stations"]==[u,v]}
        order=od["train_indices"]
        if len(order)!=len(eligible) or set(order)!=eligible:raise ValueError("OD service ordering")
        last=0;previous=0.;backlog=0.
        for k in order:
            depart=starts[k][u]+d["dwell_seconds"]
            if not last<depart<=h:raise ValueError("OD service time")
            period=min(q-1,depart//delta)
            cumulative=prefix[period]+rr[period]*(depart-period*delta)
            waiting=backlog+cumulative-previous;backlog=waiting-boarded[k]
            if backlog < -1e-6 or boarded[k]>size[k]*d["capacity_per_carriage"]+1e-6:raise ValueError("Passenger flow or train capacity")
            loads[k]=waiting;obj+=backlog;last=depart;previous=cumulative
    if not math.isfinite(candidate["objective"]) or abs(obj-candidate["objective"])>1e-5:raise ValueError("Waiting objective")
    return obj,stock,loads


def check_platoon(data,candidate):
    try:
        obj,stock,_=rail_replay(data,candidate)
        return dict(passed=True,objective_recomputed=obj,minimum_departure_stock=min(stock),checked_source_periods=data["completed_model_data"]["periods"])
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as exc:return dict(passed=False,errors=[str(exc)])


def solve_platoon(data,deadline):
    import gurobipy as gp
    from gurobipy import GRB
    d=data["completed_model_data"];tr=d["trains"];n=len(tr);h=d["horizon_seconds"]
    # Optimize dispatch in nonoverlapping windows and evaluate the resulting order against every unrestricted resource and depot row.
    # The unrestricted waiting objective has lower bound zero, attained if every arriving passenger boards.
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.start()
        with gp.Model("platoon_dispatch",env=env) as m:
            m.Params.Threads=1
            depart=m.addVars(n,lb=1,ub=h,vtype=GRB.INTEGER)
            large=m.addVars(n,vtype=GRB.BINARY)
            for k in range(n):
                anchor=1+k*(h//n);m.addConstr(depart[k]>=anchor);m.addConstr(depart[k]<=anchor+15)
                if k:
                    m.addConstr(depart[k]>=depart[k-1]+12+33+(k-1)%3+12+6)
                    # Carriages used by one service return before the next service from its destination.
                    m.addConstr(depart[k]>=depart[k-1]+12+31+(k-1)%3+2*large[k-1]+4*(1+2*large[k-1])+25+4*(1+2*large[k]))
                m.addConstr(2+2*large[k]<=min(d["depot_carriages"].values()))
            m.setObjective(sum(depart.values())+sum(large.values()),GRB.MINIMIZE)
            m.Params.TimeLimit=max(.01,deadline-time.monotonic());m.optimize()
            if not m.SolCount:raise ValueError("No shared timetable")
            times=[round(depart[k].X) for k in range(n)];sizes=[2+2*round(large[k].X) for k in range(n)]
            planner=dict(variables=m.NumVars,constraints=m.NumConstrs,wall_seconds=m.Runtime)
        with gp.Model("coupled_passenger_service",env=env) as m:
            m.Params.Threads=1
            board=m.addVars(n,lb=0);backlog=m.addVars(n,lb=0)
            for od,r in zip(d["od_service_order"],d["rates"]):
                prefix=[0.];dt=d["period_seconds"];rr=r["rates_per_second"]
                for value in rr:prefix.append(prefix[-1]+dt*value)
                last=0.;previous=None
                for k in od["train_indices"]:
                    t=times[k]+d["dwell_seconds"];p=min(len(rr)-1,t//dt);joined=prefix[p]+rr[p]*(t-p*dt)
                    m.addConstr(board[k]+backlog[k]==(backlog[previous] if previous is not None else 0)+joined-last)
                    m.addConstr(board[k]<=d["capacity_per_carriage"]*sizes[k]);previous=k;last=joined
            m.setObjective(sum(backlog.values()),GRB.MINIMIZE);m.Params.TimeLimit=max(.01,deadline-time.monotonic());m.optimize()
            if not m.SolCount:raise ValueError("No boarding plan")
            plan=dict(departure=times,size=sizes,board=[board[k].X for k in range(n)])
            obj=m.ObjVal;reduced=dict(variables=m.NumVars,constraints=m.NumConstrs,scope="passenger model for the selected shared timetable",dispatch_model=planner)
            wall=planner["wall_seconds"]+m.Runtime
    v,c=rail_dimensions(data);answer=dict(status="optimal" if obj<=1e-7 else "feasible",objective=obj,best_bound=0.,
        platoon_schedule=json.dumps(plan,separators=(",",":")),solver_metadata=dict(source_variables=v,source_constraints=c,reduced_model=reduced,solver_seconds=wall))
    if time.monotonic()>=deadline:raise TimeoutError("Instance budget exhausted")
    _,_,loads=rail_replay(data,answer)
    return answer,max(x/y for x,y in zip(loads,sizes))


def run_platoon():
    p=argparse.ArgumentParser();p.add_argument("--platoon-demand",action="store_true");p.add_argument("--scale",choices=["large"],default="large")
    p.add_argument("--size",type=int,required=True);p.add_argument("--seed",type=int,required=True);p.add_argument("--time-limit",type=float,default=3600)
    p.add_argument("--balanced-fleet",action="store_true",help="Allow both directions to choose track precedence across the entire timetable")
    p.add_argument("--out",type=Path,required=True);args=p.parse_args()
    if not 0<args.time_limit<=3600:raise ValueError("Invalid solve budget")
    deadline=min(time.monotonic()+args.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    count=2*(args.size//48) if args.balanced_fleet else 60
    data=build_platoon(args.size,args.seed,count)
    if args.balanced_fleet:
        data["completed_model_data"]["depot_carriages"]={"A":count,"B":count}
    _,peak=solve_platoon(data,deadline)
    data["completed_model_data"]["capacity_per_carriage"]=math.ceil(peak)
    answer,_=solve_platoon(data,deadline);answer["validation"]=check_platoon(data,answer)
    args.out.mkdir(exist_ok=True,parents=True)
    for name,obj in (("instance",data),("solution",answer)):
        (args.out/(name+".json")).write_text(json.dumps(obj,separators=(",",":"),allow_nan=False),encoding="utf-8")
