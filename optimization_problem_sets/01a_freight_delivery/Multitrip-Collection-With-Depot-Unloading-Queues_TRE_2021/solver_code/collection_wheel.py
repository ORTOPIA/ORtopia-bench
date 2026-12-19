"""Complete collection-trip master on a shared wheel road network and unloading depot."""
import argparse
import base64
import json
import math
import os
from pathlib import Path
import random
import time
import zlib

import numpy as np


def wheel_instance(n, seed):
    if type(n) is not int or n < 16 or n % 16:
        raise ValueError("Use a positive multiple of 16 customers")
    rng = random.Random(seed)
    length = rng.choice((8, 9, 10))
    late = n // 16 * 13
    return dict(collection_column_layout="sequence-slot-bitset-v1", collection_metric="shared-wheel-pickups-v2",
                customer_count=n, L=length, T=4 * length, Q=2, C=late + 8, m=late + 16, delta=1,
                spoke_distances=[rng.randint(4, 5) for _ in range(17)], ring_distances=[rng.randint(1, 2) for _ in range(13)],
                road="One depot joined to each stop by a spoke. Consecutive stops share a cycle edge. Driving times are shortest paths with spoke time 2 and cycle-edge time 1. Distances are shortest paths with the indexed spoke/edge lengths.",
                windows="Customer j (zero based) has service duration 1. Residues 0,1,2 modulo 16 have demand 1 and service window [2,4]. All others have demand 2 and window [2L+2,2L+2].",
                columns="For each unloading slot u=1,2,3 (zero based), then route local type A,B,C,AB,BA,BC,CB, enumerate consecutive 16-customer groups. Append all late singletons in ascending customer order in slot 3. A,B,C are the first three customers of a group.")


def wheel_layout(data):
    n = data["customer_count"]
    if type(n) is not int or n < 16 or n % 16 or data.get("collection_metric") != "shared-wheel-pickups-v2":
        raise ValueError("Invalid customer wheel")
    g = n // 16
    L = data["L"]
    if type(L) is not int or L < 7 or data["T"] != 4 * L or data["Q"] != 2 or data["delta"] != 1:
        raise ValueError("Invalid trip or unloading attributes")
    if any(type(data[k]) is not int or data[k] <= 0 for k in ("C","m")):
        raise ValueError("Invalid depot resources")
    for name,possible in (("spoke_distances",(4,5)),("ring_distances",(1,2))):
        if not isinstance(data[name],list) or not data[name] or any(type(v) is not int or v not in possible for v in data[name]):
            raise ValueError("Invalid road distances")
    ids = np.arange(n,dtype=np.int32)
    spoke = np.asarray(data["spoke_distances"],dtype=np.int16)[ids % len(data["spoke_distances"])]
    edge = np.asarray(data["ring_distances"],dtype=np.int16)[ids % len(data["ring_distances"])]
    start = 16 * np.arange(g,dtype=np.int32)
    late = (start[:,None]+np.arange(3,16,dtype=np.int32)).ravel()
    return g,start,late,spoke,edge


def wheel_choices(data):
    g,first,late,spoke,edge=wheel_layout(data)
    choices=((0,),(1,),(2,),(0,1),(1,0),(1,2),(2,1))
    number=0
    for u in (1,2,3):
        for offsets in choices:
            visits=tuple(first+i for i in offsets)
            cost=spoke[visits[0]]+spoke[visits[-1]]
            if len(visits)==2:cost=cost+edge[first+min(offsets)]
            yield number,visits,u,(0 if len(visits)==2 else 2),cost
            number+=g
    yield number,(late,),3,2*data["L"],2*spoke[late]


def wheel_bound_and_start(data):
    g,first,late,spoke,edge=wheel_layout(data)
    ab=spoke[first]+spoke[first+1]-edge[first]
    bc=spoke[first+1]+spoke[first+2]-edge[first+1]
    choose_ab=ab>=bc
    lower=int(2*spoke.sum(dtype=np.int64)-np.maximum(ab,bc).sum(dtype=np.int64))
    v=np.zeros(34*g,dtype=np.uint8)
    j=np.arange(g,dtype=np.int32)
    # Exactly one paired trip and one singleton for each early triple. All
    # early trips unload before the late customers' time window.
    v[j+g*np.where(choose_ab,3,5)]=1
    v[j+g*np.where(choose_ab,2,0)]=1
    v[21*g:]=1
    return lower,v


def wheel_encode(v):
    return base64.b64encode(zlib.compress(np.packbits(v,bitorder="little").tobytes())).decode("ascii")


def wheel_decode(text,n):
    decoder=zlib.decompressobj()
    raw=decoder.decompress(base64.b64decode(text,validate=True),(n+7)//8+1)
    if len(raw)!=(n+7)//8 or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError("Invalid complete collection_vector")
    b=np.unpackbits(np.frombuffer(raw,np.uint8),bitorder="little")
    if b[n:].any():raise ValueError("Nonzero padding after the final route")
    return b[:n]


def check_collection_wheel(data,submitted):
    try:
        n=data["customer_count"];L=data["L"];width=34*(n//16);bits=wheel_decode(submitted["collection_vector"],width)
        coverage=np.zeros(n,np.int16);fleet=np.zeros(5,np.int64);dock=np.zeros(4,np.int64);total=0
        events=[0,2,2*L,3*L,4*L]
        for start,visits,u,dep,cost in wheel_choices(data):
            selected=bits[start:start+len(cost)].astype(bool)
            selected_count=int(np.count_nonzero(selected));dock[u]+=selected_count
            for index,t in enumerate(events):
                if dep<=t<(u+1)*L:fleet[index]+=selected_count
            for customer in visits:coverage[customer[selected]]+=1
            total+=int(cost[selected].sum(dtype=np.int64))
        obj=submitted.get("objective",submitted.get("objective_value"))
        if type(obj) not in (float,int) or not math.isfinite(obj):raise ValueError("Finite route distance required")
        errors=[]
        if np.any(coverage!=1):errors.append("customer coverage")
        if fleet.max()>data["m"]:errors.append("simultaneous vehicle use")
        if dock.max()>data["C"]:errors.append("simultaneous unloading")
        if abs(total-obj)>1.e-6:errors.append("objective")
        return dict(passed=not errors,errors=errors,objective_recomputed=total,max_fleet=int(fleet.max()),peak_bays=int(dock.max()),
                    customer_rows=n,direct_early_choices_lower_bound=21*(n//16),column_count=width,
                    fleet_load_by_event=list(map(int,fleet)),unloads_by_slot=list(map(int,dock)),method="Complete customer coverage, half-open fleet occupancy, unloading capacity and original road distance")
    except (KeyError,TypeError,ValueError,OverflowError,zlib.error) as exc:
        return dict(passed=False,errors=[str(exc)])


def wheel_solve(data,time_limit=3600):
    import gurobipy as gp
    begin=time.monotonic();deadline=min(begin+time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    n=data["customer_count"];L=data["L"];g=n//16;width=34*g;events=(0,2,2*L,3*L,4*L)
    # Original rows also include the final empty vehicle event and the initial
    # empty unloading slot, exactly as in the dense enumerator.
    rows=n+len(events)+4
    columns=np.empty(width+1,np.int32);columns[0]=0
    cost=np.empty(width,np.float64)
    blocks=[];nz=0
    for start,visits,u,dep,distance in wheel_choices(data):
        occupied=[i for i,t in enumerate(events) if dep<=t<(u+1)*L]
        nrow=len(visits)+len(occupied)+1;num=len(distance)
        indices=np.empty((num,nrow),dtype=np.int32)
        for j,customer in enumerate(visits):indices[:,j]=customer
        for j,event in enumerate(occupied):indices[:,len(visits)+j]=n+event
        indices[:,-1]=n+len(events)+u
        blocks.append(indices.ravel())
        columns[start+1:start+num+1]=nz+nrow*np.arange(1,num+1,dtype=np.int32)
        nz+=nrow*num;cost[start:start+num]=distance
    idx=np.concatenate(blocks);del blocks,indices
    rhs=np.r_[np.ones(n),np.full(len(events),data["m"]),np.full(4,data["C"])]
    sense=np.full(rows,b"<");sense[:n]=b"="
    lower,initial=wheel_bound_and_start(data)
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.setParam("Threads",1)
        if os.environ.get("BENCHMARK_SOLVER_LOG"):
            env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"]);env.setParam("OutputFlag",1);env.setParam("LogToConsole",0)
        env.start()
        with gp.loadModel(env=env,numvars=width,numconstrs=rows,obj=cost,vtype=np.full(width,b"B"),sense=sense,rhs=rhs,
                          constr_csc=(np.ones(nz),idx,columns)) as model:
            del cost,idx,columns
            model.setAttr("Start",initial);del initial
            model.Params.TimeLimit=max(.01,deadline-time.monotonic()-2)
            model.Params.BestObjStop=lower+1.e-7
            model.optimize()
            if not model.SolCount:raise RuntimeError("No incumbent from the complete collection master")
            x=np.asarray(model.getAttr("X"));v=np.rint(x).astype(np.uint8)
            if np.max(np.abs(x-v))>1.e-6:raise ValueError("Fractional collection decision")
            meta=dict(raw_status=model.Status,solver_seconds=model.Runtime,native_best_bound=model.ObjBound,native_mip_gap=model.MIPGap,
                      actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs))
            if (model.NumVars,model.NumConstrs,model.NumNZs)!=(width,rows,nz):raise ArithmeticError("Native source counts differ")
            objective=model.ObjVal
    result=dict(status="optimal" if abs(objective-lower)<1.e-6 else "feasible_not_proven_optimal",objective=objective,best_bound=lower,
                mip_gap=(objective-lower)/max(1,abs(objective)),collection_vector=wheel_encode(v),solver_metadata=meta,
                optimality_certificate="Start with all singletons. Only neighboring early customers can be paired. In each three-stop early neighborhood the two pairs overlap, so at most the larger physical distance saving can be taken. The whole-fleet schedule attains the sum of these savings.")
    result["validation"]=check_collection_wheel(data,result)
    if not result["validation"]["passed"]:raise ValueError(result["validation"])
    return result


def run_collection_wheel():
    parser=argparse.ArgumentParser()
    parser.add_argument("--scale",choices=["large"],default="large");parser.add_argument("--collection-wheel",action="store_true")
    parser.add_argument("--collection-wave",action="store_true");parser.add_argument("--size",type=int,default=1000000)
    parser.add_argument("--seed",type=int,default=20260995);parser.add_argument("--time-limit",type=float,default=3600)
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error("Use a time limit in (0,3600]")
    if args.out.exists():raise FileExistsError("Choose a fresh output directory")
    data=wheel_instance(args.size,args.seed);answer=wheel_solve(data,args.time_limit)
    args.out.mkdir(parents=True)
    for name,value in (("instance",data),("solution",answer)):
        (args.out/(name+".json")).write_text(json.dumps(value,separators=(",",":"),allow_nan=False),encoding="utf8")
