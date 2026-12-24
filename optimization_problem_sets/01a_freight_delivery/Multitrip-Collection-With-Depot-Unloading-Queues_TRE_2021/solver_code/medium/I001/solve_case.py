from __future__ import annotations
import base64

import math

import os

import time

import zlib

import numpy as np

def columns(data):
    names=list(data['customers']); cust=data['customers']; n=len(names); depot=data['depot']
    q=np.array([cust[x]['demand'] for x in names]); service=np.array([cust[x]['service'] for x in names])
    early=np.array([cust[x]['earliest'] for x in names]); late=np.array([cust[x]['latest'] for x in names])
    if q.min()<=0 or q.size<3 or np.sort(q)[:3].sum()<=data['Q']:raise ValueError("This column generator requires that no three pickups fit in one vehicle.")
    def table(key):
        d=data[key]
        return np.array([[d[i][j] for j in names] for i in names]),np.array([d[depot][j] for j in names]),np.array([d[j][depot] for j in names])
    distances,in_cost,out_cost=table('distance'); times,in_time,out_time=table('driving_time')
    a,b=np.nonzero(~np.eye(n,dtype=bool)); a=np.r_[np.arange(n),a]; b=np.r_[np.full(n,-1),b]
    double=b>=0; end=np.where(double,b,a)
    load=q[a]+np.where(double,q[b],0)
    cost=in_cost[a]+np.where(double,distances[a,b],0)+out_cost[end]
    boundaries=np.minimum(np.arange(math.ceil(data['T']/data['L'])+1)*data['L'],data['T']); parts=[]
    for u,start in enumerate(boundaries[:-1]):
        v=np.maximum(u+1,np.searchsorted(boundaries,start+data['delta']*load-1e-10))
        last_start=np.minimum(late[end],start-service[end]-out_time[end])
        first_start=np.where(double,np.minimum(late[a],last_start-service[a]-times[a,b]),last_start)
        dep=first_start-in_time[a]
        take=(load<=data['Q']) & (v<len(boundaries)) & (dep>=0) & (first_start>=early[a]) & (last_start>=early[end])
        if take.any():
            parts.append((a[take],b[take],np.full(take.sum(),u,np.int32),v[take],dep[take],cost[take]))
    if not parts:raise ValueError("No feasible routes")
    return names,boundaries,tuple(np.concatenate(col) for col in zip(*parts))

import base64

import math

import os

import time

import zlib

import numpy as np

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
