"""Complete one- and two-stop route columns sharing a fleet and unloading depot."""
from pathlib import Path
import argparse
import base64
import json
import math
import os
import random
import time
import zlib
import numpy as np


def construct_wave(n,seed):
    rng=random.Random(seed)
    if n<4 or n%2:raise ValueError("The calibrated two-stop wave needs an even number of customers")
    names=['C'+str(i+1) for i in range(n)]
    # Each matched pair is collected from neighboring sites. Other routes can
    # use any customer pair, subject to the same vehicle and loading resources.
    pairs=list(range(n));rng.shuffle(pairs)
    partner={a:b for a,b in zip(pairs[::2],pairs[1::2])}
    partner.update({b:a for a,b in list(partner.items())})
    nodes=['0',*names]
    dist={a:{} for a in nodes}
    for i,a in enumerate(nodes):
        for j in range(i,len(nodes)):
            b=nodes[j]
            cost=0 if i==j else 2 if i==0 else 1 if partner[i-1]==j-1 else rng.choice((1,2))
            dist[a][b]=dist[b][a]=cost
    customers={a:dict(demand=rng.randint(8,10),earliest=2,latest=22,service=1) for a in names}
    slots=5
    # Reserve bays for the preselected two-stop trips, then calibrate the joint fleet.
    data=dict(collection_column_layout='sequence-slot-bitset-v1',customers=customers,depot='0',
              Q=max(customers[names[a]]['demand']+customers[names[b]]['demand'] for a,b in zip(pairs[::2],pairs[1::2])),
              C=math.ceil((n//2)/slots),m=n//2,T=28,L=4,delta=.125,distance=dist,driving_time=dist)
    plan=[(a,b,2+(j%slots)) for j,(a,b) in enumerate(zip(pairs[::2],pairs[1::2]))]
    return data,plan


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


def check_columns(data,submission):
    if data.get('collection_metric')=='shared-wheel-pickups-v2':return check_collection_wheel(data,submission)
    try:
        names,bounds,(a,b,u,v,dep,cost)=columns(data); width=len(a)
        decoder=zlib.decompressobj();raw=decoder.decompress(base64.b64decode(submission['collection_vector'],validate=True),(width+7)//8+1)
        if len(raw)!=(width+7)//8 or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:raise ValueError("Invalid route-column bitset")
        bits=np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder='little')
        if bits[width:].any():raise ValueError("Nonzero trailing bits")
        selection=np.flatnonzero(bits[:width]);i,j=a[selection],b[selection]
        coverage=np.bincount(np.r_[i,j[j>=0]],minlength=len(names))
        failures=[]
        if np.any(coverage!=1):failures.append('customer coverage')
        fleet=max((np.sum((dep[selection]<=t)&(t<bounds[v[selection]])) for t in np.unique(np.r_[dep[selection],bounds[v[selection]]])),default=0)
        dock=max((np.sum((u[selection]<=s)&(s<v[selection])) for s in range(len(bounds)-1)),default=0)
        if fleet>data['m']:failures.append('fleet')
        if dock>data['C']:failures.append('unloading bays')
        objective=float(cost[selection].sum())
        if not math.isfinite(float(submission['objective'])) or abs(objective-submission['objective'])>1e-6:failures.append('objective')
        return dict(passed=not failures,complete_for_selected_tex=True,errors=failures,objective_recomputed=objective,
                    max_fleet=int(fleet),peak_bays=int(dock),column_count=width)
    except (KeyError,TypeError,ValueError,zlib.error) as exc:
        return dict(passed=False,errors=[str(exc)])


def run_wave():
    import gurobipy as gp
    from scipy import sparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--collection-wave',action='store_true')
    parser.add_argument('--scale',choices=['large'],default='large')
    parser.add_argument('--size',type=int,required=True);parser.add_argument('--seed',type=int,required=True)
    parser.add_argument('--time-limit',type=float,default=3600);parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:raise ValueError("Invalid solve deadline")
    deadline=min(time.monotonic()+args.time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    data,plan=construct_wave(args.size,args.seed)
    names,bounds,(a,b,u,v,dep,cost)=columns(data)
    n=len(names);w=len(a); idx=np.arange(w,dtype=np.int32)
    pair=b>=0
    key=(u*n+a)*(n+1)+b+1
    sorted_ids=np.argsort(key)
    target=np.array([(slot*n+i)*(n+1)+j+1 for i,j,slot in plan])
    selected=sorted_ids[np.searchsorted(key[sorted_ids],target)]
    if not np.array_equal(key[selected],target):raise ValueError("Calibrated reference route is infeasible")
    events=np.unique(np.r_[dep,bounds[v]])
    data['m']=max(int(((dep[selected]<=t)&(t<bounds[v[selected]])).sum()) for t in events)
    rhs=np.r_[np.ones(n),np.full(len(events),data['m']),np.full(len(bounds)-1,data['C'])]
    row=[a,b[pair]]; col=[idx,idx[pair]]
    for j,t in enumerate(events):
        columns_at=idx[(dep<=t)&(t<bounds[v])]
        row.append(np.full(len(columns_at),n+j,np.int32));col.append(columns_at)
    for j in range(len(bounds)-1):
        columns_at=idx[(u<=j)&(j<v)]
        row.append(np.full(len(columns_at),n+len(events)+j,np.int32));col.append(columns_at)
    ci=np.concatenate(col);ri=np.concatenate(row)
    matrix=sparse.coo_matrix((np.ones(len(ci)),(ri,ci)),shape=(len(rhs),w)).tocsc()
    start=np.zeros(w);start[selected]=1
    lower=float(n*min(cost[~pair].min(),cost[pair].min()/2))
    with gp.Env(params={'OutputFlag':0}) as env,gp.loadModel(env=env,numvars=w,numconstrs=len(rhs),obj=cost,
              constr_csc=(matrix.data,matrix.indices,matrix.indptr),rhs=rhs,sense=np.r_[np.full(n,b'='),np.full(len(rhs)-n,b'<')],
              vtype=np.full(w,b'B',dtype='S1')) as model:
        model.Params.Threads=1;model.Params.TimeLimit=max(.01,deadline-time.monotonic());model.Params.BestObjStop=lower+1e-7
        model.setAttr('Start',model.getVars(),start)
        model.optimize()
        if not model.SolCount:raise RuntimeError(f"No incumbent; status {model.Status}")
        values=np.array(model.getAttr('X'))
        if np.max(np.abs(values-np.rint(values)))>1e-6:raise ValueError("Fractional route solution")
        packed=np.packbits(np.rint(values).astype(np.uint8),bitorder='little')
        answer=dict(status='optimal' if abs(model.ObjVal-lower)<1e-6 else 'feasible',objective=model.ObjVal,best_bound=lower,
                    collection_vector=base64.b64encode(zlib.compress(packed.tobytes())).decode(),
                    solver_metadata=dict(raw_status=model.Status,solver_seconds=model.Runtime,
                                         actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs)))
    answer['validation']=check_columns(data,answer)
    if not answer['validation']['passed']:raise ValueError(answer['validation'])
    args.out.mkdir(parents=True,exist_ok=True)
    for name,result in [('instance',data),('solution',answer)]:
        (args.out/(name+'.json')).write_text(json.dumps(result,separators=(',',':'),allow_nan=False),encoding='utf8')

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
