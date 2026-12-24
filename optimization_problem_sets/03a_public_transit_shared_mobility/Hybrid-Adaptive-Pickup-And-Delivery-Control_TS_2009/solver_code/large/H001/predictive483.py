"""Two-step hybrid fleet control, including driver time, waits and an explicit overload cost."""
from itertools import combinations
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    return dict(nonconstant_road_speeds=bool(np.ptp(a["horizontal"]) and np.ptp(a["vertical"])),
                positive_transfers=bool(min(a["pickup_dwell"].min(),a["delivery_dwell"].min())>0),cap_penalty_active=d["excess_passenger_tick_price"]>0,
                connected_2D_OD_support=len(np.unique(a["coords"],axis=0))==d["clusters"] and d["forecast_pairs"]==d["clusters"]*(d["clusters"]-1),
                all_pairs_have_observed_positive_counts=bool(a["frequencies"].min()>0 and np.ptp(a["frequencies"])>0),three_competing_vehicles=d["vehicles"]==3)


def landmarks(a):
    gx=np.r_[0,np.cumsum(a["horizontal"],dtype=np.int32)];gy=np.r_[0,np.cumsum(a["vertical"],dtype=np.int32)]
    def map_(ij):return np.column_stack([gx[ij[:,0]],gy[ij[:,1]]])
    xy=map_(a["coords"]);old=map_(a["first_grid"]);start=map_(a["anchor_grid"]);req=map_(a["root_grid"])
    stops=[(tuple(map(int,p)),delta,dwell) for p,delta,dwell in zip(old,(1,-1,1,-1,-1,1,-1),(3,2,3,4,2,3,2))]
    cars=[(tuple(map(int,p)),load,st,0,0) for p,load,st in zip(start,(0,1,0),(stops[:2],stops[2:5],stops[5:]))]
    known=((tuple(map(int,req[0])),1,3),(tuple(map(int,req[1])),-1,2))
    orig=a["origins"];dest=a["destinations"];new=((xy[orig],1,a["pickup_dwell"][orig]),(xy[dest],-1,a["delivery_dwell"][dest]))
    return cars,known,new


def insert(q):
    for p,b in combinations(range(q+2),2):
        seq=list(range(q));seq.insert(p,-1);seq.insert(b,-2)
        yield seq


def advance(car,h,cap):
    xy,load,stops,left,change=car;spent=0
    if left:raise ValueError("The current epoch must start without a locked initial transfer.")
    for i,(dest,mod,dwell) in enumerate(stops):
        dx=dest[0]-xy[0];dy=dest[1]-xy[1];dt=abs(dx)+abs(dy)
        spent+=max(load-cap,0)*min(h,dt+dwell)
        if h<dt:
            step=min(abs(dx),h)
            return ((xy[0]+int(np.sign(dx))*step,xy[1]+int(np.sign(dy))*(h-step)),load,stops[i:],0,0),spent
        h-=dt;xy=dest
        if h<dwell:return (xy,load,stops[i+1:],dwell-h,mod),spent
        h-=dwell;load+=mod
    return (xy,load,[],0,0),spent


def price(car,capacity,d,request=None):
    xy,load,route,locked,delta=car;weight=d["wait_weight"];pen=d["excess_passenger_tick_price"]
    # A partially completed transfer remains a fixed prefix at the current anchor.
    prefix=locked*(1+load+pen*max(load-capacity,0))+(weight*locked if delta>0 else 0)
    load+=delta
    types=[p[1] for p in route];places=[np.asarray(p[0]) for p in route];dwells=[p[2] for p in route]
    if request:
        for pos,change,delay in reversed(request):places.append(np.asarray(pos));types.append(change);dwells.append(delay)
    size=len(places);places.append(np.asarray(xy));travel={}
    for u in range(size+1):
        for v in range(u):travel[u,v]=travel[v,u]=abs(places[u]-places[v]).sum(axis=-1,dtype=np.int32)
    alternatives=insert(len(route)) if request else [list(range(len(route)))]
    best=None
    for seq in alternatives:
        prev=size;on=load;clock=locked;v=prefix
        for s in seq:
            idx=s if s>=0 else size+s;dt=travel[prev,idx]+dwells[idx];clock=clock+dt
            v=v+(1+on+pen*max(on-capacity,0))*dt+(weight*clock if types[idx]>0 else 0)
            on+=types[idx];prev=idx
        best=v if best is None else np.minimum(best,v)
    return best


def table(d,a):
    if not isinstance(a,dict):a={n:a[n] for n in a.files}
    cars,known,new=landmarks(a);cap=a["capacity"].astype(int)
    base=int(sum(price(car,cap[i],d) for i,car in enumerate(cars)))
    values=[]
    for j,car in enumerate(cars):
        for seq in insert(len(car[2])):
            route=[known[-i-1] if i<0 else car[2][i] for i in seq]
            fleet=cars[:j]+[(car[0],car[1],route,0,0)]+cars[j+1:]
            fut=[advance(c,d["forecast_clock"],cap[i]) for i,c in enumerate(fleet)];states=[v[0] for v in fut]
            pref=d["excess_passenger_tick_price"]*sum(v[1] for v in fut)
            old=np.array([price(c,cap[i],d) for i,c in enumerate(states)])
            scores=np.column_stack([price(c,cap[i],d,new)+old.sum()-old[i]+pref-base for i,c in enumerate(states)])
            values.append(scores)
    return np.array(values,dtype=np.int32)


def assemble(d,a):
    scores=table(d,a);R,K,C=scores.shape;M=R*K
    r=np.r_[np.zeros(R,np.int32),1+np.arange(M,dtype=np.int32),1+np.repeat(np.arange(M,dtype=np.int32),C)]
    c=np.r_[np.arange(R,dtype=np.int32),np.repeat(np.arange(R,dtype=np.int32),K),R+np.arange(M*C,dtype=np.int32)]
    val=np.r_[np.ones(R),-np.ones(M),np.ones(M*C)]
    mat=sparse.coo_matrix((val,(r,c)),shape=(1+M,R+M*C))
    prob=a["frequencies"].astype(float)/a["frequencies"].sum()
    return (mat,np.r_[np.zeros(R),(scores*prob[None,:,None]).ravel()],np.full(1+M,b"="),np.r_[1.,np.zeros(M)],np.full(R+C*M,b"C"),np.ones(R+C*M)),(R,K,C)


def build(env,d,a):
    args,shape=assemble(d,a);R=shape[0];m=csc_model(env,*args)
    return m,None,lambda x:dict(first=x[:R],vehicle=x[R:].reshape(shape))


def verify(d,a,sol):
    scores=table(d,a);R,K,C=scores.shape;first=np.asarray(sol["first"]);vehicle=np.asarray(sol["vehicle"])
    if first.shape!=(R,) or vehicle.shape!=scores.shape or not np.isfinite(first).all() or not np.isfinite(vehicle).all():return dict(passed=False,objective=0.)
    err=max(abs(first.sum()-1),-first.min(),-vehicle.min(),abs(vehicle.sum(axis=2)-first[:,None]).max(),
            abs(vehicle-np.rint(vehicle)).max(),abs(first-np.rint(first)).max())
    weight=a["frequencies"].astype(np.int64);n=int(weight.sum());opt=int((scores.min(axis=2).astype(np.int64)@weight).min())
    return dict(passed=bool(err<1e-6),objective=float(np.sum(scores*weight[None,:,None]*vehicle)/n),replayed_policy_violation=float(err),
                exact_optimum_numerator=opt,exact_probability_denominator=n,exact_optimum=opt/n)


def verify_optimal(d,a):
    scores=table(d,a);w=a["frequencies"].astype(np.int64)
    return int((scores.min(axis=2).astype(np.int64)@w).min())/int(w.sum())
