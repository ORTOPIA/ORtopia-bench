"""Discounted Markov occupation measure of a cyclic less-than-truckload network."""
from math import prod
import numpy as np
from scipy import sparse
from core import csc_model




def distances(d,a):
    T=d["days"];travel=np.full((T,3),2*T+1,dtype=np.int32);travel[:,2]=0
    for _ in range(2*T+1):
        for q in reversed(range(T)):
            i,j=a["service"][q];tomorrow=travel[(q+1)%T]
            travel[q,:2]=tomorrow[:2]+1
            travel[q,i]=min(travel[q,i],1+tomorrow[j])
    length=np.asarray(a["leg_length"],dtype=np.int32).copy()
    for middle in range(3):length=np.minimum(length,length[:,middle,None]+length[None,middle,:])
    return travel,length[:,2]


def layout(d,a):
    T=d["days"];travel,dist=distances(d,a);layers=[];first=0
    for day in range(T):
        levels=[];stride=1
        for age in range(T):
            locations=[loc for loc in (0,1) if age==0 or age-1+travel[day,loc]-d["due_after"]<d["late_tolerance"]]
            if not locations:break
            levels.append((locations,stride))
            stride*=1+len(locations)
        layers.append(dict(levels=levels,size=stride,start=first))
        first+=stride
    return layers,travel,dist


def dimensions(d,a):
    layers,_,_=layout(d,a)
    sizes=[v["size"] for v in layers]
    actions=sum(v["size"]+sum(v["size"]//(len(locs)+1) for locs,_ in v["levels"]
                             if a["service"][q,0] in locs) for q,v in enumerate(layers))
    return sum(sizes),actions


def structure(d,a):
    layers,_,_=layout(d,a)
    return dict(all_days_have_actual_dispatches=len(a["service"])==d["days"],
                both_delivery_and_transfer_choices=set(map(tuple,a["service"]))=={(0,1),(1,0),(0,2),(1,2)},
                stochastic_competing_shippers=bool(np.all(a["arrival_mass"]>0) and np.all(a["arrival_mass"].sum(axis=1)==d["arrival_denominator"])),
                no_carry_into_new_release=all(len(v["levels"])<d["days"] or len(v["levels"])==d["days"] and d["due_after"]+d["late_tolerance"]<=d["days"] for v in layers),
                capacities_compete=any(len(l["levels"])>1 for l in layers))


def blocks(d,a):
    T=d["days"];layers,travel,dist=layout(d,a)
    for q,layer in enumerate(layers):
        tomorrow=(q+1)%T;nxt=layers[tomorrow]
        active,target=map(int,a["service"][q])
        ix=np.arange(layer["size"],dtype=np.int32)
        baseline=np.full_like(ix,nxt["start"]);reward=np.zeros_like(ix);choices=[]
        for age,(locations,step) in enumerate(layer["levels"]):
            digit=(ix//step)%(len(locations)+1)
            def carry(loc):
                if age+travel[tomorrow,loc]-d["due_after"]>=d["late_tolerance"]:
                    return 0,-d["outsourcing_cost"]*int(dist[loc])
                new_locations,new_step=nxt["levels"][age+1]
                return (1+new_locations.index(loc))*new_step,0
            for code,loc in enumerate(locations,1):
                present=np.flatnonzero(digit==code).astype(np.int32)
                old_pos,old_gain=carry(loc)
                baseline[present]+=old_pos
                reward[present]+=old_gain
                if loc==active:
                    if target==2:
                        new_pos,new_gain=0,d["delivery_revenue"]-d["late_fee"]*max(0,age-d["due_after"])
                    else:new_pos,new_gain=carry(target)
                    choices.append((present,new_pos-old_pos,new_gain-old_gain,age))
        yield q,ix+layer["start"],baseline,reward,-1
        for pick,delta,gain,age in choices:
            yield q,pick+layer["start"],baseline[pick]+delta,reward[pick]+gain,age


def build(env,d,a):
    rows,cols=dimensions(d,a);offset=0
    index=np.empty((cols,4),dtype=np.int32);values=np.empty((cols,4));cost=np.empty(cols)
    gamma=d["discount_numerator"]/d["discount_denominator"]
    for q,current,nxt,reward,_ in blocks(d,a):
        end=offset+len(current);part=slice(offset,end)
        index[part,0]=current;index[part,1:]=nxt[:,None]+np.arange(3,dtype=np.int32)
        values[part,0]=1;values[part,1:]=-gamma*a["arrival_mass"][(q+1)%d["days"]]/d["arrival_denominator"]
        cost[part]=reward;offset=end
    if offset!=cols:raise ValueError("Uncounted dispatch choices")
    A=sparse.csc_matrix((values.ravel(),index.ravel(),np.arange(0,4*cols+1,4,dtype=np.int32)),shape=(rows,cols))
    rhs=np.zeros(rows);rhs[1+d["initial_origin"]]=1
    model=csc_model(env,A,cost,np.full(rows,b"="),rhs,np.full(cols,b"C"),maximize=True)
    def read(x):
        ids=np.flatnonzero(x)
        return dict(dispatch_action=ids.astype(np.int32),discounted_mass=x[ids])
    return model,None,read


def verify(d,a,sol):
    rows,cols=dimensions(d,a);actions=np.asarray(sol["dispatch_action"])
    x=np.asarray(sol["discounted_mass"],dtype=float)
    ok=(actions.dtype.kind in "iu" and actions.ndim==x.ndim==1 and len(actions)==len(x)
        and (len(actions)==0 or (actions[0]>=0 and actions[-1]<cols and np.all(np.diff(actions)>0)))
        and np.all(np.isfinite(x)))
    if not ok:return dict(passed=False,objective=0)
    flow=np.zeros(rows);flow[1+d["initial_origin"]]=-1;offset=0;objective=0.;expected=0.
    gamma=d["discount_numerator"]/d["discount_denominator"]
    for q,current,nxt,reward,_ in blocks(d,a):
        end=offset+len(current)
        lo,hi=np.searchsorted(actions,[offset,end]);choose=actions[lo:hi]-offset;mass=x[lo:hi];offset=end
        np.add.at(flow,current[choose],mass)
        for k,num in enumerate(a["arrival_mass"][(q+1)%d["days"]]):
            np.add.at(flow,nxt[choose]+k,-gamma*num/d["arrival_denominator"]*mass)
        objective+=np.dot(mass,reward[choose]);expected+=mass.sum()
    err=float(np.max(np.abs(flow),initial=0));nonnegative=float(-np.min(x,initial=0))
    return dict(passed=bool(err<2e-5 and nonnegative<1e-7),objective=float(objective),
                max_balance_error=err,total_absolute_balance_error=float(np.sum(abs(flow))),
                minimum_mass=float(-nonnegative),total_discounted_mass=float(expected),
                counted_state_actions=int(offset),nonzero_actions=len(x))
