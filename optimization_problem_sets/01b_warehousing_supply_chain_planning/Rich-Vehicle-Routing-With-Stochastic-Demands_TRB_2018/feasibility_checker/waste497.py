"""P0497 registered large-instance feasibility checks."""

from functools import lru_cache
from math import comb
import numpy as np

def inventory(a,i,plan):
    """Evaluate one complete regular collection/target sequence through T+1."""
    w=int(a['capacity'][i]);mean=a['mean'][i];expected=int(a['initial'][i]);dist={expected:1};old=0;cost=0.
    qty=[];errors=[]
    ticks=a['error_ticks'] if 'error_ticks' in a else (-2,2)
    weights=[int(u) for u in a['error_weight'][i]] if 'error_weight' in a else [1,1]
    for t,act in enumerate([*plan,0]):
        den=sum(weights)**t;neg=sum(count for state,count in dist.items() if state<=0)
        cost+=neg*(a['overflow'][i]+(not act)*a['emergency'][i])/den
        if t==len(plan):break
        if act:
            lev=int(a['levels'][i,act-1]);q=lev-expected
            if q<0 or q>(2*w if t==0 else w):return None
            errors.append(t-old);old=t;expected=lev
        else:q=0;errors.append(0)
        qty.append(q);new={}
        for state,count in dist.items():
            before=lev if act else w if state<=0 else state
            for sign,weight in zip(ticks,weights):
                h=before-int(mean[t])-int(sign)
                new[h]=new.get(h,0)+count*weight
        dist=new;expected-=int(mean[t])
        if expected<0:return None
    return qty,errors,float(cost)

def routing(d,a,k,t):
    n=d['bins'];nd=d['disposals'];sites=np.r_[np.arange(n),a['dump_physical'],[n+nd+k]*2]
    D=len(a['dump_physical']);start=n+D;end=start+1
    dist=a['distance'][np.ix_(sites,sites)].astype(int);travel=(dist*a['travel_factor'][k,t]+7)//8
    service=np.r_[a['service'][sites[:start]],0,0];win=np.vstack((a['window'][sites[:start]],[0,520],[0,520]))
    detour=(a['distance_rate'][k]*(dist[:n,n:start]+dist[n:start,:n].T)+
            a['duration_rate'][k]*(travel[:n,n:start]+travel[n:start,:n].T)).min(axis=1)
    return dist,travel,service,win,detour

@lru_cache(None)
def failure(load,errors,cap):
    return sum(comb(errors,j) for j in range(errors+1) if load+4*j-2*errors>cap)/(2**errors)

def verify(d,a,sol):
    a=dict(a)
    n,T,K=d['bins'],d['periods'],d['trucks'];D=len(a['dump_physical']);start=n+D;end=start+1
    target=np.asarray(sol['target']);raw=np.asarray(sol['stops'])
    if target.shape!=(n,T) or not np.all(np.isin(target,np.arange(a['levels'].shape[1]+1))) or raw.ndim!=2 or raw.shape[1]!=3 or not np.isfinite(raw).all():return dict(passed=False,objective=0)
    if np.any((target>0).sum(axis=1)<a['minimum_visits']):return dict(passed=False,objective=0)
    target=target.astype(int)
    schedules=[inventory(a,i,target[i].tolist()) for i in range(n)]
    if any(r is None for r in schedules):return dict(passed=False,objective=0)
    visited=np.zeros_like(target);rc=0.;risk=0.;stock=sum(r[2] for r in schedules);count=0;failed=0;depot_visits=0
    grouped=[[] for _ in range(K*T)]
    for key,site,clock in raw:
        if key!=int(key) or not 0<=key<K*T or site!=int(site) or not 0<=site<=end:return dict(passed=False,objective=0)
        grouped[int(key)].append((int(site),float(clock)))
    for h,route in enumerate(grouped):
        if not route:continue
        k,t=divmod(h,T);dist,travel,service,win,det=routing(d,a,k,t);v=int(a['vehicle_capacity'][k]);ids=[x for x,_ in route]
        if ids[0]!=start or ids[-1]!=end or len(set(ids))!=len(ids) or ids==[start,end]:return dict(passed=False,objective=0)
        elapsed=route[-1][1]-route[0][1]
        if elapsed>a['shift'][k,t]+1e-5 or elapsed<0:return dict(passed=False,objective=0)
        rc+=a['fixed'][k]+a['duration_rate'][k]*elapsed;load=0;uncertain=0;detour=[];law=np.ones(1);lower=0
        for pos,(j,when) in enumerate(route):
            if not win[j,0]-1e-5<=when<=win[j,1]+1e-5:return dict(passed=False,objective=0)
            if pos:
                i,before=route[pos-1]
                if when<before+service[i]+travel[i,j]-1e-5:return dict(passed=False,objective=0)
                rc+=a['distance_rate'][k]*dist[i,j]
            if j<n:
                if not target[j,t] or not a['accessible'][k,j]:return dict(passed=False,objective=0)
                visited[j,t]+=1;load+=schedules[j][0][t];uncertain+=schedules[j][1][t];detour.append(int(det[j]))
                if 'error_weight' in a:
                    weights=a['error_weight'][j].astype(float)
                    weights/=weights.sum()
                    for _ in range(schedules[j][1][t]):
                        law=np.convolve(law,weights)
                        lower+=int(a['error_ticks'][0])
                if load>v:return dict(passed=False,objective=0)
            elif j!=start:
                if j==end and load:return dict(passed=False,objective=0)
                if j!=end:depot_visits+=1
                if detour:
                    if 'error_weight' in a:
                        chance=law[load+lower+np.arange(len(law))>v].sum()
                    else:
                        chance=failure(load,uncertain,v)
                    risk+=d['route_failure_multiplier']*sum(detour)/len(detour)*chance
                    count+=1;failed+=int(chance>0)
                load=uncertain=0;detour=[];law=np.ones(1);lower=0
    if not np.array_equal(visited,target>0):return dict(passed=False,objective=0)
    return dict(passed=True,objective=float(rc+risk+stock),routing_cost=float(rc),overflow_emergency_cost=float(stock),
                expected_route_failure_cost=float(risk),disposal_visits=depot_visits,customer_trips=count,trips_with_positive_failure_risk=failed)
