"""P0494 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    a=dict(a)
    n=len(a['site']);starts=s['starts'];ends=set(s['ends']);times=s['time'];used=s['used'];site=a['site']+1
    if (any(s[key].ndim!=1 for key in ('tail','head','via_depot','starts','ends','time','used'))
            or any(s[key].dtype.kind not in 'iu' for key in ('tail','head','starts','ends','used'))
            or any(np.any((s[key]<0)|(s[key]>=n)) for key in ('tail','head','starts','ends'))
            or not np.isin(s['via_depot'],[0,1]).all() or len(s['ends'])!=len(ends)
            or len(s['tail'])!=len(s['head']) or len(s['tail'])!=len(s['via_depot']) or len(times)!=n
            or len(starts)!=len(used) or len(starts)!=len(ends) or len(set(used))!=len(used)
            or np.any(used<0) or np.any(used>=len(a['fixed'])) or not np.isfinite(times).all()):
        return dict(passed=False,objective=0.)
    successor=dict(zip(s['tail'],zip(s['head'],s['via_depot'])))
    if len(successor)!=len(s['tail']) or set(successor)&ends or (set(successor)|ends)!=set(range(n)):
        return dict(passed=False,objective=0.)
    seen=set();cost=a['km']*a['rate'];distance_cost=0.;violation=0.
    for first in starts:
        i=int(first);origin=0;clock=0.;count=0
        while i not in seen:
            seen.add(i);dest=site[i];clock+=a['km'][origin,dest]*d['travel_minutes_per_km']
            distance_cost+=cost[origin,dest];count+=int(a['demand'][i])
            violation=max(violation,clock-times[i],count-d['capacity'])
            clock=times[i]+a['service'][dest-1];origin=dest
            if i in ends:
                distance_cost+=cost[origin,0];break
            i,reload=successor[i]
            if reload:
                distance_cost+=cost[origin,0];clock+=a['km'][origin,0]*d['travel_minutes_per_km'];origin=0;count=0
        else:
            return dict(passed=False,objective=0.)
    w1,w2,w3=a['weights']
    obj=w1*a['fixed'][used].sum()+w2*distance_cost+w3*(np.maximum(0,a['early']-times)+np.maximum(0,times-a['late'])).sum()
    return dict(passed=bool(len(seen)==n and violation<1e-5),objective=float(obj),max_violation=float(violation))
