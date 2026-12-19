"""P0182 registered large-instance feasibility checks."""

import numpy as np

def travel(a,i,j):
    xy=a['points'];z=(np.minimum(xy//6,3).astype('i4')@np.array([4,1]))
    delta=xy[i]-xy[j];dist=np.hypot(delta[...,0],delta[...,1]);speed=a['zone_speed'][z[i],z[j]]
    return dist/speed,dist*(.65+.27*speed**2)

def itinerary(d,a,stops):
    if not stops or a['q'][np.array(stops)-1].sum()>d['capacity']:return None
    path=np.array([0,*stops,d['vertices']+1]);times,cost=travel(a,path[:-1],path[1:])
    clock=0.
    for j,change in zip(path[1:],times):
        clock=max(clock+change,a['earliest'][j])
        if clock>a['latest'][j]+1e-7:return None
    return float(sum(cost))

def verify(d,a,s):
    n=d['vertices'];i=s['origin'];j=s['destination'];stops=j[i==0]
    ok=bool(len(stops)<=d['fleet'] and np.all(np.bincount(i,minlength=n+1)[1:]==1) and
            np.all(np.bincount(j,minlength=n+2)[1:-1]==1))
    following=dict(zip(i,j));seen=set();cost=0.
    for first in stops:
        path=[];u=first
        while 1<=u<=n and u not in seen:
            path.append(u);seen.add(u);u=following.get(u,-1)
        if u!=n+1 or not path:ok=False;break
        val=itinerary(d,a,path)
        if val is None:ok=False;break
        cost+=val
    return dict(passed=bool(ok and len(seen)==n),objective=float(cost),vehicles=int(len(stops)))
