"""P0085 registered large-instance feasibility checks."""

import numpy as np

def geography(a):
    dx=a['xy'][:,None,:]-a['xy'][None,:,:]
    euclid=np.linalg.norm(dx,axis=2)
    road=np.abs(dx).sum(axis=2)
    i,j=np.nonzero((euclid<=a['range'][:,None])&(euclid>0))
    return i.astype(np.int32),j.astype(np.int32),euclid[i,j],road

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n=d['locations']
    opened,assign,tour,g,order=(s[k] for k in ('focus','assign','tour','drones','order'))
    i,j,air,road=geography(a)
    u,v=np.nonzero(~np.eye(n,dtype=bool))
    if tuple(map(len,(opened,assign,tour,g,order)))!=(n,len(i),len(u),1,n-1) or not all(
            np.isfinite(v).all() for v in (opened,assign,tour,g,order)):
        return dict(passed=False,objective=0.)
    peak=0.

    def le(res):
        nonlocal peak
        peak=max(peak,float(np.max(res,initial=0.)))

    for val in (opened,assign,tour,g,order):
        le(-val)
        le(abs(val-np.rint(val)))
    for b in (opened,assign,tour):
        le(b-1)
    le(abs(opened[0]-1))
    le(opened.sum()-d['stop_limit'])
    le(g-d['available_drones'])
    le(assign-opened[j])
    le(abs(opened+np.bincount(i,weights=assign,minlength=n)-1))
    le(opened+np.bincount(j,weights=assign,minlength=n)-1-g[0])
    le(abs(np.bincount(u,weights=tour,minlength=n)-opened))
    le(abs(np.bincount(v,weights=tour,minlength=n)-opened))
    le(1-order)
    le(order-d['stop_limit']+1)
    pairs=np.zeros((n,n))
    pairs[u,v]=tour
    r,c=np.nonzero(~np.eye(n-1,dtype=bool))
    K=d['stop_limit']
    le(order[r]-order[c]+(K-1)*pairs[r+1,c+1]+(K-3)*pairs[c+1,r+1]-(K-2))
    selected=tour>.5
    successor=dict(zip(u[selected].tolist(),v[selected].tolist()))
    seen=set()
    node=0
    while node in successor and node not in seen:
        seen.add(node)
        node=successor[node]
    if node!=0 or seen!=set(np.flatnonzero(opened>.5)):
        return dict(passed=False,objective=0.,reason='truck links do not form a depot tour')
    amt=float(g[0]*d['drone_opening']+2*d['drone_per_km']*(air@assign)+d['truck_per_km']*(road[u,v]@tour))
    return dict(passed=bool(peak<=1e-5),objective=amt,max_violation=peak)
