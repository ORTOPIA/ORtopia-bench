"""P0145 registered large-instance feasibility checks."""

import numpy as np

def roads(n):
    i,j=np.nonzero(np.arange(n+1)[:,None]!=np.arange(1,n+2)[None,:])
    return i.astype(np.int32),(j+1).astype(np.int32)

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    z=np.asarray(s['decisions'])
    n,K=d['customers'],d['vehicles']
    V=n+2
    u,v=roads(n)
    E=len(u)
    f,m,l=a['launch'],a['delivery'],a['recover']
    F=len(f)
    stride=2*E+F+2*n+1
    if z.shape!=(K*stride+V+2*n,) or not np.isfinite(z).all():
        return dict(passed=False,objective=0.)
    at=K*stride
    time=z[at:at+V]
    late=z[at+V:at+V+n]
    reject=z[at+V+n:]
    resid=0.

    def le(val):
        nonlocal resid
        resid=max(resid,float(np.max(val,initial=0.)))

    le(-z)
    for binary in (z[:at],reject):
        le(binary-1)
        le(abs(binary-np.rint(binary)))
    le(abs(time[0]))
    le(abs(time[-1]-d['horizon']))
    le(time-d['horizon'])
    le(time[1:-1]-d['horizon']*(1-reject))
    actual_delay=np.maximum(time[1:-1]-a['deadline'],0.)
    le(abs(actual_delay-late))
    served=np.zeros(n)
    total=float(a['rejection']@reject+a['late_price']@actual_delay)
    for k in range(K):
        block=z[k*stride:(k+1)*stride]
        x,r,y,g,b,active=np.split(block,np.cumsum([E,E,F,n,n]))
        use=float(active[0])
        departures=np.bincount(u,weights=x,minlength=V)
        arrivals=np.bincount(v,weights=x,minlength=V)
        served+=g+b
        le(abs(departures[0]-use))
        le(abs(arrivals[-1]-use))
        le(abs(departures[1:-1]-g))
        le(abs(arrivals[1:-1]-g))
        le(abs(np.bincount(m-1,weights=y,minlength=n)-b))
        le(a['demand']@(g+b)-d['truck_capacity'])
        le(r-x)
        take=np.bincount(f,weights=y,minlength=V)
        land=np.bincount(l,weights=y,minlength=V)
        le(take[:-1]-np.r_[use,g])
        le(land[1:]-np.r_[g,use])
        delta=(np.bincount(u,weights=r,minlength=V)-np.bincount(v,weights=r,minlength=V)+take-land)
        le(abs(delta-np.r_[use,np.zeros(n),-use]))
        road=x>.5
        sorties=y>.5
        le(time[u[road]]+a['truck_time'][u[road],v[road]]-time[v[road]])
        le(time[f[sorties]]+a['air_time'][f[sorties],m[sorties]]-time[m[sorties]])
        le(time[m[sorties]]+a['air_time'][m[sorties],l[sorties]]-time[l[sorties]])
        # Rebuild the actual truck sequence and check that each drone returns
        # to its own truck before that vehicle launches the next sortie.
        seq=dict(zip(u[road].tolist(),v[road].tolist()))
        path=[0]
        while path[-1] in seq and len(path)<=V:
            path.append(seq[path[-1]])
        if use>.5 and (path[-1]!=V-1 or len(path)!=road.sum()+1):
            return dict(passed=False,objective=0.,reason='truck route disconnected')
        positions={node:i for i,node in enumerate(path)}
        intervals=[]
        for src,dst in zip(f[sorties],l[sorties]):
            if src not in positions or dst not in positions or positions[src]>=positions[dst]:
                return dict(passed=False,objective=0.,reason='inconsistent drone rendezvous')
            intervals.append((positions[src],positions[dst]))
        intervals.sort()
        if any(end>next_start for (_,end),(next_start,_) in zip(intervals,intervals[1:])):
            return dict(passed=False,objective=0.,reason='overlapping sorties')
        total+=d['truck_cost']*(a['truck_time'][u,v]@x)
        total+=d['drone_cost']*((a['air_time'][f,m]+a['air_time'][m,l])@y)
    le(abs(served+reject-1))
    return dict(passed=bool(resid<=1e-5),objective=float(total),max_violation=resid)
