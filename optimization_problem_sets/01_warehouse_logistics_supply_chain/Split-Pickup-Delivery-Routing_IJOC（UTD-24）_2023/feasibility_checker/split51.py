"""P0051 registered large-instance feasibility checks."""

import numpy as np

def arc_metrics(xy,i,j):
    delta=xy[j]-xy[i];dist=np.sqrt((delta*delta).sum(axis=-1))
    cost=9.2*dist+2.3*np.abs(delta[...,0])+1.7*np.maximum(delta[...,1],0)+.12
    time=8.8*dist+3.6*np.abs(delta[...,1])+2.0*np.maximum(delta[...,0],0)+.24
    return cost,time

def verify(d,stored,s):
    a=dict(stored) if hasattr(stored,'files') else stored
    m=d['customers'];n=m+2;k=d['vehicles'];Q=d['capacity'];q=a['quantity']
    vehicle,i,j=(s[f] for f in ('vehicle','tail','head'));y=s['amount'];z=s['load']
    if (y.shape!=(k,n) or z.shape!=(k,n) or not len(i)==len(j)==len(vehicle)
            or not all(np.isfinite(v).all() for v in s.values())
            or any(not np.issubdtype(v.dtype,np.integer) for v in (vehicle,i,j))
            or np.any((vehicle<0)|(vehicle>=k)) or np.any((i<0)|(i>=n)|(j<0)|(j>=n)|(i==j))):
        return dict(passed=False,objective=0.)
    peak=float(max(s['integer_error']))
    def bad(v):
        nonlocal peak
        peak=max(peak,float(np.max(v,initial=0.)))
    bad(abs(y.sum(axis=0)-q));bad(-z);bad(z-Q);bad(abs(y[:,[0,-1]]));bad(-y*np.sign(q))
    cost,time=arc_metrics(a['xy'],i,j)
    for t in range(k):
        active=vehicle==t;u=i[active];v=j[active]
        if len(np.unique(u*n+v))!=len(u):return dict(passed=False,objective=0.,reason='duplicated directed arc')
        out=np.bincount(u,minlength=n);inc=np.bincount(v,minlength=n)
        bad(abs(out-inc));bad(abs(out[0]-inc[-1]))
        bad(np.abs(y[t])-np.minimum(abs(q),Q)*out);bad(time[active].sum()-d['route_duration'])
        parents=np.arange(n)
        def root(h):
            while h!=parents[h]:
                parents[h]=parents[parents[h]];h=parents[h]
            return h
        for h,l in zip(u,v):
            if 0<h<n-1 and 0<l<n-1:
                rh=root(h);rl=root(l)
                if rh==rl:return dict(passed=False,objective=0.,reason='cyclic customer subset')
                parents[rh]=rl
        selected=np.zeros((n,n),bool);selected[u,v]=True
        # Replay each inequality, including the nontrivial deactivated big-M rows.
        tail,head=np.nonzero(~np.eye(n,dtype=bool))
        use=(head!=0)&(head!=n-1);tail=tail[use];head=head[use]
        violation=np.sign(q[head])*(z[t,tail]+y[t,head]-z[t,head])-(Q+1)*(~selected[tail,head])
        bad(violation)
    return dict(passed=bool(peak<=1e-5),objective=float(cost.sum()),max_violation=peak)
