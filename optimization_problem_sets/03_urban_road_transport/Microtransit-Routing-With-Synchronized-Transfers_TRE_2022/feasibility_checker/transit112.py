"""P0112 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    N,K,R=d['nodes'],d['vehicles'],d['requests'];M=d['big_m'];D=d['dwell_limit'];tol=1e-4
    routes=[tuple(map(int,z)) for z in s['bus_arcs'].T];rides=[tuple(map(int,z)) for z in s['rides'].T]
    tv=s['vehicle_time'];tp=s['passenger_time'];u=s['dwell']
    if (tv.shape!=(K,N) or tp.shape!=(R,N) or u.shape!=(K,N) or
        not all(np.isfinite(x).all() for x in [tv,tp,u]) or np.min(tv)<-tol or np.min(tp)<-tol or
        np.min(u)<-tol or np.max(u)>D+tol or np.max(tv)>M+tol or float(s['integer_error'][0])>1e-5):
        return dict(passed=False,objective=0.)
    cost=float(d['delta']*u.sum());bus=set(routes);cap={z:0 for z in bus};trans=set();count=0;delay=0.
    if len(bus)!=len(routes) or len(set(rides))!=len(rides):return dict(passed=False,objective=cost)
    for k in range(K):
        src=int(a['origin'][k]);end=int(a['terminal'][k]);legs=[(i,j) for b,i,j in routes if b==k];nxt=dict(legs);i=src;seen={i}
        if abs(tv[k,i])>tol:return dict(passed=False,objective=cost)
        while i!=end and i in nxt:
            j=nxt[i]
            if not 0<=j<N or j in seen or abs(tv[k,j]-tv[k,i]-a['travel'][i,j]-u[k,i])>tol:return dict(passed=False,objective=cost)
            seen.add(j);cost+=d['alpha']*float(a['cost'][i,j]);i=j
        if i!=end or len(seen)!=len(legs)+1 or np.max(np.abs(tv[k,list(set(range(N))-seen)]),initial=0)>tol:return dict(passed=False,objective=cost)
    for r in range(R):
        src=int(a['pickup'][r]);end=int(a['delivery'][r]);qty=int(a['quantity'][r]);legs=[(k,i,j) for q,k,i,j in rides if q==r]
        nxt={i:(k,j) for k,i,j in legs};prev=None;i=src;seen={i}
        if np.max(tp[r,:,None]+a['travel']-tp[r,None,:])>M+tol:return dict(passed=False,objective=cost)
        while i!=end and i in nxt:
            k,j=nxt[i]
            if (k,i,j) not in bus or j in seen or j==a['terminal'][k] or tp[r,i]+a['travel'][i,j]>tp[r,j]+tol:return dict(passed=False,objective=cost)
            if prev is None:
                if abs(tp[r,i]-tv[k,i])>tol:return dict(passed=False,objective=cost)
                delay+=qty*tp[r,i]
            elif prev!=k:
                if max(tv[k,i],tv[prev,i])>min(tv[k,i]+u[k,i],tv[prev,i]+u[prev,i])+tol:return dict(passed=False,objective=cost)
                trans.update([(prev,i),(k,i)]);count+=1
            cap[k,i,j]+=qty;cost+=d['theta']*qty*float(a['cost'][i,j]);prev=k;i=j;seen.add(i)
        if i!=end or len(seen)!=len(legs)+1:return dict(passed=False,objective=cost)
    cost+=d['beta']*delay
    good=all(v<=int(a['capacity'][k]) for (k,i,j),v in cap.items()) and all((k,i) in trans or u[k,i]<=tol for k in range(K) for i in range(N))
    return dict(passed=bool(good),objective=float(cost),synchronized_transfers=count,peak_vehicle_load=max(cap.values(),default=0),
                passenger_wait_weighted=float(delay),max_dwell=float(u.max()))
