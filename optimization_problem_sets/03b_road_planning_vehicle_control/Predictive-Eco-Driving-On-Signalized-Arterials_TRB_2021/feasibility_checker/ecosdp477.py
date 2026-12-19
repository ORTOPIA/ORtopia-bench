"""P0477 registered large-instance feasibility checks."""

import numpy as np

def parameters(a):
    m=a['whitened_mean'].astype(np.int64);L=a['observation_factor'].astype(np.int64)
    mu=np.einsum('pij,pj->pi',L,m)
    tr=5*(L*L).sum(axis=(1,2))-(mu*mu).sum(axis=1)
    return m,L,mu,tr

def verify(d,a,sol):
    u=sol['controls'];split=sol['split'];T,V=d['stages'],d['vehicles']
    if u.shape!=(T,V) or split.shape!=(T,V,4) or not np.isfinite(u).all() or not np.isfinite(split).all():return dict(passed=False,objective=0)
    p=np.zeros(V);v=a['initial_speed32']/32;total=0.;err=max(0.,float(np.max(np.abs(u)-1)));m,L,mu,tr=parameters(a)
    for h in range(T):
        typ=a['profile'][h];w=m[typ];s=split[h];limit=a['preceding_mean128'][h]/128-d['jam'];red=a['red'][h]
        err=max(err,(p+v+a['headway_margin128'][h]/128-limit).max(),(v-a['speed_limit32'][h]/32).max(),(-d['base_speed']-v).max(),
                (p[1:]+v[1:]-p[:-1]-a['physical_gap_margin128'][1:]/128).max())
        if red.any():err=max(err,(p[red]+a['raw_margin128'][h,red]/128-limit[red]).max())
        y=mu[typ]/4-2*np.stack((p+v,v,p,v),axis=1);delta=np.einsum('nij,ni->nj',L[typ]/4,y);rest=delta-s
        dot=(s*w).sum(axis=1);total+=np.sum(tr[typ]/16+.5*dot+2*np.sum(w*rest,axis=1)+np.sqrt(5*(s*s).sum(axis=1)-.75*dot**2)+2*np.linalg.norm(rest,axis=1))
        p=p+.5*v+.125*u[h];v=v+.5*u[h]
    return dict(passed=bool(err<1e-5),objective=float(total),maximum_motion_violation=float(err))
