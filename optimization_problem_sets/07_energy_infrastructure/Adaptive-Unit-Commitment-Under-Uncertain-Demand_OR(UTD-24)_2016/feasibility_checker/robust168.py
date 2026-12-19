"""P0168 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    a=dict(a)
    B,T,m=d['buses'],d['periods'],d['units'];R=B*T;tol=3.e-5
    p=s['nominal'];on=s['on'];up=s['up'];down=s['down'];pack=s['response']
    if p.shape!=(T,m) or pack.shape!=(B*T*(T+1)//2,m) or not all(np.isfinite(w).all() for w in (p,on,up,down,pack)):
        return dict(passed=False,objective=0.)
    if any(v.shape!=(T,m) for v in (on,up,down)):return dict(passed=False)
    p,on,up,down,pack=(v.astype(float,copy=False) for v in (p,on,up,down,pack))
    ok=all(np.max(np.abs(w-np.rint(w)))<tol and np.min(w)>=-tol and np.max(w)<=1+tol for w in (on,up,down))
    last_on=a['initial'];pv=np.broadcast_to(a['p0'],(2*R,m));z=np.zeros(2*R);ix=0
    for t in range(T):
        active=B*(t+1);part=pack[ix:ix+active];ix+=active
        shifted=np.zeros((R,m));shifted[:active]=part
        realised=p[t]+np.vstack((shifted,-shifted));demand=a['load'][t]+np.vstack((a['impact'][:,t],-a['impact'][:,t]))
        ok &= bool(np.max(np.abs(on[t]-last_on-up[t]+down[t]))<=tol)
        for i in range(m):
            ut=min(int(a['minup'][i]),T-t);dt=min(int(a['mindown'][i]),T-t)
            ok &= np.sum(on[t:t+ut,i])>=ut*up[t,i]-tol and dt-np.sum(on[t:t+dt,i])>=dt*down[t,i]-tol
        ok &= np.max(realised-on[t]*a['pmax'])<=tol and np.min(realised-on[t]*a['pmin'])>=-tol
        movement=realised-pv
        ok &= np.max(movement-last_on*a['rampup']-up[t]*a['startup_ramp'])<=tol
        ok &= np.min(movement+on[t]*a['rampdown']+down[t]*a['shutdown_ramp'])>=-tol
        if 'line_shift_factors' in a:
            injection=realised@a['generator_incidence'].T-demand
            ok &= np.max(np.abs(injection.sum(axis=1)))<=tol
            flow=injection@a['line_shift_factors'].T
            ok &= np.max(np.abs(flow)-a['line'])<=tol
        else:
            injection=-demand.copy()
            for b in range(B):injection[:,b]+=realised[:,a['bus']==b].sum(axis=1)
            for b in range(B-1,0,-1):
                ok &= np.max(np.abs(injection[:,b]))<=a['line'][b-1]+tol
                injection[:,a['parent'][b]]+=injection[:,b]
            ok &= np.max(np.abs(injection[:,0]))<=tol
        z+=realised@a['energy'];pv=realised;last_on=on[t]
    fixed=float((on*a['fixed']+up*a['startup']).sum())
    return dict(passed=bool(ok),objective=fixed+float(z.max()),minimum_online_units=float(on.sum(axis=1).min()),
                maximum_online_units=float(on.sum(axis=1).max()),verified_extreme_points=2*R)
