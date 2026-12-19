"""P0454 registered large-instance feasibility checks."""

import numpy as np

def bands(d,a):
    x=a['knots']; mean=a['mu'][:,None]; width=a['unc'][:,None];pop=a['people'][:,None]
    log=np.log1p(np.expm1(d['phi']*np.log(np.maximum(1.-x,1e-300)))/pop)
    low=-pop*np.expm1((mean-width)*log);high=-pop*np.expm1((mean+width)*log)
    midpoint=(low+high)/2
    def lines(table):
        slope=np.diff(table,axis=1)/np.diff(x)
        return slope,table[:,:-1]-slope*x[:-1]
    return lines(low),lines(midpoint)

def verify(d,a,s):
    g=a['g'];w=a['w'];V,gd=g.shape;v=np.repeat(np.arange(V),gd);j=g.ravel();u=np.repeat(np.arange(V),w.shape[1]);wi=w.ravel()
    pg,pw,m,h,x,md,hd,mr,hr=[s[k] for k in ('pg','pw','m','h','x','md','hd','mr','hr')]
    phi=d['phi'];tol=3e-5;rate=phi*a['rate'].ravel()
    ok=all(k.min()>=-tol for k in (pg,pw,m,md,hd,hr)) and max(pg.max(),pw.max())<=1+tol
    ok=ok and np.all(pg.reshape(g.shape).sum(axis=1)+pw.reshape(w.shape).sum(axis=1)<=1+tol)
    ok=ok and np.all(m.reshape(w.shape).sum(axis=1)<=x[0]+tol) and np.all(h<=a['budget']+tol)
    ok=ok and np.all(h<=np.bincount(wi,weights=m+rate*(a['mu'][u]-a['unc'][u])*pw)+tol) and np.all(m<=rate*a['unc'][u]*pw+tol)
    ok=ok and np.all(np.bincount(j,weights=phi*a['mu'][v]*pg-md)-a['gd']*hd>=a['demand']-tol)
    ok=ok and np.all(hd[j]+md>=phi*a['unc'][v]*pg-tol)
    (sl,il),(sm,im)=bands(d,a)
    worst_low=np.min(sl[v]*pg[:,None]+il[v],axis=1);nominal=np.min(sm[v]*pg[:,None]+im[v],axis=1)
    ok=ok and np.all(mr<=np.minimum(nominal,hr[j]+worst_low)+tol) and np.all(np.bincount(j,weights=mr)-a['gr']*hr>=a['reach']-tol)
    return dict(passed=bool(ok),objective=float(h.sum()-d['global_budget']*x[0]),total_spot_revenue=float(h.sum()),risk_deduction=float(d['global_budget']*x[0]))
