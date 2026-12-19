"""P0197 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    x,z,w=s['x'],s['partition'],s['pair_moment'];i,j=a['edges'].T;g=len(a['low']);tol=2e-5
    integral=np.rint(z)
    if not np.all(np.isfinite(z)) or np.any(np.abs(z-integral)>tol) or np.any((integral<0)|(integral>1)):
        return dict(passed=False,objective=0.)
    lo=integral*a['breakpoint'];hi=integral+(1-integral)*a['breakpoint']
    valid=np.all((lo-tol<=x)&(x<=hi+tol))
    for u,v,lower in ((lo[i],lo[j],True),(hi[i],hi[j],True),(lo[i],hi[j],False),(hi[i],lo[j],False)):
        plane=u*x[j]+v*x[i]-u*v
        valid &= np.all(w+tol>=plane) if lower else np.all(w<=plane+tol)
    base=np.bincount(a['pool'],weights=a['resource']*x,minlength=g)
    coupled=np.bincount(a['edge_pool'],weights=a['pair_resource']*w,minlength=g)
    valid &= np.all((base>=a['low']-tol)&(base+coupled<=a['high']+tol))
    obj=a['linear']@x+a['edge_cost']@w+a['curvature']@(x*x)
    return dict(passed=bool(valid and np.isfinite(obj)),objective=float(obj))
