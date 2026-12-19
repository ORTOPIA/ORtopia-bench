"""P0201 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n,g,e=d['buses'],d['generators'],d['lines']
    keys=('angle','shed','gen','flow','closed','overload')
    if any(k not in s or np.shape(s[k])!=(size,) or not np.isfinite(s[k]).all() for k,size in zip(keys,(n,n,g,e,e,e))):return dict(passed=False)
    t,y,p,f,z,o=(np.asarray(s[k]) for k in keys);u,v=a['edges'].T
    tol=6e-5
    if any(np.any((x< -tol)|(x>1+tol)|(abs(x-np.rint(x))>1e-5)) for x in (z,o)):return dict(passed=False)
    net=np.bincount(u,weights=f,minlength=n)-np.bincount(v,weights=f,minlength=n)
    generated=np.bincount(a['bus'],weights=p,minlength=n)
    dc=a['susceptance']*(t[u]-t[v])-f;M=np.abs(a['susceptance']*(d['theta_max']-d['theta_min']))
    violations=[d['theta_min']-t,t-d['theta_max'],-y,abs(net+generated+y-a['demand']),
                p-a['pmax'],a['pmin']-p,p-a['parent']-a['up'],a['parent']-p-a['down'],
                f-a['positive']*z,-f-a['negative']*z,z-a['available'],abs(dc)-M*(2-z-a['available']),
                abs(f)-a['nominal']-(a['emergency']-a['nominal'])*o]
    worst=max(float(np.max(v,initial=0)) for v in violations)
    return dict(passed=worst<=tol,max_violation=worst,objective=float(a['price']@p+d['shed_price']*y.sum()),
                lines_closed=int(np.rint(z).sum()),nominal_violations=int(np.count_nonzero(abs(f)>a['nominal']+tol)))
