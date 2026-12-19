"""P0536 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    t=s['appointments'];p=a['service'];h,n=p.shape;c=np.zeros(h);value=np.zeros(h)
    for j in range(n):
        c=np.maximum(t[j],c)+p[:,j]
        diff=c-t[j+1]
        value+=a['late'][j]*np.maximum(diff,0)+a['idle'][j]*np.maximum(-diff,0)
    return dict(passed=bool(t[0]==0 and np.max(np.abs(t-np.rint(t)))<=1e-5 and np.all(np.isfinite(value))),objective=float(value.mean()))
