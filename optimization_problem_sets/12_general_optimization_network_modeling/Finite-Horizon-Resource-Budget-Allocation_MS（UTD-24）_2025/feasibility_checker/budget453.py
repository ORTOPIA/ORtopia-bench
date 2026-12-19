"""P0453 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    x=s['actions'];loads=(a['use']*x[None,:,:]).sum(axis=(1,2));quota=np.bincount(a['group'],weights=(a['contract']*x).sum(axis=1))
    ok=x.min()>=-1e-6 and np.max(x.sum(axis=1))<=1+1e-6 and np.all(loads<=a['budget']+1e-5) and np.all(quota<=a['quota']+1e-5)
    return dict(passed=bool(ok),objective=float(np.sum(a['revenue']*x-a['curvature']*x*x)))
