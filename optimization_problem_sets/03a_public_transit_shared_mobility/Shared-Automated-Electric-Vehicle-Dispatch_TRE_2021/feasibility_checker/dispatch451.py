"""P0451 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    v=s['vehicle'];c=s['customer'];z=c//2
    ok=(len(v)==len(c) and len(np.unique(v))==len(v) and len(np.unique(c))==len(c)
        and np.all((v>=0)&(v<len(a['home']))) and np.all((c>=0)&(c<a['required'].size)))
    if not ok:return dict(passed=False,objective=0.)
    nx=len(a['gx']);distance=np.abs(a['gx'][z%nx]-a['x'][v])+np.abs(a['gy'][z//nx]-a['y'][v])
    charging=np.maximum(0,a['required'][z,c%2]+distance-a['battery'][v])/a['rate'][v]
    obj=d['tradeoff']*(distance+charging).sum()-a['waiting'][z,c%2].sum()
    return dict(passed=True,objective=float(obj),assignments=len(v),cross_zone=int(np.sum(a['home'][v]!=z)),needing_charge=int(np.sum(charging>0)))
