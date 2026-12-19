"""P0433 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    selected=s['selected'];idx=a['customers'];off=a['colptr'];cost=a['cost'];flags=np.zeros(len(cost),dtype=bool);flags[selected]=True
    usage=np.bincount(idx[np.repeat(flags,np.diff(off))],minlength=d['customers'])
    return dict(passed=bool(np.all(usage==1) and len(np.unique(selected))==len(selected)),objective=float(cost[selected].astype('i8').sum()))
