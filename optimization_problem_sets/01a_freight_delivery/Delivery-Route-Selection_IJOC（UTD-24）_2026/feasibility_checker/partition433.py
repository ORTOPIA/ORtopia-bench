"""P0433 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    selected=s['selected']
    if selected.ndim!=1 or selected.dtype.kind not in 'iu' or not len(selected) or np.any((selected<0)|(selected>=len(a['cost']))):
        return dict(passed=False)
    idx=a['customers'];off=a['colptr'];cost=a['cost'];flags=np.zeros(len(cost),dtype=bool);flags[selected]=True
    usage=np.bincount(idx[np.repeat(flags,np.diff(off))],minlength=d['customers'])
    return dict(passed=bool(np.all(usage==1) and len(np.unique(selected))==len(selected)),objective=float(cost[selected].astype('i8').sum()))
