"""P0075 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    choice=s['choice'];n=len(choice);aidx=np.arange(n)
    if np.any((choice<0)|(choice>2)):return dict(passed=False,objective=0.)
    c0=np.array([0,1,4])[choice[:,0]];c1=np.array([2,3,4])[choice[:,1]]
    opt=a['options'];picked=np.column_stack((opt[aidx,c0],opt[aidx,c1]))
    actual=np.maximum(a['processing'][aidx,c0],a['processing'][aidx,c1])
    start=s['start'];dur=s['duration'];end=start+dur;latest=float(s['makespan'])
    tol=2e-5
    ok=np.all(picked[:,0]!=picked[:,1]) and np.all(start>=-tol) and np.all(dur>=actual-tol) and np.all(end<=latest+tol)
    pred=np.flatnonzero(a['job'][:-1]==a['job'][1:]);ok=ok and np.all(end[pred]<=start[pred+1]+tol)
    for k in np.unique(picked):
        operations=np.flatnonzero(np.any(picked==k,axis=1));seq=operations[np.argsort(start[operations])]
        ok=ok and np.all(end[seq[:-1]]<=start[seq[1:]]+tol)
    return dict(passed=bool(ok),objective=latest,last_completion=float(end.max()),peak_operation_duration=float(dur.max()))
