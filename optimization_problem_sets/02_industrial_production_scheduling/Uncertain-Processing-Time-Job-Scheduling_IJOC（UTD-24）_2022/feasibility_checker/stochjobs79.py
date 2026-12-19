"""P0079 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    starts=s['starts'];x=s['assignment'];beta=s['beta'];t=a['processing'];sc,m,n=t.shape
    if np.any((x<0)|(x>=m)) or np.any((starts<a['release'])|(starts>d['last_start'])):return dict(passed=False,objective=0.)
    jobs=np.arange(n);ends=starts+t[:,x,jobs];actual=ends.max(axis=1)
    ok=bool(np.all(beta>=actual-1e-5))
    for i in range(m):
        chosen=np.flatnonzero(x==i)
        if not len(chosen):continue
        occ=np.zeros((sc,d['last_start']+int(t.max())+1),dtype='i4')
        rows=np.arange(sc)[:,None];weights=a['use'][i,chosen]
        np.add.at(occ,(rows,starts[:,chosen]),weights);np.add.at(occ,(rows,ends[:,chosen]),-weights)
        if np.any(occ.cumsum(axis=1)>a['capacity'][i]):ok=False
    return dict(passed=ok,objective=float(beta@a['probability']),expected_actual_makespan=float(actual@a['probability']))
