"""P0068 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    src,dst=np.nonzero(a['cost']>0);selected=s['route'];n=len(a['target'])
    f=s['flow'];minus=s['minus'];plus=s['plus'];tol=1e-5
    chosen=np.flatnonzero(selected);rn=src[chosen];cn=dst[chosen]
    indeg=np.bincount(cn,minlength=n+1);outdeg=np.bincount(rn,minlength=n+1)
    ok=(np.all(indeg[1:]==1) and np.all(outdeg[1:]==1) and indeg[0]==outdeg[0])
    covered=set();next_stop={int(i):int(j) for i,j in zip(rn,cn) if i}
    for last in cn[rn==0]:
        while last and last not in covered:
            covered.add(last);last=next_stop.get(last,-1)
            if last<0:break
        if last!=0:ok=False
    ok=ok and len(covered)==n and np.min(f)>=-tol and np.all(f<=d['truck']*selected+tol)
    for j in range(1,n+1):
        balance=f[:,src==j].sum(axis=1)-f[:,dst==j].sum(axis=1)
        ok=ok and np.allclose(balance,a['q'][:,j-1]+minus[:,j-1]-plus[:,j-1],rtol=0,atol=tol)
    allowed=np.ceil(d['delta']*a['capacity'])
    ok=ok and np.min(minus)>=-tol and np.min(plus)>=-tol and np.all(minus<=np.minimum(allowed,a['target'])+tol) and np.all(plus<=np.minimum(allowed,a['capacity']-a['target'])+tol)
    distance=a['cost'][rn,cn].sum();units=a['probability']@(minus+plus).sum(axis=1)
    value=distance+d['epsilon']*a['cost'][src,dst].min()*units
    return dict(passed=bool(ok),objective=float(value),depot_departures=int(outdeg[0]),expected_inventory_deviation=float(units))
