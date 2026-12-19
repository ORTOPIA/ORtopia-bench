"""P0081 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n=len(a['party']);seen=set();val=0.;tol=2e-5
    ok=bool(np.all(np.isfinite(s['pickup'])) and np.all(np.isfinite(s['arrival'])) and
            np.all(s['ride']>=-tol) and np.all(s['crowd']>=-tol) and np.allclose(s['crowd'],np.rint(s['crowd']),rtol=0,atol=tol))
    for k in range(len(a['seats'])):
        on=s['car']==k
        if not np.any(on):continue
        succ=dict(zip(s['head'][on],s['tail'][on]));u=-1;seq=[];clock=a['ready'][k];pos=a['garage'][k];km=0.
        while u in succ:
            u=succ.pop(u);dest=a['station'] if u==n else a['points'][u]
            leg=float(np.linalg.norm(dest-pos));pos=dest;km+=leg
            if u==n:
                ok=ok and clock+leg<=s['arrival'][k]+tol;break
            if u in seen:ok=False;break
            seen.add(u);seq.append(u);tm=s['pickup'][k,u]
            ok=ok and max(clock+leg,a['earliest'][u])<=tm+tol
            clock=tm+a['service'][u]
        if succ or u!=n or not seq:ok=False;break
        guests=a['party'][seq];total=guests.sum();arr=s['arrival'][k]
        ok=ok and total<=a['seats'][k] and arr<=min(min(a['deadline'][seq]),a['close'][k])+tol
        ok=ok and np.all(arr-s['pickup'][k,seq]-a['comfort'][seq]<=s['ride'][seq]+tol)
        ok=ok and np.all(total-guests-a['coriders'][seq]<=s['crowd'][seq]+tol)
        val+=km*d['distance_cost']+d['fixed']
    hi=a['high'].astype(int)
    val+=a['party']@(s['ride']*np.array(d['ride_rates'])[hi]+s['crowd']*np.array(d['crowd_rates'])[hi])
    return dict(passed=bool(ok and len(seen)==n),objective=float(val))
