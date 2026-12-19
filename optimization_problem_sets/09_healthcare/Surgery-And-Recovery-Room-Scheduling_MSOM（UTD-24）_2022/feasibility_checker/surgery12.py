"""P0012 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    K=d['slots'];T=d['regular'];R=d['rooms'];duration=a['duration']
    ok=np.array_equal(s['start0']+duration[:,0],s['start1']);value=float(a['fixed']@R)
    for j in range(2):
        room=s['room'+str(j)];t=s['start'+str(j)];end=t+duration[:,j];h=s['overtime'+str(j)]
        if np.any(room<0) or np.any(room>=R[j]) or t.min()<0 or end.max()>K:return dict(passed=False,objective=0.)
        dif=np.zeros((R[j],K+1),dtype='i4')
        np.add.at(dif,(room,t),1);np.add.at(dif,(room,end),-1)
        last=np.zeros(R[j]);np.maximum.at(last,room,end)
        ok=ok and np.max(dif.cumsum(axis=1))<=1 and np.all(h+1e-5>=np.maximum(last-T,0))
        value+=float(h.sum()*a['overtime'][j])
    return dict(passed=bool(ok),objective=value)
